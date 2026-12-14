package verify

import (
	"fmt"
	"math"
	"math/bits"
	"strings"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/symexec"
)

// rapidFailFileVersion matches pgregory.net/rapid's internal rapidVersion constant.
const rapidFailFileVersion = "v0.4.8"

// EncodeFailFile encodes ordered concrete draws into a pgregory.net/rapid failfile payload.
func EncodeFailFile(draws []symexec.ConcreteDraw) (string, error) {
	words, err := EncodeBitStream(draws)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%s#0\n", rapidFailFileVersion)
	for _, w := range words {
		fmt.Fprintf(&b, "0x%x\n", w)
	}
	return b.String(), nil
}

// EncodeBitStream converts ordered concrete draws into the exact []uint64 bitstream
// expected by pgregory.net/rapid's bufBitStream.
func EncodeBitStream(draws []symexec.ConcreteDraw) ([]uint64, error) {
	var words []uint64
	for _, d := range draws {
		w, err := encodeDraw(d)
		if err != nil {
			return nil, fmt.Errorf("draw #%d (%s): %w", d.Index, d.Label, err)
		}
		words = append(words, w...)
	}
	return words, nil
}

func encodeDraw(d symexec.ConcreteDraw) ([]uint64, error) {
	switch d.Spec.Kind {
	case rapidmodel.GenBool:
		if d.Value.Bool {
			return []uint64{1}, nil
		}
		return []uint64{0}, nil

	case rapidmodel.GenUnsignedInt:
		target := d.Value.Uint64
		if target < d.Spec.UMin || target > d.Spec.UMax {
			return nil, fmt.Errorf("value %d outside unsigned range [%d, %d]", target, d.Spec.UMin, d.Spec.UMax)
		}
		return encodeUintRangeBiased(d.Spec.UMin, d.Spec.UMax, target)

	case rapidmodel.GenSignedInt:
		target := d.Value.Signed()
		if target < d.Spec.SMin || target > d.Spec.SMax {
			return nil, fmt.Errorf("value %d outside signed range [%d, %d]", target, d.Spec.SMin, d.Spec.SMax)
		}
		return encodeIntRangeBiased(d.Spec.SMin, d.Spec.SMax, target)

	default:
		return nil, fmt.Errorf("unsupported generator kind %v", d.Spec.Kind)
	}
}

func encodeIntRangeBiased(minVal, maxVal, target int64) ([]uint64, error) {
	const max53 = (uint64(1) << 53) - 1

	var posMin, negMin uint64
	var pNeg float64
	if minVal >= 0 {
		posMin = uint64(minVal)
		pNeg = 0
	} else if maxVal <= 0 {
		negMin = uint64(-maxVal)
		pNeg = 1
	} else {
		posMin = 0
		negMin = 1
		pNeg = 0.5
	}

	wantNeg := target < 0 || (target == 0 && maxVal <= 0)
	var coin uint64
	if wantNeg {
		if pNeg == 0 {
			return nil, fmt.Errorf("cannot draw negative value %d with pNeg=0", target)
		}
		coin = max53
	} else {
		if pNeg == 1 {
			return nil, fmt.Errorf("cannot draw non-negative value %d with pNeg=1", target)
		}
		coin = 0
	}

	// Verify coin flip matches rapid's flipBiasedCoin formula.
	if (float64(coin)*0x1.0p-53 >= 1-pNeg) != wantNeg {
		return nil, fmt.Errorf("coin flip encoding mismatch for target=%d", target)
	}

	var rest []uint64
	var err error
	if wantNeg {
		rest, err = encodeUintRangeBiased(negMin, uint64(-minVal), uint64(-target))
	} else {
		rest, err = encodeUintRangeBiased(posMin, uint64(maxVal), uint64(target))
	}
	if err != nil {
		return nil, err
	}
	out := make([]uint64, 0, 1+len(rest))
	out = append(out, coin)
	out = append(out, rest...)
	return out, nil
}

func encodeUintRangeBiased(minVal, maxVal, target uint64) ([]uint64, error) {
	span := maxVal - minVal
	offset := target - minVal
	return encodeUintNBiased(span, offset)
}

func encodeUintNBiased(maxVal, target uint64) ([]uint64, error) {
	if target > maxVal {
		return nil, fmt.Errorf("offset %d exceeds span %d", target, maxVal)
	}
	if maxVal == 0 {
		// bitlen = 0, u0 = 0 -> n = 1, effBitlen = 0, drawBits(0) = 0.
		return []uint64{0, 0}, nil
	}

	bitlen := bits.Len64(maxVal)
	m := math.Max(8, (float64(bitlen)+48)/7)
	p := 1 / (m + 1)
	clampThresh := 64 - (16-int(m))*4
	neededBits := bits.Len64(target)

	// Try to find a desired geometric sample n that yields an effective bitlen
	// capable of representing target directly in rapid's genUintNBiased.
	var candidateNs []int
	if target == maxVal {
		// Clamping path (effBitlen = 65) always returns maxVal regardless of width.
		if clampThresh >= bitlen {
			candidateNs = append(candidateNs, clampThresh)
		} else {
			candidateNs = append(candidateNs, bitlen)
		}
	}
	// Direct draw path: need effBitlen >= neededBits and effBitlen <= 64.
	if neededBits < bitlen {
		n := neededBits
		if n < 1 {
			n = 1
		}
		candidateNs = append(candidateNs, n)
	}
	if bitlen < clampThresh {
		candidateNs = append(candidateNs, bitlen)
	}

	for _, desiredN := range candidateNs {
		u0, ok := invertGeom(p, uint64(desiredN))
		if !ok {
			continue
		}
		if simVal, ok := simulateUintNBiased(maxVal, u0, target); ok && simVal == target {
			return []uint64{u0, target}, nil
		}
	}

	return nil, fmt.Errorf("value offset %d (span %d) is not directly representable in rapid's biased uint bitstream", target, maxVal)
}

// invertGeom finds a 53-bit integer u0 such that rapid's genGeom(u0, p)+1 == desiredN.
func invertGeom(p float64, desiredN uint64) (uint64, bool) {
	const max53 = (uint64(1) << 53) - 1
	k := float64(desiredN - 1)
	fMid := 1.0 - math.Pow(1.0-p, k+0.5)
	if fMid < 0 {
		fMid = 0
	}
	scaled := fMid * float64(uint64(1)<<53)
	var u0 uint64
	if scaled >= float64(max53) {
		u0 = max53
	} else {
		u0 = uint64(math.Round(scaled))
	}

	check := func(cand uint64) bool {
		if cand > max53 {
			return false
		}
		f := float64(cand) * 0x1.0p-53
		n := uint64(math.Log1p(-f)/math.Log1p(-p)) + 1
		return n == desiredN
	}

	if check(u0) {
		return u0, true
	}
	for delta := uint64(1); delta <= 8; delta++ {
		if u0 >= delta && check(u0-delta) {
			return u0 - delta, true
		}
		if check(u0 + delta) {
			return u0 + delta, true
		}
	}
	return 0, false
}

// simulateUintNBiased mirrors rapid's genUintNBiased exactly to verify our encoded words.
func simulateUintNBiased(maxVal, u0, u1 uint64) (uint64, bool) {
	bitlen := bits.Len64(maxVal)
	m := math.Max(8, (float64(bitlen)+48)/7)
	p := 1 / (m + 1)
	f := float64(u0&((uint64(1)<<53)-1)) * 0x1.0p-53
	n := uint64(math.Log1p(-f)/math.Log1p(-p)) + 1

	if int(n) < bitlen {
		bitlen = int(n)
	} else if int(n) >= 64-(16-int(m))*4 {
		bitlen = 65
	}

	var u uint64
	if bitlen <= 64 {
		u = u1 & bitmask64(uint(bitlen))
	} else {
		u = math.MaxUint64
	}
	if bitlen > 64 {
		u = maxVal
	}
	if u <= maxVal {
		return u, true
	}
	return 0, false
}

func bitmask64(n uint) uint64 {
	return uint64(1)<<n - 1
}
