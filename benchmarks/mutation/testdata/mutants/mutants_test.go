package mutants

import (
	"testing"

	"pgregory.net/rapid"
)

// 1. Off-by-one error: max frame size is 65535, but validation allows <= 65536.
func validateFrameSize(n int32) bool {
	return n >= 0 && n <= 65536 // MUTATION: should be <= 65535
}

func TestMutantOffByOne(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		n := rapid.Int32Range(0, 1000000).Draw(t, "n")
		if validateFrameSize(n) && n > 65535 {
			t.Fatal("accepted frame size exceeding uint16 max")
		}
	})
}

// 2. Rare integer overflow: guarded sum checks individual inputs < 1_500_000_000,
// which still overflows int32 when a + b > MaxInt32 (2_147_483_647).
func checkedAdd(a, b int32) (int32, bool) {
	if a < 0 || b < 0 {
		return 0, false
	}
	if a > 1500000000 || b > 1500000000 { // MUTATION: should check a > math.MaxInt32 - b
		return 0, false
	}
	return a + b, true
}

func TestMutantRareIntOverflow(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		a := rapid.Int32Range(0, 2000000000).Draw(t, "a")
		b := rapid.Int32Range(0, 2000000000).Draw(t, "b")
		sum, ok := checkedAdd(a, b)
		if ok && sum < a {
			t.Fatal("checkedAdd overflowed int32")
		}
	})
}

// 3. Incorrect comparison: threshold boundary uses <= instead of < at 100000.
func tierRate(units int32) int32 {
	if units <= 100000 { // MUTATION: should be units < 100000
		return 10
	}
	return 8
}

func TestMutantIncorrectComparison(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		u := rapid.Int32Range(0, 1000000).Draw(t, "units")
		rate := tierRate(u)
		if u >= 100000 && rate != 8 {
			t.Fatal("bulk tier rate not applied at threshold")
		}
	})
}

// 4. Rare combination of inputs: fails only when version==3, flags==7, and length==4096.
func processHeader(version, flags, length int32) int32 {
	if version == 3 && flags == 7 && length == 4096 { // MUTATION: faulty special-case branch
		return -1
	}
	return 0
}

func TestMutantRareCombination(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		version := rapid.Int32Range(0, 1000).Draw(t, "version")
		flags := rapid.Int32Range(0, 1000).Draw(t, "flags")
		length := rapid.Int32Range(0, 100000).Draw(t, "length")
		if processHeader(version, flags, length) < 0 {
			t.Fatal("unexpected error for valid header combination")
		}
	})
}

// 5. Missing validation branch: forgets to guard denom == offset, causing divide-by-zero.
func scaleRatio(num, denom, offset int32) int32 {
	// MUTATION: missing `if denom == offset { return 0 }`
	return num / (denom - offset)
}

func TestMutantMissingValidation(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		num := rapid.Int32Range(1, 1000000).Draw(t, "num")
		denom := rapid.Int32Range(1, 1000000).Draw(t, "denom")
		offset := rapid.Int32Range(1, 1000000).Draw(t, "offset")
		_ = scaleRatio(num, denom, offset)
	})
}
