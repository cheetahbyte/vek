package symexec

import (
	"fmt"
	"go/token"
	"time"

	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/smt"
)

// Outcome is the explicit verification outcome for a Rapid property test.
type Outcome int

const (
	OutcomeFail Outcome = iota
	OutcomeProven
	OutcomeBounded
	OutcomeUnknown
)

func (o Outcome) String() string {
	switch o {
	case OutcomeFail:
		return "FAIL"
	case OutcomeProven:
		return "PROVEN"
	case OutcomeBounded:
		return "BOUNDED"
	case OutcomeUnknown:
		return "UNKNOWN"
	default:
		return "INVALID"
	}
}

// ConcreteDraw is a concrete assignment to a single rapid Draw in execution order.
type ConcreteDraw struct {
	Index       int
	Label       string
	Spec        rapidmodel.GenSpec
	Value       smt.Value
	StrVal      string         // populated for GenString
	SliceVals   []ConcreteDraw // populated for GenSlice
	SampleIndex   int            // populated for GenSampledFrom
	SampleStr     string         // human-readable sampled value for GenSampledFrom
	HiddenFromLog bool           // true for inner draws inside rapid.Custom
}

// FormatValue returns a human-readable representation of the drawn value.
func (d ConcreteDraw) FormatValue() string {
	switch d.Spec.Kind {
	case rapidmodel.GenBool:
		if d.Value.Bool {
			return "true"
		}
		return "false"
	case rapidmodel.GenSignedInt:
		return fmt.Sprintf("%d", d.Value.Signed())
	case rapidmodel.GenUnsignedInt:
		return fmt.Sprintf("%d", d.Value.Uint64)
	case rapidmodel.GenString:
		return fmt.Sprintf("%q", d.StrVal)
	case rapidmodel.GenSampledFrom:
		if d.SampleStr != "" {
			return d.SampleStr
		}
		return fmt.Sprintf("%d", d.SampleIndex)
	case rapidmodel.GenSlice:
		parts := make([]string, len(d.SliceVals))
		for i, el := range d.SliceVals {
			parts[i] = el.FormatValue()
		}
		return fmt.Sprintf("[]%s{%s}", d.Spec.TypeName, joinComma(parts))
	default:
		return fmt.Sprintf("%v", d.Value)
	}
}

func joinComma(parts []string) string {
	if len(parts) == 0 {
		return ""
	}
	out := parts[0]
	for _, p := range parts[1:] {
		out += ", " + p
	}
	return out
}

// Counterexample represents a failing execution discovered by symbolic execution.
type Counterexample struct {
	Draws         []ConcreteDraw
	Reason        string
	FailPos       token.Position
	ReplayConfirm bool
	ReplayDetail  string
}

// Result is the complete verification result for a single rapid.Check target.
type Result struct {
	TestName       string
	CheckPos       token.Position
	Outcome        Outcome
	Counterexample *Counterexample
	Details        []string // reasons for UNKNOWN or BOUNDED
	PathsExplored  int
	Duration       time.Duration
}

// ReplayFunc verifies a candidate counterexample concretely against the unmodified Rapid test.
// It returns (confirmed, reasonFromReplay, err).
type ReplayFunc func(c Counterexample) (confirmed bool, detail string, err error)

// Config controls symbolic execution bounds and timeouts.
type Config struct {
	MaxCallDepth   int
	MaxBlockVisits int // max visits per block in a single call frame (1 = no loops)
	MaxPaths       int
	MaxSteps       int
	MaxSeqLen      int // max bounded length for symbolic strings & slices
	Timeout        time.Duration
	QueryTimeout   time.Duration
	Z3Path         string
}

// DefaultConfig returns conservative defaults.
func DefaultConfig() Config {
	return Config{
		MaxCallDepth:   16,
		MaxBlockVisits: 1,
		MaxPaths:       256,
		MaxSteps:       10000,
		MaxSeqLen:      6,
		Timeout:        30 * time.Second,
		QueryTimeout:   5 * time.Second,
	}
}
