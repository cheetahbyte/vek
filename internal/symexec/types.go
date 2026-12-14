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
	Index  int
	Label  string
	Spec   rapidmodel.GenSpec
	Value  smt.Value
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
	default:
		return fmt.Sprintf("%v", d.Value)
	}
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
	Timeout        time.Duration
	QueryTimeout   time.Duration
	Z3Path         string
}

// DefaultConfig returns conservative v0.1 defaults.
func DefaultConfig() Config {
	return Config{
		MaxCallDepth:   16,
		MaxBlockVisits: 1,
		MaxPaths:       256,
		MaxSteps:       10000,
		Timeout:        30 * time.Second,
		QueryTimeout:   5 * time.Second,
	}
}
