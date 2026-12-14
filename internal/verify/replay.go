package verify

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"regexp"
	"strings"
	"time"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/rapidmodel"
	"github.com/cheetahbyte/vek/internal/symexec"
)

// ReplayTimeout is the maximum time allowed for a single concrete replay `go test` invocation.
const ReplayTimeout = 30 * time.Second

// NewReplayFunc returns a symexec.ReplayFunc that concretely replays candidate counterexamples
// against the unmodified user test using `go test -rapid.failfile=...`.
func NewReplayFunc(ctx context.Context, target loader.Target) symexec.ReplayFunc {
	return func(cand symexec.Counterexample) (bool, string, error) {
		return Replay(ctx, target, cand)
	}
}

// Replay encodes cand into a temporary Rapid failfile and executes the unmodified test via `go test`.
func Replay(ctx context.Context, target loader.Target, cand symexec.Counterexample) (bool, string, error) {
	payload, err := EncodeFailFile(cand.Draws)
	if err != nil {
		return false, fmt.Sprintf("failfile encoding failed: %v", err), nil
	}

	tmpFile, err := os.CreateTemp("", "vek-replay-*.fail")
	if err != nil {
		return false, "", fmt.Errorf("create temp failfile: %w", err)
	}
	tmpPath := tmpFile.Name()
	defer os.Remove(tmpPath)

	if _, err := tmpFile.WriteString(payload); err != nil {
		_ = tmpFile.Close()
		return false, "", fmt.Errorf("write temp failfile: %w", err)
	}
	if err := tmpFile.Close(); err != nil {
		return false, "", fmt.Errorf("close temp failfile: %w", err)
	}

	runCtx, cancel := context.WithTimeout(ctx, ReplayTimeout)
	defer cancel()

	runPattern := "^" + regexp.QuoteMeta(target.TestName) + "$"
	cmd := exec.CommandContext(
		runCtx,
		"go", "test",
		"-v",
		"-count=1",
		"-run", runPattern,
		"-rapid.failfile="+tmpPath,
		"-rapid.checks=1",
		"-rapid.nofailfile",
		".",
	)
	cmd.Dir = target.PkgDir

	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out

	runErr := cmd.Run()
	output := out.String()

	if runCtx.Err() != nil {
		return false, "", fmt.Errorf("concrete replay timed out: %w", runCtx.Err())
	}
	if runErr == nil {
		return false, "test passed during concrete replay", nil
	}

	// Verify the failure was actually triggered by our failfile (rapid reports "after 0 tests:"
	// and references our failfile path when checkFailFile reproduces the failure).
	if !strings.Contains(output, tmpPath) || !strings.Contains(output, "after 0 tests:") {
		return false, "test failed, but failure was not attributed to the injected failfile", nil
	}

	// Verify that the drawn values printed by rapid match our counterexample.
	// Note: rapid logs draws using fmt "%#v", which formats unsigned integers as 0x%x.
	for _, d := range cand.Draws {
		expectedVal := formatRapidGoSyntax(d)
		expectedLine := fmt.Sprintf("[rapid] draw %s: %s", d.Label, expectedVal)
		if !strings.Contains(output, expectedLine) {
			return false, fmt.Sprintf("replayed draw mismatch: expected %q in rapid output", expectedLine), nil
		}
	}

	return true, "confirmed", nil
}

func formatRapidGoSyntax(d symexec.ConcreteDraw) string {
	switch d.Spec.Kind {
	case rapidmodel.GenBool:
		if d.Value.Bool {
			return "true"
		}
		return "false"
	case rapidmodel.GenSignedInt:
		return fmt.Sprintf("%d", d.Value.Signed())
	case rapidmodel.GenUnsignedInt:
		return fmt.Sprintf("0x%x", d.Value.Uint64)
	default:
		return d.FormatValue()
	}
}
