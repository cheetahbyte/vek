package verify

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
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

	runPattern := formatGoTestRunPattern(target.TestName)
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

	return verifyReplayOutput(output, tmpPath, cand)
}

// verifyReplayOutput strictly validates that the go test output proves:
// 1. Failure was triggered by tmpPath on check 0 ("after 0 tests:").
// 2. Drawn values in "Failed test output:" match cand.Draws in exact count, order, label, and value.
// 3. The exact failure source location (file:line) appears in the failure output.
func verifyReplayOutput(output, tmpPath string, cand symexec.Counterexample) (bool, string, error) {
	if !strings.Contains(output, tmpPath) || !strings.Contains(output, "after 0 tests:") {
		return false, "test failed, but failure was not attributed to the injected failfile", nil
	}

	// Isolate the final failed-test replay section emitted by rapid's checkTB.
	const marker = "Failed test output:"
	idx := strings.LastIndex(output, marker)
	if idx < 0 {
		return false, "rapid output missing 'Failed test output:' section", nil
	}
	failedSection := output[idx+len(marker):]

	// Extract all "[rapid] draw <label>: <val>" entries in exact execution order.
	// Note: inner draws inside rapid.Custom() are encoded in the bitstream but not logged by rapid.
	var visibleDraws []symexec.ConcreteDraw
	hasHidden := false
	for _, d := range cand.Draws {
		if d.HiddenFromLog {
			hasHidden = true
			continue
		}
		visibleDraws = append(visibleDraws, d)
	}

	actualDraws := extractRapidDraws(failedSection)
	if !hasHidden {
		if len(actualDraws) != len(visibleDraws) {
			return false, fmt.Sprintf("replayed draw count mismatch: got %d draws (%v), expected %d", len(actualDraws), actualDraws, len(visibleDraws)), nil
		}
		for i, d := range visibleDraws {
			expected := fmt.Sprintf("%s: %s", d.Label, formatRapidGoSyntax(d))
			if actualDraws[i] != expected {
				return false, fmt.Sprintf("replayed draw #%d mismatch: got %q, expected %q", i, actualDraws[i], expected), nil
			}
		}
	}

	// Confirm the failure source location (basename:line with non-digit boundary).
	if cand.FailPos.IsValid() {
		loc := fmt.Sprintf("%s:%d", filepath.Base(cand.FailPos.Filename), cand.FailPos.Line)
		if !containsExactLocation(output, loc) {
			return false, fmt.Sprintf("replayed failure location mismatch: expected %q in output", loc), nil
		}
	}

	return true, "confirmed", nil
}

// extractRapidDraws extracts exact "<label>: <value>" strings from "[rapid] draw ..." lines in order.
func extractRapidDraws(section string) []string {
	const prefix = "[rapid] draw "
	var draws []string
	for _, line := range strings.Split(section, "\n") {
		line = strings.TrimRight(line, "\r")
		if pos := strings.Index(line, prefix); pos >= 0 {
			draws = append(draws, line[pos+len(prefix):])
		}
	}
	return draws
}

// containsExactLocation reports whether s contains loc ("file.go:14") not immediately followed by another digit.
func containsExactLocation(s, loc string) bool {
	start := 0
	for {
		i := strings.Index(s[start:], loc)
		if i < 0 {
			return false
		}
		end := start + i + len(loc)
		if end >= len(s) || s[end] < '0' || s[end] > '9' {
			return true
		}
		start = start + i + 1
	}
}

func formatGoTestRunPattern(testName string) string {
	parts := strings.Split(testName, "/")
	for i, p := range parts {
		parts[i] = "^" + regexp.QuoteMeta(p) + "$"
	}
	return strings.Join(parts, "/")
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
			parts[i] = formatRapidGoSyntax(el)
		}
		return fmt.Sprintf("[]%s{%s}", d.Spec.TypeName, strings.Join(parts, ", "))
	default:
		return d.FormatValue()
	}
}
