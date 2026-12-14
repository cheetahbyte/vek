package report

import (
	"fmt"
	"go/token"
	"io"
	"path/filepath"

	"github.com/cheetahbyte/vek/internal/symexec"
)

// FormatResult writes a single verification result in human-readable form to w.
func FormatResult(w io.Writer, baseDir string, res symexec.Result) {
	pos := res.CheckPos
	if res.Outcome == symexec.OutcomeFail && res.Counterexample != nil && res.Counterexample.FailPos.IsValid() {
		pos = res.Counterexample.FailPos
	}

	fmt.Fprintf(w, "%-7s %s\n", res.Outcome.String(), res.TestName)
	if pos.IsValid() {
		fmt.Fprintf(w, "  %s\n", formatPos(baseDir, pos))
	}

	switch res.Outcome {
	case symexec.OutcomeFail:
		ce := res.Counterexample
		if ce != nil {
			if len(ce.Draws) > 0 {
				fmt.Fprintf(w, "\n  Counterexample:\n")
				for _, d := range ce.Draws {
					fmt.Fprintf(w, "    %s = %s\n", d.Label, d.FormatValue())
				}
			}
			fmt.Fprintf(w, "\n  Reason: %s\n", ce.Reason)
			replayStatus := "unconfirmed"
			if ce.ReplayConfirm {
				replayStatus = "confirmed"
			}
			fmt.Fprintf(w, "  Concrete replay: %s\n", replayStatus)
		}
	case symexec.OutcomeBounded:
		for _, d := range res.Details {
			fmt.Fprintf(w, "  Bound: %s\n", d)
		}
	case symexec.OutcomeUnknown:
		for _, d := range res.Details {
			fmt.Fprintf(w, "  Reason: %s\n", d)
		}
	case symexec.OutcomeProven:
		// All supported paths exhaustively verified.
	}
	fmt.Fprintln(w)
}

func formatPos(baseDir string, pos token.Position) string {
	file := pos.Filename
	if baseDir != "" {
		if rel, err := filepath.Rel(baseDir, file); err == nil && rel != "" {
			file = rel
		}
	}
	return fmt.Sprintf("%s:%d", file, pos.Line)
}
