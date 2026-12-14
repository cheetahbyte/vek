package report

import (
	"encoding/json"
	"fmt"
	"go/token"
	"io"
	"path/filepath"

	"github.com/cheetahbyte/vek/internal/symexec"
)

// JSONDraw is the machine-readable representation of a counterexample draw.
type JSONDraw struct {
	Index int    `json:"index"`
	Label string `json:"label"`
	Type  string `json:"type"`
	Value string `json:"value"`
}

// JSONCounterexample is the machine-readable representation of a counterexample.
type JSONCounterexample struct {
	Draws         []JSONDraw `json:"draws"`
	Reason        string     `json:"reason"`
	FailLocation  string     `json:"fail_location,omitempty"`
	ReplayConfirm bool       `json:"replay_confirmed"`
	ReplayDetail  string     `json:"replay_detail,omitempty"`
}

// JSONResult is the machine-readable representation of a single verification result.
type JSONResult struct {
	TestName       string              `json:"test_name"`
	Location       string              `json:"location,omitempty"`
	Outcome        string              `json:"outcome"`
	Counterexample *JSONCounterexample `json:"counterexample,omitempty"`
	Details        []string            `json:"details,omitempty"`
	PathsExplored  int                 `json:"paths_explored"`
	DurationMs     float64             `json:"duration_ms"`
}

// FormatJSON writes results as a JSON array to w.
func FormatJSON(w io.Writer, baseDir string, results []symexec.Result) error {
	out := make([]JSONResult, 0, len(results))
	for _, res := range results {
		pos := res.CheckPos
		if res.Outcome == symexec.OutcomeFail && res.Counterexample != nil && res.Counterexample.FailPos.IsValid() {
			pos = res.Counterexample.FailPos
		}
		jr := JSONResult{
			TestName:      res.TestName,
			Outcome:       res.Outcome.String(),
			Details:       res.Details,
			PathsExplored: res.PathsExplored,
			DurationMs:    float64(res.Duration.Microseconds()) / 1000.0,
		}
		if pos.IsValid() {
			jr.Location = formatPos(baseDir, pos)
		}
		if res.Counterexample != nil {
			ce := res.Counterexample
			draws := make([]JSONDraw, len(ce.Draws))
			for i, d := range ce.Draws {
				draws[i] = JSONDraw{
					Index: d.Index,
					Label: d.Label,
					Type:  d.Spec.TypeName,
					Value: d.FormatValue(),
				}
			}
			jce := &JSONCounterexample{
				Draws:         draws,
				Reason:        ce.Reason,
				ReplayConfirm: ce.ReplayConfirm,
				ReplayDetail:  ce.ReplayDetail,
			}
			if ce.FailPos.IsValid() {
				jce.FailLocation = formatPos(baseDir, ce.FailPos)
			}
			jr.Counterexample = jce
		}
		out = append(out, jr)
	}

	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	return enc.Encode(out)
}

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
