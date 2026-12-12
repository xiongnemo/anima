package diag

import (
	"fmt"
	"io"
	"strings"

	"github.com/xiongnemo/anima/internal/studio"
	"github.com/xiongnemo/anima/internal/verify/dist"
	"github.com/xiongnemo/anima/internal/verify/lts"
	"github.com/xiongnemo/anima/internal/verify/petri"
	"github.com/xiongnemo/anima/internal/verify/rel"
	"github.com/xiongnemo/anima/internal/verify/spark"
)

type KernelResult struct {
	Name    string `json:"name"`
	Status  string `json:"status"`
	Summary string `json:"summary"`
}

func boundedLabel(status string) string {
	if strings.EqualFold(status, "proved") {
		return Bounded
	}
	return status
}

// WriteVerification uses the same status and detail lines for CLI and WASM.
func WriteVerification(out, errOut io.Writer, explain bool, rep *Report, sp *spark.Report, lr *lts.Report, pr *petri.Report, rr *rel.Report, dr *dist.Report) []KernelResult {
	kernels := []KernelResult{
		{"SPARK + AnimaSMT", rep.Summary[KernelSpark].Status, fmt.Sprintf("%d proved, %d failed, %d unknown", sp.Proved, sp.Failed, sp.Unknown)},
		{"FSP/LTSA & Typestate", rep.Summary[KernelLTS].Status, fmt.Sprintf("%d system(s), %d typestate error(s)", len(lr.Systems), len(lr.TypestateErrors))},
		{"Petri / WF-Net", rep.Summary[KernelPetri].Status, fmt.Sprintf("%d workflow(s)", len(pr.Workflows))},
		{"Bounded Relational (Alloy/Kodkod)", rep.Summary[KernelRel].Status, fmt.Sprintf("%d model(s), %d passed in scope, %d failed", len(rr.Models), rr.Proved, rr.Failed)},
		{"Distributed Protocol BMC", rep.Summary[KernelDist].Status, fmt.Sprintf("%d protocol(s), %d passed in bound, %d failed, %d unknown", len(dr.Protocols), dr.Proved, dr.Failed, dr.Unknown)},
	}
	header := func(i int) {
		k := kernels[i]
		fmt.Fprintf(out, "[%d/%d] %s: %s (%s)\n", i+1, len(kernels), k.Name, k.Status, k.Summary)
	}
	header(0)
	if explain {
		for _, vc := range sp.VCs {
			fmt.Fprintf(out, "      - [%s] %s (%s): %s | %s\n", vc.Status, vc.Name, vc.Span, vc.Formula, vc.Explain)
		}
	}
	for _, e := range sp.Errors() {
		fmt.Fprintf(errOut, "      ERROR: %s\n", e)
	}

	header(1)
	for _, sr := range lr.Systems {
		status := "PROVED"
		if len(sr.ChecksRun) == 0 {
			status = "NOT APPLICABLE"
		}
		if len(sr.Failures) > 0 {
			status = fmt.Sprintf("FAIL (%d violation(s))", len(sr.Failures))
		}
		fmt.Fprintf(out, "      - System %-18s states=%-5d edges=%-6d SCCs=%-4d checks=%d -> %s\n",
			sr.SystemName, sr.NumStates, sr.NumEdges, sr.NumSCCs, len(sr.ChecksRun), status)
		for _, cex := range sr.Failures {
			fmt.Fprintf(errOut, "      VIOLATION: %s\n", cex.Violation)
			fmt.Fprintln(errOut, studio.FormatSequenceMermaid(&cex))
		}
	}
	for _, te := range lr.TypestateErrors {
		fmt.Fprintf(errOut, "      TYPESTATE ERROR (%s in %s): %s\n", te.Span, te.Func, te.Message)
	}
	for _, be := range lr.BuildErrors {
		fmt.Fprintf(errOut, "      LTS BUILD ERROR: %s\n", be)
	}

	header(2)
	for _, wr := range pr.Workflows {
		fmt.Fprintf(out, "      - Workflow %-16s places=%d trans=%d markings=%d bounded=%v 1_safe=%v sound=%v short_circuit_L4=%v\n",
			wr.Name, wr.Places, wr.Transitions, wr.ReachableMarkings, wr.Bounded, wr.OneSafe, wr.Sound, wr.ShortCircuitL4)
		for _, e := range wr.Errors {
			fmt.Fprintf(errOut, "      PETRI ERROR (%s): %s\n", wr.Name, e)
		}
	}
	for _, ce := range pr.CallErrors {
		fmt.Fprintf(errOut, "      PETRI RESOURCE ERROR: %s\n", ce)
	}

	header(3)
	for _, mr := range rr.Models {
		for _, chk := range mr.Checks {
			if explain || chk.Status == rel.StatusFailed {
				line := fmt.Sprintf("      - [%s] %s (%s): %s", boundedLabel(string(chk.Status)), chk.Name, chk.Span, chk.Explain)
				if chk.Witness != "" {
					line += " | " + chk.Witness
				}
				if chk.Status == rel.StatusFailed {
					fmt.Fprintln(errOut, line)
				} else {
					fmt.Fprintln(out, line)
				}
			}
		}
	}

	header(4)
	for _, pr := range dr.Protocols {
		fmt.Fprintf(out, "      - Protocol %-16s states=%-6d depth=%d/%d exhaustive=%v\n",
			pr.Name, pr.StatesExplored, pr.MaxDepth, pr.Bound, pr.Exhaustive)
		for _, chk := range pr.Checks {
			if explain || chk.Status != dist.StatusProved {
				line := fmt.Sprintf("        [%s] %s (%s): %s", boundedLabel(string(chk.Status)), chk.Name, chk.Span, chk.Explain)
				if chk.Status != dist.StatusProved {
					fmt.Fprintln(errOut, line)
					if chk.Trace != nil {
						fmt.Fprintln(errOut, dist.FormatTraceMermaid(chk.Trace))
					}
				} else {
					fmt.Fprintln(out, line)
					if explain && chk.Trace != nil {
						fmt.Fprintln(out, dist.FormatTraceMermaid(chk.Trace))
					}
				}
			}
		}
	}

	if rep.OK {
		fmt.Fprintln(out, "\n[RESULT] ALL APPLICABLE CHECKS PASSED")
	}
	return kernels
}
