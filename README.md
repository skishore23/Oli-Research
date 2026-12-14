# Oli Research

Oli Research is the public record of Oli, an AI-assisted research system. Each study starts from a mathematical question and provides evidence readers can inspect or reproduce. The system itself is private.

**[Reviewed Lean claims](formal/README.md) · [Studies by topic](studies/README.md) · [Research under review](conjectures/README.md) · [Corrections and archive](archive/README.md)**

Earlier releases use the name *Emergent Discoveries*. The [commit history](https://github.com/skishore23/Oli-Research/commits/main/) includes work since the [latest tagged release](https://github.com/skishore23/Oli-Research/releases/latest).

## Featured results

| Result | Contribution | Evidence |
| --- | --- | --- |
| [Berner–Juhász dense-set game](conjectures/topology-grand-challenge/BERNER-JUHASZ.md) | A ZFC construction for a problem posed in *Open Problems in Topology II*. The proof connects Dow's tree construction to sequence amalgamation and checks counterplays against both players. | [Complete Lean proof and kernel replay](conjectures/topology-grand-challenge/VERIFICATION.md). Expert review and priority are pending. |
| [Five-symbol shared relay](conjectures/shared-function-term-coding/EXACT-D5.md) | A table produces 401 distinct outputs on Riis's ordered-image objective. Two exhaustive searches certify the upper bound. | [Executable witness and search](conjectures/shared-function-term-coding/reproduction/exact-five/). The upper certificate is computational. Outside replay and priority are pending. |
| [Exact memory for chronological replay](studies/chronological-replay-memory/README.md) | Two schedules with the same terminal law need three and four hidden states to reproduce the full chronological law. The classification covers every finite schedule in the model. | [Reviewed Lean claim](studies/chronological-replay-memory/README.md#lean-checked-claim) and an [executable decision rule](formal/Publication/ChronologicalReplay/DepthDecision.lean). |

## What the research workflow shows

These cases show how the project connects existing mathematics to an external question, finds and certifies a finite optimum, and proves a structural rule over a family of problems. Start with each worked example, then follow the proof or replay to see which claims it supports.

Comparative performance has separate evidence. In the Latin-square comparison, all five arms solved all 16 masked cases in each of three blocks. The experiment found no advantage from theorem reuse on that workload. The archive also retains failed approaches and corrections, including the four-cycle that refuted the original universal claim about binary transport. [Matched comparison](studies/latin-witness-capacity/data/five-arm-summary.json) · [Binary transport correction](studies/binary-periodic-transport/ERRATUM.md)

## How to read the evidence

- [Lean catalog](formal/README.md) lists the exact claims admitted through the repository's review and publication checks.
- [Studies](studies/README.md) links to reviewed studies and historical reports by topic.
- [Research under review](conjectures/README.md) identifies the checked results and open questions in each dossier.
  - [Somewhere-dense point-picking](conjectures/somewhere-dense-point-picking/README.md) includes a Lean replay. Publication and priority review remain open.
  - [Cubic constraint composition](conjectures/cubic-relative-distance/README.md) includes a weight-32 witness and identifies the open weight-30 cases.
- [Research archive](archive/README.md) preserves earlier results, comparisons, corrections, and release history.

## Reproduce or cite a result

Follow the reproduction instructions in the study. Cite its title and the exact commit or release you used. The [citation file](CITATION.cff) identifies the latest tagged release. Counterexamples, reproduction reports, and pointers to prior work are welcome. [Publication rules](formal/CONTRIBUTING.md) · [Issue tracker](https://github.com/skishore23/Oli-Research/issues)
