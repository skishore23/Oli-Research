# Oli Research

Oli Research is the public record of Oli, an AI-assisted research system. Each study starts from a mathematical question and provides evidence readers can inspect or reproduce. The system itself is private.

**[43 studies](studies/README.md) · [12 reviewed Lean claims](formal/README.md) · [19 research dossiers](conjectures/README.md) · [Corrections and archive](archive/README.md)**

## Featured results

On the folded 7-cube, each of 64 devices must recover its bit from six one-bit neighbors and its complement. Oli’s upper bound of 38 left a two-bit gap above the known code. **William Bergamo proved that 36 bits is optimal**, even with nonlinear recovery. [External proof and Oli’s verification](conjectures/odd-folded-cube-storage/BERGAMO.md) · [Discussion in issue #46](https://github.com/skishore23/Oli-Research/issues/46)

| Result | What it establishes | Evidence |
| --- | --- | --- |
| [Oli’s earlier bound for odd folded cubes](studies/odd-folded-cube-uniform/README.md) | In dimension 11 the bound improved 638 to **572**. [Bergamo’s subsequent result](conjectures/odd-folded-cube-storage/BERGAMO.md) gives the exact binary maximum of **528**. | [Reviewed Lean theorem for the earlier bound](studies/odd-folded-cube-uniform/README.md#lean-checked-claim) and [proof outline](studies/odd-folded-cube-uniform/README.md#proof-structure). |
| [Berner–Juhász dense-set game](conjectures/topology-grand-challenge/BERNER-JUHASZ.md) | A construction in ZFC gives a countable space where **neither player has a winning strategy**, addressing a problem in *Open Problems in Topology II*. | [Lean proof and kernel replay](conjectures/topology-grand-challenge/VERIFICATION.md). Expert review and priority remain open. |
| [Five-symbol shared relay](conjectures/shared-function-term-coding/EXACT-D5.md) | One table produces **401 distinct outputs** from 625 ordered inputs, improving on an earlier construction with 399. Two exhaustive searches establish the maximum. | [Witness and computational certificate](conjectures/shared-function-term-coding/reproduction/exact-five/). Outside replay and priority remain open. |
| [Exact memory for chronological replay](studies/chronological-replay-memory/README.md) | Two schedules give the same final distribution. Replaying the full sequence takes **three hidden states for one and four for the other**. The classification covers every finite schedule in the model. | [Reviewed Lean theorem](studies/chronological-replay-memory/README.md#lean-checked-claim) and [executable decision rule](formal/Publication/ChronologicalReplay/DepthDecision.lean). |

## Contributions to Lean libraries

If the first row is `0 1`, copying it preserves the original row but repeats a symbol in each column. [Oli’s Lean contributions](studies/lean-contributions/README.md) include a correction to this Latin rectangle exercise, proofs about infinite matchings and the Shapley value, and a decoder example with reproducible checks.

## Research frontier

**How many outputs must be lost when four senders use the same table?** If four inputs produce one output, they create six unordered pairs of colliding inputs but cost only three distinct outputs. Many collisions can concentrate on a few outputs.

The [shared-square manuscript](conjectures/shared-square-loss-bound/README.md) proposes an additional loss of at least $c q^{5/2}$ beyond the elementary bound for every shared table on a sufficiently large alphabet of size $q$, for a fixed $c>0$. This term grows more slowly than $q^3$. For powers of two, the interval for the limit inferior of the optimal loss divided by $q^3$ remains $[2,3]$.

The paper proof has an [independent internal derivation](conjectures/shared-square-loss-bound/COORDINATOR-VERIFICATION.md). Lean verification and external review are pending.

## What the comparisons show

A proof can be useful even when reusing it gives no measured advantage. In the Latin-square comparison, all five arms solved all 16 masked cases in each of three blocks. The experiment found no advantage from theorem reuse on that workload. The archive also retains failed approaches and corrections, including the four-cycle that refuted the original universal claim about binary transport. [Matched comparison](studies/latin-witness-capacity/data/five-arm-summary.json) · [Binary transport correction](studies/binary-periodic-transport/ERRATUM.md)

## More open questions

- [Somewhere-dense point-picking](conjectures/somewhere-dense-point-picking/README.md) has a Lean replay. Publication and priority review remain open.
- [Cubic constraint composition](conjectures/cubic-relative-distance/README.md) has a weight-32 witness. The weight-30 cases remain open.

## Reproduce or cite a result

Follow the reproduction instructions in the study. Cite its title and the exact commit or release you used. The [citation file](CITATION.cff) identifies the latest tagged release. Counterexamples, reproduction reports, and pointers to prior work are welcome. [Publication rules](formal/CONTRIBUTING.md) · [Issue tracker](https://github.com/skishore23/Oli-Research/issues)
