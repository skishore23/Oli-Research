# Oli Research

Oli Research is the public record of Oli, an AI-assisted research system. Each study starts from a mathematical question and provides evidence readers can inspect or reproduce. The system itself is private.

**[48 studies](studies/README.md) · [18 reviewed Lean claims](formal/README.md) · [20 research dossiers](conjectures/README.md) · [Cite a result](CITING.md) · [Corrections and archive](archive/README.md)**

## Featured results

| Result | What it establishes | Evidence |
| --- | --- | --- |
| [Iterated Čech cohomology descent and site classification](studies/cech-cohomology-descent/README.md) | Proves universal ring-independent cyclic completeness (generalizing Carù Thm. 7.7 / thesis IV.32) over every nontrivial commutative ring $R$, categorical 0-cocycle lifting across joint models, a simultaneous refutation of Carù Prop. 8.2 / Thm. 8.4 (CCP) / Conj. 9.1 (thesis IV.34 / IV.36 / IV.41) on $K_4 - e$ at all depths $k \ge 0$, a complete two-way site classification for all connected finite simple graphs (complete iff tree or simple cycle), and the higher-dimensional sharpness witness $\mathcal{M}_{\mathrm{paw}}$ (complete at $k = 3$). | [Reviewed Lean theorem](studies/cech-cohomology-descent/README.md#lean-checked-claim) and [proof structure](studies/cech-cohomology-descent/README.md#proof-structure). |
| [Complete excluded-minor classification of Shannon-tight marginal scenarios](studies/simplicial-marginal-entropy/README.md) | For **every** finite downward-closed marginal scenario $M$ of arbitrary dimension, the closure of observable Shannon entropies equals the projection of all Shannon polymatroids **if and only if** $M$ avoids all five simplicial minors $K_5$, $W_5$, $\mathrm{Prism}^+$, $W_4^+$, and $\mathcal{Z}_4$ (generalizing Claims #14 and #16 to all finite simplicial complexes). | [Reviewed Lean theorem](studies/simplicial-marginal-entropy/README.md#lean-checked-claim) and [proof structure](studies/simplicial-marginal-entropy/README.md#proof-structure). |
| [Complete excluded-minor classification of pairwise entropy](studies/graph-minor-pair-entropy/README.md) | For **every** finite simple graph $G$, the closure of observable vertex-and-edge Shannon entropies equals the projection of all Shannon polymatroids **if and only if** $G$ has none of $K_5$, $W_5$, or $\mathrm{Prism}^+$ as a graph minor (generalizing Claim #14 from chordal graphs to all graphs). | [Reviewed Lean theorem](studies/graph-minor-pair-entropy/README.md#lean-checked-claim) and [proof structure](studies/graph-minor-pair-entropy/README.md#proof-structure). |
| [A counting proof for co-paving matroids](studies/rota-copaving/README.md) | Given $n$ disjoint bases of a rank-$n$ finite co-paving matroid, permute each row so every column is a basis. [Yan-cheng Lin’s earlier theorem](studies/rota-copaving/README.md#prior-work-and-correction) also allows overlapping bases. | [Lean theorem](studies/rota-copaving/README.md#lean-checked-claim) and [proof summary](studies/rota-copaving/README.md#proof-summary). |
| [Pairwise entropy on chordal graphs](studies/chordal-pair-entropy/README.md) | For every finite chordal graph $G$, the closure of observable vertex-and-edge Shannon entropies equals the projection of all Shannon polymatroids **if and only if** $G$ has neither $K_5$ nor $H_6$ as an induced subgraph (settling the chordal case of Fritz–Chaves §8, Question 3 in the closure formulation). | [Reviewed Lean theorem](studies/chordal-pair-entropy/README.md#lean-checked-claim) and [proof outline](studies/chordal-pair-entropy/README.md#proof-structure). |
| [Uniform exponential Alon–Jaeger–Tarsi bounds](studies/alon-jaeger-tarsi-uniform/README.md) | For every prime $p \ge 5$ and every invertible $M \in \mathrm{GL}_n(\mathbb{F}_p)$ with $n \le 7 \cdot 2^{p-4} - 2$, the proof gives a nonzero modular two-basis product and inhomogeneous AJT. The coefficient bound covers dimensions through 12 at $p=5$ and 54 at $p=7$. | [Reviewed Lean theorem](studies/alon-jaeger-tarsi-uniform/README.md#lean-checked-claim) and [standalone manuscript](studies/alon-jaeger-tarsi-uniform/MANUSCRIPT.md). |
| [Oli’s earlier bound for odd folded cubes](studies/odd-folded-cube-uniform/README.md) | Oli proved a storage upper bound for every odd dimension from 3 onward. In dimension 11 it lowered the bound from 638 to **572**. [Later resolution](conjectures/odd-folded-cube-storage/README.md). | [Reviewed Lean theorem for the earlier bound](studies/odd-folded-cube-uniform/README.md#lean-checked-claim) and [proof outline](studies/odd-folded-cube-uniform/README.md#proof-structure). |
| [Berner–Juhász dense-set game](conjectures/topology-grand-challenge/BERNER-JUHASZ.md) | A construction in ZFC gives a countable space where **neither player has a winning strategy**, addressing a problem in *Open Problems in Topology II*. | [Lean proof and kernel replay](conjectures/topology-grand-challenge/VERIFICATION.md). Expert review and priority remain open. |
| [Five-symbol shared relay](conjectures/shared-function-term-coding/EXACT-D5.md) | One table produces **401 distinct outputs** from 625 ordered inputs, improving on an earlier construction with 399. Two exhaustive searches establish the maximum. | [Witness and computational certificate](conjectures/shared-function-term-coding/reproduction/exact-five/). Outside replay and priority remain open. |
| [Exact memory for chronological replay](studies/chronological-replay-memory/README.md) | Two schedules give the same final distribution. Replaying the full sequence takes **three hidden states for one and four for the other**. The classification covers every finite schedule in the model. | [Reviewed Lean theorem](studies/chronological-replay-memory/README.md#lean-checked-claim) and [executable decision rule](formal/Publication/ChronologicalReplay/DepthDecision.lean). |

## Contributions to Lean libraries

If the first row is `0 1`, copying it preserves the original row but repeats a symbol in each column. [Oli’s Lean contributions](contributions/README.md) include a correction to this Latin rectangle exercise, proofs about infinite matchings and the Shapley value, and a decoder example with reproducible checks.

## Research frontier

**How often must an element occur in a union-closed family?** A [research draft on Frankl’s conjecture](conjectures/frankl-union-closed/README.md) proposes a lower bound of **40.423273%** ($11233338447/27789284894$) toward the conjectured 50%, improving on Oli’s earlier 40.421914% draft (`1b3a30a`). The exact rational certificate and all 46.8 million upstream template pairs have been replayed, and pure-kernel Lean 4.36.0 checks six supporting lemmas. External review of the full argument is pending.

**How many outputs must be lost when four senders use the same table?** If four inputs produce one output, they create six unordered pairs of colliding inputs but cost only three distinct outputs. Many collisions can concentrate on a few outputs.

The [shared-square manuscript](conjectures/shared-square-loss-bound/README.md) proposes an additional loss of at least $c q^{5/2}$ beyond the elementary bound for every shared table on a sufficiently large alphabet of size $q$, for a fixed $c>0$. This term grows more slowly than $q^3$. For powers of two, the interval for the limit inferior of the optimal loss divided by $q^3$ remains $[2,3]$.

The paper proof has an [independent internal derivation](conjectures/shared-square-loss-bound/COORDINATOR-VERIFICATION.md). Lean verification and external review are pending.

## What the comparisons show

A proof can be useful even when reusing it gives no measured advantage. In the Latin-square comparison, all five arms solved all 16 masked cases in each of three blocks. The experiment found no advantage from theorem reuse on that workload. The archive also retains failed approaches and corrections, including the four-cycle that refuted the original universal claim about binary transport. [Matched comparison](studies/latin-witness-capacity/data/five-arm-summary.json) · [Binary transport correction](studies/binary-periodic-transport/ERRATUM.md)

## More open questions

- [Somewhere-dense point-picking](conjectures/somewhere-dense-point-picking/README.md) has a Lean replay. Publication and priority review remain open.
- [Cubic constraint composition](conjectures/cubic-relative-distance/README.md) has a weight-32 witness. The weight-30 cases remain open.

## Reproduce or cite a result

Follow the reproduction instructions in the study. The [citation guide](CITING.md) links each reviewed result to its specification and a [BibTeX entry](results.bib) pinned to a specific commit. The [citation file](CITATION.cff) identifies the latest tagged release. Counterexamples, reproduction reports, and pointers to prior work are welcome. [Publication rules](formal/CONTRIBUTING.md) · [Issue tracker](https://github.com/skishore23/Oli-Research/issues)
