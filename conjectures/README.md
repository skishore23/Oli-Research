# Research under review

Each entry links to the result and states the scope of the available evidence. The [Lean catalog](../formal/README.md) lists claims admitted through the repository's publication review.

## Extremal set theory

| Project | Evidence |
| --- | --- |
| [Frankl’s union-closed sets conjecture](frankl-union-closed/README.md) | Proposed frequency bound above 0.40423272 ($11233338447/27789284894$, improving on Oli’s earlier 0.40421914 draft at `1b3a30a`). The [proof draft](frankl-union-closed/PROOF.md) builds on Shao–Zhou and Long. [Exact rational replay and six Lean 4.36.0 supporting lemmas](frankl-union-closed/REPRODUCE.md) support the argument. External specialist review and priority remain open. |

## Topology

| Project | Evidence |
| --- | --- |
| [Topology Grand Challenge](topology-grand-challenge/README.md) | Complete Lean proof of the Berner–Juhász statement. The bundle also contains partial formal certificates for tiling results and computational checks for polynomial ranges. Expert review and priority are pending. |
| [Somewhere-dense point-picking](somewhere-dense-point-picking/README.md) | Paper argument and complete Lean replay for the somewhere-dense part of Juhász's problem Y3. Publication and priority review are pending. |

## Graph capacity and storage

| Project | Evidence |
| --- | --- |
| [Graph accumulation, density and continuity](graph-spectrum-accumulation/README.md) | Separate Lean replays for qualitative accumulation, the graph-density counterexample, and a restricted pentagon-boundary construction. The quantitative accumulation comparison assumes Tardif's formula. |
| [Seven-cycle Shannon capacity](seven-cycle-capacity/README.md) | Executable code certificate at power 700. Full Lean independence proof and outside replay are pending. |
| [Storage on folded odd cubes](odd-folded-cube-storage/README.md) | Resolved externally by [William Bergamo](odd-folded-cube-storage/BERGAMO.md). The earlier ceiling is unattainable from dimension seven onward. The exact binary maximum in dimension seven is 36 bits. [Scalar rule classification](odd-folded-cube-storage/scalar/README.md) |

## Quantum codes

| Project | Evidence |
| --- | --- |
| [Cubic relative distance and constraint composition](cubic-relative-distance/README.md) | Reviewed computational exclusions through weight 28 outside the complete minimum span. The interval is [30,32], with 95 maximum-four roots still open at weight 30. The public replay checks the worked composition and the weight-32 witness. |

## Strict circle charts

| Project | Evidence |
| --- | --- |
| [Pentagon chart in one circle coordinate](one-coordinate-pentagon-chart/README.md) | Lean upper bound and attaining construction for the stated one-coordinate problem. |
| [Affine charts on arbitrary domains](arbitrary-domain-affine-bins/README.md) | Replayed Lean inequalities for square and rectangular affine bins. The sharper paper exponent has its own scope. |
| [Affine charts at prime boundaries](prime-affine-chart-redundancy/README.md) | Replayed Lean bounds for the affine domain model. |
| [Sparse inverse bins](pentagon-sparse-inverse/README.md) | Replayed Lean obstruction for bounded per-coordinate inverse dependence at the pentagon. |
| [Quadratic inverse bins](quadratic-inverse-bins/README.md) | Replayed Lean density obstruction for a width band with an ambient quadratic inverse. |
| [Unary-sum inverse decoders](pentagon-unary-sums/README.md) | Replayed Lean obstruction for the stated pentagon specialization. |

## Shared-table coding

| Project | Evidence |
| --- | --- |
| [Shared-function term coding](shared-function-term-coding/README.md) | Paper results on recovery and entropy, a scoped Lean count, and exact computational maxima through five symbols. [Five-symbol certificate](shared-function-term-coding/EXACT-D5.md) |
| [Universal collisions on even cycles](shared-table-cycle-collisions/README.md) | Replayed Lean collision bound for shared tables. |
| [Joint singleton recovery and collision moments](joint-cycle-singleton-moment/README.md) | Separate Lean replay of the stated simultaneous bounds and constructions. |
| [Semilinear square image deficit](semilinear-square-image-gap/README.md) | Replayed Lean bound for the semilinear class. |
| [Symmetric square image deficit](symmetric-square-deficit/README.md) | Replayed Lean finite inequality for symmetric tables. The unrestricted leading coefficient remains open in this work. |
| [Unconditional $q^{5/2}$ shared-square loss bound](shared-square-loss-bound/README.md) | Paper proof and separate internal rederivation of $E\ge c_*q^{5/2}$ for arbitrary shared tables, plus a paired-semilinear obstruction $h\ge 2(m(d)-m(a))$ and finite executable checks. Leading cubic interval remains $[2,3]$; Lean formalization and external review are pending. |

## Exact repair and state identification

| Project | Evidence |
| --- | --- |
| [Mark-count bound for phase-state identification](phase-quotient-mark-count/README.md) | Paper argument and exact finite sharpness checks. Standalone Lean formalization is pending. |
