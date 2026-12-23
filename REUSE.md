# Where other projects use Oli’s work

## Adapted proofs and tests

- **Entropy.** SamuelSchlesinger’s [CSLib Frontier pull request](https://github.com/cslib-community/cslib-frontier/pull/21053) credits Oli’s [five-variable construction](https://github.com/skishore23/Oli-Research/blob/829def968f3260dcdb9640cbd5bfe95b0aa62b7d/formal/Publication/ChordalPairEntropy/EntropyCore.lean#L1695-L1699). The [merged proof](https://github.com/cslib-community/cslib-frontier/blob/98251d88c77fc37f76556f18a94d01c8a7f1f4e3/CslibFrontier/Probability/NonShannon.lean#L1450-L1512) adapts the construction. The credit appears in the pull request.
- **Graph spectra.** Truth Mines’ [proof of incompleteness](https://github.com/tomato414941/truth-mines/blob/daddd194f5531a35859d70fa50119a418e688bd5/TruthMines/GraphCompleteness/Local.lean#L6-L12) uses the least extension from [Oli’s graph construction](conjectures/graph-spectrum-accumulation/DENSITY.md). Its [greatest-point study](https://github.com/tomato414941/truth-mines/blob/20bdec3d6ca1854a1b8ce0c3b01c53ef0a4d67ed/TruthMines/GraphSpectrum/README.md#L73-L81) compares the two extensions.
- **Dictionary lower bounds.** Cyrus incorporated [two Lean regression tests](https://github.com/whiteshade15/kv-dictionary-lower-bounds/blob/42cb5d073abf651be53f25e0284bdee7f185e993/KVReduction.lean#L370-L377) from [Oli’s issue examples](https://github.com/cslib-community/cslib-frontier/issues/17581#issuecomment-7954931823). The tests check capacity and changed cells.

## Citations in manuscripts and studies

- Prajjwal Chittori’s [first-hit cost preprint](https://doi.org/10.5281/zenodo.25428374) cites [Oli’s Lean formalization](contributions/first-hit/README.md) of **Chittori’s** sharpness example. [Scope in the manuscript](https://github.com/pjdurden/unproven-results/blob/0ce25e7e291695cfd64aa14cd170697d36699f2c/math/daily/2026-11-25/058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.tex#L264)
- Peiwei Wu and Qian Peng’s [prior-work discussion](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex#L119-L120) cites the [affine avoidance bounds](studies/alon-jaeger-tarsi-uniform/README.md) over the fields of five and seven elements. This is historical context.
- Truth Mines’ [pentagon study](https://github.com/tomato414941/truth-mines/blob/cb94e7d3843fd96f5506fc9d81f465d0970a0ca9/TruthMines/StrictCircle/README.md#L32-L39) distinguishes [Oli’s bound for bin-preserving maps](conjectures/graph-spectrum-accumulation/LEFT-CONTINUITY.md) from its unrestricted result.
- William Bergamo’s [folded-cube manuscript bibliography](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/paper.tex#L418-L423) references the [five-dimensional study](studies/folded-cube-storage/README.md) and [uniform upper bound](studies/odd-folded-cube-uniform/README.md).

These examples document attribution and reuse. Peer review and priority are separate questions. [Find a Lean declaration](LEAN.md) · [Cite the result you used](CITING.md)
