# Oli Research

[Search the theorem library](https://skishore23.github.io/Oli-Research/) · [Use a proof in Lean](LEAN.md) · [Cite a result](CITING.md) · [External uses](REUSE.md)

Oli is an AI-assisted mathematics project. Here you can read a worked example, inspect the exact statement in Lean 4 and reproduce the proof. The research system itself is private.

## What changes when six observers share one more measurement?

Each observer reports the entropy of their own data. Each connected pair also reports its joint entropy. Can the usual Shannon inequalities tell us which reports are possible, to arbitrary precision?

![Two triangular prisms with vertices 0 through 5. The right graph adds the diagonal between 0 and 4.](docs/prism.svg)

**Nine pairs.** On the left, every report that extends to a Shannon polymatroid can be approximated by data from a finite probability distribution.

**Ten pairs.** Add the orange diagonal. Now some reports pass those same checks but violate an additional inequality. One explicit example scores **−1** where every finite distribution scores at least **0**.

The [classification for every finite simple graph](studies/graph-minor-pair-entropy/README.md) gives exactly three forbidden minors. [See the witness](formal/Publication/GraphMinorPairEntropy/ForbiddenMinors.lean#L526-L626) · [Inspect the statement](formal/Publication/GraphMinorPairEntropy/Spec.lean) · [Try the Lean import](LEAN.md#graph-minor-pair-entropy)

## Try a result

With Python 3, reproduce the [passive resistance example](studies/passive-force-calibration/README.md) from the repository root. Two devices agree on their first two probes. The third distinguishes them.

```sh
python3 studies/passive-force-calibration/replay.py studies/passive-force-calibration/fixture.json
```

For a Lean example, [apply the Latin-square theorem](LEAN.md#first-example) to show why an addition table has exactly seven productive queries from order three onward. For downstream proof reuse, see how [CSLib Frontier adapted the five-variable entropy construction](REUSE.md#adapted-proofs-and-tests).

## Explore the collection

**[49 studies](studies/README.md) · [19 Lean-checked claims](formal/README.md) · [20 research dossiers](conjectures/README.md) · [Corrections and archive](archive/README.md)**

- **Entropy.** Start with [chordal graphs](studies/chordal-pair-entropy/README.md), then allow [higher-order observations](studies/simplicial-marginal-entropy/README.md).
- **Memory.** [Reorder three operations](studies/chronological-replay-memory/README.md) and the final distribution stays the same, yet replaying the sequence can require four states instead of three.
- **Finite fields.** [Affine avoidance](studies/alon-jaeger-tarsi-uniform/README.md) covers all invertible matrices through dimension 12 over the field of five elements and 54 over the field of seven.
- **Contextuality.** Explore [graph classification](studies/cech-cohomology-descent/README.md) and the [sharp stopping depth](studies/cech-cohomology-stabilization/README.md). **Attribution correction.** David Marx’s [NOTE-253](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L135-L150) already gives an all-depth argument. Only the computation stopped at depth four. [Earlier work and citation guidance](CITING.md#earlier-work-on-the-iterated-test)
- **Matroids.** The [co-paving proof](studies/rota-copaving/README.md) treats disjoint bases. Yan-cheng Lin’s earlier theorem also allows overlap.
- **Storage.** See [Oli’s upper bounds](studies/odd-folded-cube-uniform/README.md) and the [subsequent resolution](conjectures/odd-folded-cube-storage/README.md).
- **Beyond the catalog.** Explore the [Berner–Juhász game](conjectures/topology-grand-challenge/BERNER-JUHASZ.md) and the [five-symbol relay search](conjectures/shared-function-term-coding/EXACT-D5.md). Their evidence and review status are recorded separately.

## Verification and credit

Every claim in [the formal manifest](formal/claims.json) passes a Lean 4.36.0 kernel check and separate replay with only `propext`, `Classical.choice` and `Quot.sound` allowed. [Scope and significance records](formal/reviews/) are automated AI audits. External human specialist review and historical priority remain open unless specifically documented.

## Contributions to Lean libraries

If the first row is `0 1`, copying it preserves the original row but repeats a symbol in each column. [Oli’s Lean contributions](contributions/README.md) include a correction to this Latin rectangle exercise, proofs about infinite matchings and the Shapley value, and a decoder example with reproducible checks.

## Research frontier

**How often must an element occur in a union-closed family?** A [research draft on Frankl’s conjecture](conjectures/frankl-union-closed/README.md) proposes a lower bound of **40.423273%** ($11233338447/27789284894$) toward the conjectured 50%, improving on Oli’s earlier 40.421914% draft (`1b3a30a`). The exact rational certificate and all 46.8 million upstream template pairs have been replayed, and pure-kernel Lean 4.36.0 checks six supporting lemmas. External review of the full argument is pending.

**How many outputs must be lost when four senders use the same table?** If four inputs produce one output, they create six unordered pairs of colliding inputs but cost only three distinct outputs. Many collisions can concentrate on a few outputs.

The [shared-square manuscript](conjectures/shared-square-loss-bound/README.md) proposes an additional loss of at least $c q^{5/2}$ beyond the elementary bound for every shared table on a sufficiently large alphabet of size $q$, for a fixed $c>0$. This term grows more slowly than $q^3$. For powers of two, the interval for the limit inferior of the optimal loss divided by $q^3$ remains $[2,3]$.

The paper proof has a [separate internal derivation](conjectures/shared-square-loss-bound/COORDINATOR-VERIFICATION.md). Lean verification and external review are pending.

## What the comparisons show

A proof can be useful even when reusing it gives no measured advantage. In the Latin-square comparison, all five arms solved all 16 masked cases in each of three blocks. The experiment found no advantage from theorem reuse on that workload. The archive also retains failed approaches and corrections, including the four-cycle that refuted the original universal claim about binary transport. [Matched comparison](studies/latin-witness-capacity/data/five-arm-summary.json) · [Binary transport correction](studies/binary-periodic-transport/ERRATUM.md)

## More open questions

- [Somewhere-dense point-picking](conjectures/somewhere-dense-point-picking/README.md) has a Lean replay. Publication and priority review remain open.
- [Cubic constraint composition](conjectures/cubic-relative-distance/README.md) has a weight-32 witness. The weight-30 cases remain open.

## Reproduce or cite a result

Follow the reproduction instructions in the study. The [citation guide](CITING.md) links each reviewed result to its specification and a [BibTeX entry](results.bib) pinned to a specific commit. The [citation file](CITATION.cff) identifies the latest tagged release. Counterexamples, reproduction reports, and pointers to prior work are welcome. [Publication rules](formal/CONTRIBUTING.md) · [Issue tracker](https://github.com/skishore23/Oli-Research/issues)
