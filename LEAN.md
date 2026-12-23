# Use a result in Lean 4

[Search the library](https://skishore23.github.io/Oli-Research/) · [Formal catalog](formal/README.md) · [External uses](REUSE.md) · [Cite a result](CITING.md)

## First example

For an abelian group table of order at least three, the maximum number of productive queries is seven. The final line below applies the forward case of the [Latin-square theorem](studies/latin-witness-capacity/README.md).

With [Elan](https://github.com/leanprover/elan) and Git installed, run this in a fresh directory. Lake uses the pinned Lean toolchain and mathlib revision. The first cache download can be large.

```sh
git clone https://github.com/skishore23/Oli-Research.git
cd Oli-Research/formal
lake exe cache get
lake build Publication.LatinProof
lake env lean --stdin <<'LEAN'
import Publication.LatinProof

example (n : Nat) (L : LatinSpec.Square n) (hn : 3 ≤ n)
    (h : LatinSpec.AbelianIsotope L) : LatinSpec.ExactCapacity L 7 :=
  (latinCapacity n L hn).1 h
LEAN
```

## Choose a proof

From `formal/`, build the module given below. Paste the Lean block into a fresh file in that directory and run `lake env lean Example.lean` with your filename. Each block checks the declaration against the named statement. Open the specification for its hypotheses. To reproduce the full publication checks, follow the [publication guide](formal/CONTRIBUTING.md).

- [One edge changes the answer](#graph-minor-pair-entropy) · Entropy
- [When does replay need a fourth state?](#chronological-replay-memory) · Memory
- [Seven productive queries or eight?](#latin-witness-capacity) · Combinatorics
- [When observers report larger groups](#simplicial-marginal-entropy) · Entropy
- [Two obstructions in chordal graphs](#chordal-pair-entropy) · Entropy
- [When can the iterated Čech test stop?](#cech-cohomology-stabilization) · Contextuality
- [Which graph scenarios are complete?](#cech-cohomology-descent) · Contextuality
- [Avoiding forbidden coordinates](#alon-jaeger-tarsi-uniform) · Combinatorics
- [Rearranging disjoint bases](#rota-copaving) · Combinatorics
- [An upper bound across odd dimensions](#odd-folded-cube-uniform) · Storage
- [Ten units on sixteen vertices](#folded-cube-storage) · Storage
- [Bounding storage with overlapping sets](#recovery-entropy-certificates) · Storage
- [Repairing two rings of stations](#two-assigned-ring-repair) · Optimization
- [Two readers sharing limited memory](#finite-shared-state-replay) · Memory
- [How many probes identify a resistance?](#passive-force-calibration) · Optimization
- [Merging phase states without creating paths](#phase-quotient-obstruction) · Optimization
- [Sharing a repair decision across pivots](#structural-rounding) · Optimization
- [Changing coordinates without changing rank](#symmetric-parity-fiber) · Combinatorics
- [A limit on circular encodings](#native-five-halves-obstruction) · Combinatorics

<a id="graph-minor-pair-entropy"></a>

### One edge changes the answer

For finite simple graphs, the projected Shannon constraints describe the closure of vertex and edge entropies exactly when there is no K₅, W₅ or Prism⁺ minor. Adding the diagonal 0–4 to the triangular prism exposes a violation of one unit.

[Study](studies/graph-minor-pair-entropy/README.md) · [Specification](formal/Publication/GraphMinorPairEntropy/Spec.lean) · [Proof](formal/Publication/GraphMinorPairEntropy/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/graph-minor-pair-entropy/#cite)

```sh
lake build Publication.GraphMinorPairEntropy.Proof
```

```lean
import Publication.GraphMinorPairEntropy.Proof

#check GraphMinorPairEntropy.result
example : GraphMinorPairEntropy.statement := GraphMinorPairEntropy.result

example (n : Nat) (G : SimpleGraph (Fin n)) :=
  GraphMinorPairEntropy.result n G
```

<a id="chronological-replay-memory"></a>

### When does replay need a fourth state?

At amplitude 2/7, two reflections followed by a half-turn need three states. Put the half-turn between them and matching the entire joint law requires four. The decision rule covers every finite schedule for amplitudes in (0, 1/2].

[Study](studies/chronological-replay-memory/README.md) · [Specification](formal/Publication/ChronologicalReplaySpec.lean) · [Proof](formal/Publication/ChronologicalReplayProof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/chronological-replay-memory/#cite)

```sh
lake build Publication.ChronologicalReplayProof
```

```lean
import Publication.ChronologicalReplayProof

#check ChronologicalReplay.Depth.result
example : ChronologicalReplay.Depth.statement := ChronologicalReplay.Depth.result

open ChronologicalReplay.Depth
#eval requiredWidth (.cons .H (.cons .H (.cons .A .nil)))
#eval requiredWidth (.cons .H (.cons .A (.cons .H .nil)))
```

<a id="latin-witness-capacity"></a>

### Seven productive queries or eight?

In a complete Latin square of order at least three, the maximum is seven if the square can be relabeled as an abelian group table and eight otherwise. Each cell goes to the first query that accepts it.

[Study](studies/latin-witness-capacity/README.md) · [Specification](formal/Publication/LatinSpec.lean) · [Proof](formal/Publication/LatinProof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/latin-witness-capacity/#cite)

```sh
lake build Publication.LatinProof
```

```lean
import Publication.LatinProof

#check latinCapacity
example : LatinSpec.statement := latinCapacity

example (n : Nat) (L : LatinSpec.Square n) (hn : 3 ≤ n)
    (h : LatinSpec.AbelianIsotope L) : LatinSpec.ExactCapacity L 7 :=
  (latinCapacity n L hn).1 h
```

<a id="simplicial-marginal-entropy"></a>

### When observers report larger groups

For finite downward-closed observation families, five forbidden simplicial minors characterize equality between projected Shannon polymatroids and the closure of achievable entropies. A filled triangle on a four-wheel can change the answer.

[Study](studies/simplicial-marginal-entropy/README.md) · [Specification](formal/Publication/SimplicialMarginalEntropy/Spec.lean) · [Proof](formal/Publication/SimplicialMarginalEntropy/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/simplicial-marginal-entropy/#cite)

```sh
lake build Publication.SimplicialMarginalEntropy.Proof
```

```lean
import Publication.SimplicialMarginalEntropy.Proof

#check SimplicialMarginalEntropy.result
example : SimplicialMarginalEntropy.statement := SimplicialMarginalEntropy.result
```

<a id="chordal-pair-entropy"></a>

### Two obstructions in chordal graphs

On finite chordal graphs, projected Shannon constraints describe the closure of pairwise and individual entropies exactly when neither K₅ nor H₆ occurs as an induced subgraph.

[Study](studies/chordal-pair-entropy/README.md) · [Specification](formal/Publication/ChordalPairEntropy/Spec.lean) · [Proof](formal/Publication/ChordalPairEntropy/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/chordal-pair-entropy/#cite)

```sh
lake build Publication.ChordalPairEntropy.Proof
```

```lean
import Publication.ChordalPairEntropy.Proof

#check ChordalPairEntropy.result
example : ChordalPairEntropy.statement := ChordalPairEntropy.result

#check ChordalPairEntropy.not_eq_of_hasInducedK5
```

<a id="cech-cohomology-stabilization"></a>

### When can the iterated Čech test stop?

With m contexts over a nontrivial commutative ring, the strong test and the local test under the IsLC hypothesis stabilize by depth m − 1. Cycles attain the bound for m ≥ 3.

[Study](studies/cech-cohomology-stabilization/README.md) · [Specification](formal/Publication/CechCohomologyStabilization/Spec.lean) · [Proof](formal/Publication/CechCohomologyStabilization/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/cech-cohomology-stabilization/#cite)

```sh
lake build Publication.CechCohomologyStabilization.Proof
```

```lean
import Publication.CechCohomologyStabilization.Proof

#check CechCohomologyStabilization.result
example : CechCohomologyStabilization.statement := CechCohomologyStabilization.result
```

<a id="cech-cohomology-descent"></a>

### Which graph scenarios are complete?

Among connected finite simple graphs, precisely trees and simple cycles are complete for the iterated Čech test in the study. A diamond example with three outcomes escapes detection at every depth.

[Study](studies/cech-cohomology-descent/README.md) · [Specification](formal/Publication/CechCohomologyDescent/Spec.lean) · [Proof](formal/Publication/CechCohomologyDescent/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/cech-cohomology-descent/#cite)

```sh
lake build Publication.CechCohomologyDescent.Proof
```

```lean
import Publication.CechCohomologyDescent.Proof

#check CechCohomologyDescent.result
example : CechCohomologyDescent.statement := CechCohomologyDescent.result
```

<a id="alon-jaeger-tarsi-uniform"></a>

### Avoiding forbidden coordinates

For primes p ≥ 5 and dimensions n ≤ 7 · 2^(p − 4) − 2, every invertible matrix over the prime field admits a vector avoiding prescribed coordinates both before and after multiplication. This covers dimension 54 over the field of seven elements.

[Study](studies/alon-jaeger-tarsi-uniform/README.md) · [Specification](formal/Publication/AlonJaegerTarsiUniform/Spec.lean) · [Proof](formal/Publication/AlonJaegerTarsiUniform/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/alon-jaeger-tarsi-uniform/#cite)

```sh
lake build Publication.AlonJaegerTarsiUniform.Proof
```

```lean
import Publication.AlonJaegerTarsiUniform.Proof

#check AlonJaegerTarsiUniform.result
example : AlonJaegerTarsiUniform.statement := AlonJaegerTarsiUniform.result
```

<a id="rota-copaving"></a>

### Rearranging disjoint bases

In a finite co-paving matroid of rank n, arrange n disjoint bases into rows so that every column is a basis. Yan-cheng Lin’s earlier theorem also permits overlapping bases. This is a counting proof of the disjoint case.

[Study](studies/rota-copaving/README.md) · [Specification](formal/Publication/RotaCopaving/Spec.lean) · [Proof](formal/Publication/RotaCopaving/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/rota-copaving/#cite)

```sh
lake build Publication.RotaCopaving.Proof
```

```lean
import Publication.RotaCopaving.Proof

#check RotaCopaving.result
example : RotaCopaving.statement := RotaCopaving.result
```

<a id="odd-folded-cube-uniform"></a>

### An upper bound across odd dimensions

The bound applies to odd folded cubes of dimension at least three. In dimension eleven it gives 572 units, compared with the 638-unit vertex-cover bound. See the subsequent resolution for later work.

[Study](studies/odd-folded-cube-uniform/README.md) · [Specification](formal/Publication/OddFoldedCubeUniform/Spec.lean) · [Proof](formal/Publication/OddFoldedCubeUniform/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/odd-folded-cube-uniform/#cite)

```sh
lake build Publication.OddFoldedCubeUniform.Proof
```

```lean
import Publication.OddFoldedCubeUniform.Proof

#check OddFoldedCubeUniform.result
example : OddFoldedCubeUniform.statement := OddFoldedCubeUniform.result
```

<a id="folded-cube-storage"></a>

### Ten units on sixteen vertices

On the folded 5-cube, every vertex can recover its symbol from five neighbors. The Shannon upper bound is ten when each vertex stores at most one unit. A known binary code attains it.

[Study](studies/folded-cube-storage/README.md) · [Specification](formal/Publication/FoldedCubeStorage/Spec.lean) · [Proof](formal/Publication/FoldedCubeStorage/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/folded-cube-storage/#cite)

```sh
lake build Publication.FoldedCubeStorage.Proof
```

```lean
import Publication.FoldedCubeStorage.Proof

#check FoldedCubeStorage.result
example : FoldedCubeStorage.statement := FoldedCubeStorage.result
```

<a id="recovery-entropy-certificates"></a>

### Bounding storage with overlapping sets

One submodular inequality combines overlapping recovery sets. On the folded 5-cube, a nine-unit set and one additional unit suffice to bound total entropy by ten.

[Study](studies/recovery-entropy-certificates/README.md) · [Specification](formal/Publication/RecoveryEntropy/Spec.lean) · [Proof](formal/Publication/RecoveryEntropy/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/recovery-entropy-certificates/#cite)

```sh
lake build Publication.RecoveryEntropy.Proof
```

```lean
import Publication.RecoveryEntropy.Proof

#check RecoveryEntropy.result
example : RecoveryEntropy.statement := RecoveryEntropy.result
```

<a id="two-assigned-ring-repair"></a>

### Repairing two rings of stations

Swapping successors turns one eight-station cycle into two assigned rings. Grouped labels AAAABBBB need one swap, while alternating labels ABABABAB need five. The theorem gives feasibility and joint optimality under protected slots.

[Study](studies/two-assigned-ring-repair/README.md) · [Specification](formal/Publication/RingSpec.lean) · [Proof](formal/Publication/RingProof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/two-assigned-ring-repair/#cite)

```sh
lake build Publication.RingProof
```

```lean
import Publication.RingProof

#check twoRingRepair
example : RingSpec.statement := twoRingRepair
```

<a id="finite-shared-state-replay"></a>

### Two readers sharing limited memory

Two readers share a finite state and use independent random tapes. The result gives the best total variation error for reproducing two identical copies of a uniform label under the stated state budget.

[Study](studies/finite-shared-state-replay/README.md) · [Specification](formal/Publication/ReplaySpec.lean) · [Proof](formal/Publication/ReplayProof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/finite-shared-state-replay/#cite)

```sh
lake build Publication.ReplayProof
```

```lean
import Publication.ReplayProof

#check ReplaySpec.result
example : ReplaySpec.statement := ReplaySpec.result
```

<a id="passive-force-calibration"></a>

### How many probes identify a resistance?

With the clamp readings in this model, n − 1 released force probes are necessary in the deterministic worst case and sufficient in dimension n ≥ 1. Two four-coordinate devices agree until the third probe.

[Study](studies/passive-force-calibration/README.md) · [Specification](formal/Publication/CalibrationSpec.lean) · [Proof](formal/Publication/CalibrationProof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/passive-force-calibration/#cite)

```sh
lake build Publication.CalibrationProof
```

```lean
import Publication.CalibrationProof

#check CalibrationSpec.result
example : CalibrationSpec.statement := CalibrationSpec.result
```

<a id="phase-quotient-obstruction"></a>

### Merging phase states without creating paths

Label the extra edges created by each identification. Reachability is preserved exactly when every obstruction contains a disabled label. The conclusion applies to the specified identification model.

[Study](studies/phase-quotient-obstruction/README.md) · [Specification](formal/Publication/PhaseQuotient/Spec.lean) · [Proof](formal/Publication/PhaseQuotient/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/phase-quotient-obstruction/#cite)

```sh
lake build Publication.PhaseQuotient.Proof
```

```lean
import Publication.PhaseQuotient.Proof

#check Emergent.RepresentationObstruction.result
example : Emergent.RepresentationObstruction.statement := Emergent.RepresentationObstruction.result
```

<a id="structural-rounding"></a>

### Sharing a repair decision across pivots

When two pivots share an owner, both use the same deletion decision. A common random threshold gives sharp 4/3 rounding for the rational relaxation in the study.

[Study](studies/structural-rounding/README.md) · [Specification](formal/Publication/StructuralRounding/Spec.lean) · [Proof](formal/Publication/StructuralRounding/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/structural-rounding/#cite)

```sh
lake build Publication.StructuralRounding.Proof
```

```lean
import Publication.StructuralRounding.Proof

#check StructuralRounding.result
example : StructuralRounding.statement := StructuralRounding.result
```

<a id="symmetric-parity-fiber"></a>

### Changing coordinates without changing rank

An invertible change of coordinates expresses the binary rank of the symmetric full-parity matrix as the rank of a diagonal-fiber matrix at every dimension.

[Study](studies/symmetric-parity-fiber/README.md) · [Specification](formal/Publication/SymmetricParityFiber/Spec.lean) · [Proof](formal/Publication/SymmetricParityFiber/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/symmetric-parity-fiber/#cite)

```sh
lake build Publication.SymmetricParityFiber.Proof
```

```lean
import Publication.SymmetricParityFiber.Proof

#check Emergent.SymmetricRank.nativeDiagonalFiberRankEquality_proved
example : Emergent.SymmetricRank.NativeDiagonalFiberRankEquality := Emergent.SymmetricRank.nativeDiagonalFiberRankEquality_proved
```

<a id="native-five-halves-obstruction"></a>

### A limit on circular encodings

For the sum-deletion graph in dimension n ≥ 2, n circular targets of ratio at most 5/2 cannot encode the allowed words with the required separation if one target has strictly smaller ratio.

[Study](studies/native-five-halves-obstruction/README.md) · [Specification](formal/Publication/NativeFiveHalves/Spec.lean) · [Proof](formal/Publication/NativeFiveHalves/Proof.lean) · [BibTeX](https://skishore23.github.io/Oli-Research/native-five-halves-obstruction/#cite)

```sh
lake build Publication.NativeFiveHalves.Proof
```

```lean
import Publication.NativeFiveHalves.Proof

#check Emergent.BoundedFanIn.FiveHalvesCertificate.sumDeletionFiveHalvesNoNOutputs_proved
example : Emergent.BoundedFanIn.SumDeletionFiveHalvesNoNOutputs := Emergent.BoundedFanIn.FiveHalvesCertificate.sumDeletionFiveHalvesNoNOutputs_proved
```
