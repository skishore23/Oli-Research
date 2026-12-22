# Complete excluded-minor classification of Shannon-tight marginal scenarios for all finite simplicial complexes

Consider five observers arranged as a 4-wheel $W_4$: a central apex $0$ connected to all four vertices of a 4-cycle $1\text{-}2\text{-}3\text{-}4\text{-}1$ (8 edges total). If the observers report only their individual entropies and the eight adjacent pairwise entropies, then $W_4$ avoids all three graph-minor obstructions $\{K_5, W_5, \mathrm{Prism}^+\}$ of Claim #16 ($W_4$ has a 3-vertex cover $\{0, 1, 3\}$), so every rational Shannon polymatroid on those five variables is matched arbitrarily closely on all observed singletons and edges by finite joint probability distributions. Now upgrade **one** of the four rim triangles — say $\{0, 1, 2\}$ — from three separate pairwise reports to a single joint 3-party measurement, yielding the 2-dimensional marginal scenario $W_4^+$ (facets $\{0,1,2\}, \{0,3\}, \{0,4\}, \{2,3\}, \{3,4\}, \{4,1\}$). Suddenly Shannon-type inequalities are no longer sufficient. Take the standard four-variable Zhang–Yeung/Vámos polymatroid on $\{A, B, C, D\}$ (value $2$ on singletons, $4$ on $\{A, B\}$ and all subsets of size $\ge 3$, and $3$ on the other five pairs) and assign $0 \mapsto C$, $1 \mapsto A$, $2 \mapsto D$, $3 \mapsto (B, D)$, and $4 \mapsto B$. For any finite joint probability distribution on $(X_0, \dots, X_4)$, combining the Zhang–Yeung inequality on $(X_1, X_4, X_0, X_2)$ with just three elementary Shannon steps — submodularity on $(\{2,3\}, \{3,4\})$, submodularity on $(\{2,3,4\}, \{0,2,4\})$, and monotonicity $H(0,3) \le H(0,2,3,4)$ — eliminates the unobserved pair $\{2,4\}$ and triple $\{0,2,4\}$ to yield an inequality `w4PlusFunc H ≥ 0` in the observed coordinates of $W_4^+$ alone, whereas the pullback polymatroid evaluates to `w4PlusFunc f = -1 < 0`. Similarly, on four variables $\{0, 1, 2, 3\}$, observing both triangles $\{0, 2, 3\}$ and $\{1, 2, 3\}$ together with the remaining pair $\{0, 1\}$ — the scenario $\mathcal{Z}_4$ — exposes all 11 coordinates of the Zhang–Yeung inequality directly, giving `z4Func f = -1 < 0` on the same four-variable polymatroid even though its 1-skeleton is just $K_4$.

For every $n \in \mathbb{N}$ and every finite downward-closed marginal scenario (abstract simplicial complex) $M \subseteq 2^{\mathrm{Fin}\,n}$ of **arbitrary dimension**, write $P(M)$ for the projection to $M$ of all full Shannon polymatroids on $2^{\mathrm{Fin}\,n}$ ($h(\varnothing) = 0$, monotone, submodular), and write $E(M)$ for the Euclidean closure of the joint Shannon entropies (in bits) on $M$ of all finite joint probability distributions indexed by $\mathrm{Fin}\,n$. A scenario $N$ on $\mathrm{Fin}\,k$ is a **simplicial minor** of $M$ (`HasSimplicialMinor M N`) if there are pairwise disjoint, nonempty vertex subsets (branch sets) $B_0, \dots, B_{k-1} \subseteq \mathrm{Fin}\,n$, each internally walk-connected in the 1-skeleton of $M$, such that every face $F \in N$ is witnessed by picking one vertex $g(w) \in B_w$ for each $w \in F$ with $g(F) \in M$ (the closure under vertex deletion, face deletion, and 1-skeleton edge contraction). The pure-kernel Lean 4.36.0 theorem below classifies **all** finite marginal scenarios of arbitrary dimension:

$$E(M) = P(M) \iff M \text{ avoids all five simplicial minors } K_5,\; W_5,\; \mathrm{Prism}^+,\; W_4^+,\; \text{and } \mathcal{Z}_4,$$

where:
1. $K_5$ (`K5Scenario`, 5 vertices, 10 edges, no filled triangles) is the complete 1-dimensional graph on 5 vertices;
2. $W_5$ (`W5Scenario`, 6 vertices, 10 edges, no filled triangles) is the 5-wheel with apex $0$ over 5-cycle $1\text{-}2\text{-}3\text{-}4\text{-}5\text{-}1$;
3. $\mathrm{Prism}^+$ (`PrismPlusScenario`, 6 vertices, 10 edges, no filled triangles) is the triangular prism with one square-face diagonal $0\text{-}4$;
4. $W_4^+$ (`W4PlusScenario`, 5 vertices, 8 edges, 1 filled triangle $\{0, 1, 2\}$) is the 4-wheel with one filled rim triangle;
5. $\mathcal{Z}_4$ (`Z4Scenario`, 4 vertices, 6 edges, 2 filled triangles $\{0, 2, 3\}, \{1, 2, 3\}$) is the exact Zhang–Yeung support complex.

Notice a structural consequence of the proof: **no** Shannon-tight marginal scenario can contain a 4-vertex face (any 4-face immediately yields $\mathcal{Z}_4$ as a subcomplex), every 3-connected 1-skeleton atom of a Shannon-tight scenario in the 2-separator decomposition with virtual edges is either a bare triangular prism with no filled triangles or a book whose only possible filled triangle is the spine triangle $\{v_0, v_1, v_2\}$ (on a 4-vertex $K_4$ atom, at most one filled triangle, taken as the spine), and every rational Shannon polymatroid on any $\{K_5, W_5, \mathrm{Prism}^+, W_4^+, \mathcal{Z}_4\}$-minor-free scenario is realized exactly (after integer scaling) on all observed singletons, edges, and filled triangles by binary linear subspaces over $\mathbb{F}_2$.

## Context, prior art, and attribution

This theorem answers, in the closure formulation stated here, the **unrestricted arbitrary-dimension** marginal-scenario classification question of [Fritz and Chaves (arXiv:1112.4788, §8, Question 3)](https://arxiv.org/pdf/1112.4788#page=23) (*IEEE Trans. Inform. Theory* 59(2), 2013), with $P(M)$ defined as the projection of full Shannon polymatroids on $2^{\mathrm{Fin}\,n}$. It strictly generalizes both Oli's chordal pairwise classification ([Claim #14](../chordal-pair-entropy/README.md)) and Oli's general-graph pairwise excluded-minor classification ([Claim #16](../graph-minor-pair-entropy/README.md)) from 1-dimensional graphs to arbitrary-dimension simplicial complexes, adding precisely two 2-dimensional obstructions ($W_4^+$ and $\mathcal{Z}_4$, the latter already identified as non-tight in Fritz and Chaves eq. (30)–(31) and Corollary 7.2) to the three 1-dimensional graph minors $\{K_5, W_5, \mathrm{Prism}^+\}$. Minimality (no one of the five is a simplicial minor of another, so every proper minor of each is Shannon-tight) follows from the theorem by a short vertex/face count and is not itself part of the Lean statement.

The proof builds upon and extends the following mathematical ingredients, all machine-checked in pure-kernel Lean 4.36.0:

- **Non-Shannon information inequalities:** Zhang and Yeung (1998), in the Copy Lemma formulation of Dougherty, Freiling, and Zeger (`arXiv:1104.3602`, Theorem 1), reused via Claim #14's [`EntropyCore.lean`](../../formal/Publication/ChordalPairEntropy/EntropyCore.lean) to prove the $W_4^+$ and $\mathcal{Z}_4$ obstructions, alongside Claim #16's separations for $K_5$, $W_5$, and $\mathrm{Prism}^+$ and a general-dimension minor-closedness proof (`scenarioEntropyEq_of_hasSimplicialMinor`) using an explicit $\delta = \varepsilon / (2kn + 2)$ walk-Lipschitz budget across connected branch sets.
- **3-connected excluded-minor graph structure and Prism realization:** Reuses Claim #16's `GraphMinorPairEntropy.threeConn_structure` (proved from scratch via Thomassen's 1980 contractible-edge theorem; the same 3-connected structure also follows from Ding and Liu, *Excluding a small minor*, Theorem 3.6, after excluding $K_5$ and $W_5$) and `GraphMinorPairEntropy.realize_prism` (certified via the Fukuda–Prodon 1996 double-description checker in `PrismDD.lean` and `PrismConeCert.lean`). Here we prove that filling either triangle of `PrismGraph` and contracting a rung produces $W_4^+$, forcing every prism atom to have no filled triangles.
- **Spine-triangle binary book realization and simplicial 2-separator gluing:** Extends Claim #14's 23-block $\mathbb{F}_2^2$ book realization (`ChordalPairEntropy.OnePageCone`) with exact triple-span matching (`dim_tri`) on the spine triangle $\{v_0, v_1, v_2\}$ (where $\dim(L_0 \sqcup L_1 \sqcup L_2) = N \cdot h(\{v_0, v_1, v_2\})$ holds identically in the same canonical book space) and proves that in any 3-connected $W_4^+$-minor-free 3-vertex-cover atom on $n \ge 5$ vertices, no page triangle can be filled (while on $n = 4$, avoiding $\mathcal{Z}_4$ leaves at most one filled triangle). Pushout gluing along clique separators of size $\le 2$ (`realize_simplicial_glue_le2`) preserves every filled triangle automatically since injective maps preserve triple spans and no 3-clique can cross a separator, and contracting an opposite component onto one endpoint of a 2-separator inserts a virtual edge while preserving every filled triangle as a simplicial minor (`hasSimplicialMinor_add_virtual_edge`).
- **Contemporaneous related work on Markov random fields:** Independently and contemporaneously, Haopeng Ke and Qi Chen, *"Shannon-Tightness of Markov Random Fields"* ([`arXiv:2612.28073`](https://arxiv.org/abs/2612.28073), December 17, 2026), study a distinct Shannon-tightness question with related polymatroid and graph-minor techniques: they characterize when the **global Markov face** $F_G$ (imposing the conditional independence equalities of a graph $G$) contains only almost-entropic polymatroids, proving an exclusion of $K_4 - e$ as a generalized minor (with vertex elimination). By contrast, our theorem characterizes the **unconstrained marginal projection** $E(M) = P(M)$ onto arbitrary downward-closed observation scenarios $M$ (with no conditional independence constraints), yielding the five simplicial minors $\{K_5, W_5, \mathrm{Prism}^+, W_4^+, \mathcal{Z}_4\}$.

Internal statement-first and post-build checks were automated AI audits (recorded in [`formal/reviews/simplicial-marginal-entropy.json`](../../formal/reviews/simplicial-marginal-entropy.json)). External human specialist peer review and exhaustive archival priority verification remain open; corrections, simplifications, or references to closely related prior proofs are welcome.

## Proof structure

The pure-kernel Lean 4.36.0 proof is organized into four modular files under [`formal/Publication/SimplicialMarginalEntropy/`](../../formal/Publication/SimplicialMarginalEntropy/):

1. **Standalone specification ([`Spec.lean`](../../formal/Publication/SimplicialMarginalEntropy/Spec.lean)):** Defines `IsMarginalScenario`, `oneSkeleton`, `HasSimplicialMinor`, `downwardClosure`, the five minimal forbidden minors (`K5Scenario`, `W5Scenario`, `PrismPlusScenario`, `W4PlusScenario`, `Z4Scenario`), `IsPolymatroid`, `InScenarioPolymatroid`, `IsProbDist`, `subsetEntropy`, `InScenarioEntropyClosure`, and `SimplicialMarginalEntropy.statement` with zero proof dependencies.
2. **General-dimension minor-closedness and the five obstructions ([`ForbiddenMinors.lean`](../../formal/Publication/SimplicialMarginalEntropy/ForbiddenMinors.lean)):** Proves `scenarioEntropyClosure_sub_scenarioPolymatroid` via Tychonoff compactness (taking `B = ∑ v, (|f {v}| + 1)` with `{v} ∈ M` or zero padding on unobserved vertices), proves `scenarioEntropyEq_of_hasSimplicialMinor` for arbitrary-size faces `F ∈ N` via `abs_sub_image_union_le` and a walk-Lipschitz bound with `δ = ε / (2kn + 2)`, bridges `K5Scenario`, `W5Scenario`, and `PrismPlusScenario` from Claim #16, and proves `not_scenarioEntropyEq_Z4` and `not_scenarioEntropyEq_W4Plus` directly from Zhang–Yeung + `core4Poly`.
3. **Simplicial binary realization and entropy closure ([`SimplicialRealization.lean`](../../formal/Publication/SimplicialMarginalEntropy/SimplicialRealization.lean)):** Defines `SimplicialBinRealization` (tracking `dim_single`, `dim_edge`, and `dim_tri`), proves `ofBinRealization_no_tri`, `realize_simplicial_card_le2`, `realize_simplicial_glue_le2`, `realize_simplicial_book_spine` (matching the spine triple entropy `N * h {v0, v1, v2}` verbatim in the 23-block $\mathbb{F}_2^2$ book space), and `simplicial_realization_to_entropy_closure` (via `ChordalPairEntropy.uniform_functional_entropy` and `dilution_entropy` for all face sizes `0, 1, 2, 3`).
4. **Simplicial structure reduction and final assembly ([`Proof.lean`](../../formal/Publication/SimplicialMarginalEntropy/Proof.lean)):** Proves `HasSimplicialMinor.trans`, bridges 1-skeleton minors to simplicial minors, proves `card_le_three_of_no_Z4` (all faces have size $\le 3$), `no_tri_of_isPrism` (prism atoms have no triangles), `only_spine_tri_of_3vc_ge5` (3-vertex-cover atoms on $n \ge 5$ fill at most the spine triangle), `at_most_one_tri_of_n4` ($K_4$ atoms fill at most one triangle), `hasSimplicialMinor_add_virtual_edge`, recursive realization `realize_simplicial_minor_free`, and `SimplicialMarginalEntropy.result : SimplicialMarginalEntropy.statement`.

## Consequence for complete classical Bell observation scenarios (prose corollary)

As a direct prose corollary of the classification (not separately formalized as a standalone Lean theorem), consider a complete $k$-party classical Bell observation scenario in which each party $i \in \{1, \dots, k\}$ has $m_i \ge 1$ measurement settings and every subset containing at most one setting per party is jointly observed (no fixed outcome-size bounds or nonsignalling/quantum constraints):

- **$k = 1$:** always Shannon-tight (singletons only).
- **$k = 2$:** Shannon-tight iff $\min(m_1, m_2) \le 3$ (the bipartite graph $K_{m_1, m_2}$ has a 3-vertex cover when $\min(m_1, m_2) \le 3$, whereas $K_{4,4}$ contracts three matching edges to $K_5$).
- **$k = 3$:** Shannon-tight iff at most one party has $m_i > 1$ (positive cases glue filled triangles along a shared pair; $(2, 2, 1)$ contains $W_4^+$ as a subcomplex after forgetting three triangles).
- **$k \ge 4$:** never Shannon-tight (a 4-party joint measurement already contains $\mathcal{Z}_4$).

This corollary compares projected classical entropy cones only; a separating polymatroid need not arise from any nonsignalling or quantum distribution.

## Scope and limitations

- The theorem quantifies over **all** `n : Nat` and **all** finite downward-closed marginal scenarios `M : Finset (Finset (Fin n))` of arbitrary dimension, with no chordality, connectivity, dimension, or vertex-count restrictions.
- Both $P(M)$ and $E(M)$ are formulated on all observed subsets $S \in M$, with Shannon entropy measured in base-2 bits (`log / log 2`) and $P(M)$ defined as the projection of full Shannon polymatroids on $2^{\mathrm{Fin}\,n}$. Exact single-distribution realizability without Euclidean closure (`E_exact(M)`), an explicit facet description of $P(M)$, and non-downward-closed observation families are outside the scope of this theorem.
- `SimplicialMarginalEntropy.result` depends strictly on `[propext, Classical.choice, Quot.sound]`, contains zero `sorry`, `admit`, `axiom`, or `native_decide`, compiles with `warningAsError = true`, and passes separate kernel replay via `leanchecker` on all four modules (`Spec`, `ForbiddenMinors`, `SimplicialRealization`, `Proof`, all exit `0`).

## Reproduction

```bash
cd formal
lake build Publication.SimplicialMarginalEntropy.Proof
for m in Spec ForbiddenMinors SimplicialRealization Proof; do
  lake env leanchecker -v "Publication.SimplicialMarginalEntropy.$m"
done
```

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Image

namespace SimplicialMarginalEntropy

open scoped BigOperators

/-- A finite marginal scenario (abstract simplicial complex) on `Fin n` is a downward-closed
family of observed variable subsets `M : Finset (Finset (Fin n))`. -/
def IsMarginalScenario {n : Nat} (M : Finset (Finset (Fin n))) : Prop :=
  ∀ S T : Finset (Fin n), S ⊆ T → T ∈ M → S ∈ M

/-- The 1-skeleton simple graph of a marginal scenario `M`: distinct vertices `u ≠ v` are
adjacent iff `{u, v} ∈ M`. -/
def oneSkeleton {n : Nat} (M : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ M
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Branch-set simplicial minor relation: `N` on `Fin k` is a simplicial minor of `M` on `Fin n`
if there exist pairwise disjoint, nonempty vertex subsets `B w` (branch sets), each internally
walk-connected in `oneSkeleton M`, such that every face `F ∈ N` is witnessed by choosing one
vertex `g w ∈ B w` for each `w ∈ F` whose image `F.image g` belongs to `M`. -/
def HasSimplicialMinor {n k : Nat} (M : Finset (Finset (Fin n)))
    (N : Finset (Finset (Fin k))) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ w, (B w).Nonempty) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
    (∀ w, ∀ u ∈ B w, ∀ v ∈ B w,
      ∃ p : (oneSkeleton M).Walk u v, ∀ z ∈ p.support, z ∈ B w) ∧
    (∀ F ∈ N, ∃ g : Fin k → Fin n, (∀ w ∈ F, g w ∈ B w) ∧ F.image g ∈ M)

/-- Downward closure of a finite list of facets on `Fin k`. -/
def downwardClosure {k : Nat} (facets : List (Finset (Fin k))) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S => facets.any (fun F => decide (S ⊆ F)))

/-- Forbidden minor 1: the complete graph `K₅` on `Fin 5` (10 edges, 0 triangles). -/
def K5Scenario : Finset (Finset (Fin 5)) :=
  downwardClosure [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- Forbidden minor 2: the 5-wheel `W₅` on `Fin 6` (apex `0` over 5-cycle `1-2-3-4-5-1`;
10 edges, 0 triangles). -/
def W5Scenario : Finset (Finset (Fin 6)) :=
  downwardClosure [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 1}]

/-- Forbidden minor 3: `Prism⁺` on `Fin 6` (3-cycles `{0,1,2}` and `{3,4,5}`, rungs `0-3, 1-4, 2-5`,
and square-face diagonal `0-4`; 10 edges, 0 filled triangles). -/
def PrismPlusScenario : Finset (Finset (Fin 6)) :=
  downwardClosure [{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}, {0, 3}, {1, 4}, {2, 5}, {0, 4}]

/-- Forbidden minor 4: `W₄⁺` on `Fin 5` (4-wheel with apex `0` over 4-cycle `1-2-3-4-1`,
8 edges, plus 1 filled triangle `{0, 1, 2}`). -/
def W4PlusScenario : Finset (Finset (Fin 5)) :=
  downwardClosure [{0, 1, 2}, {0, 3}, {0, 4}, {2, 3}, {3, 4}, {4, 1}]

/-- Forbidden minor 5: `Z₄` on `Fin 4` (`K₄` with 6 edges plus 2 filled triangles `{0, 2, 3}`
and `{1, 2, 3}`, the exact support of the Zhang–Yeung inequality). -/
def Z4Scenario : Finset (Finset (Fin 4)) :=
  downwardClosure [{0, 2, 3}, {1, 2, 3}, {0, 1}]

/-- A full polymatroid (Shannon-type set function) on `Fin n`: normalized at `∅`, monotone,
and submodular. -/
def IsPolymatroid {n : Nat} (h : Finset (Fin n) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ S T : Finset (Fin n), S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T)

/-- A real vector `f` on `Finset (Fin n)` lies in the Shannon projection `P(M)` if it agrees on
every observed subset `S ∈ M` with some full polymatroid on `Fin n`. -/
def InScenarioPolymatroid {n : Nat} (M : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ h : Finset (Fin n) → ℝ, IsPolymatroid h ∧ ∀ S ∈ M, h S = f S

/-- Probability mass function on `Fin m`. -/
def IsProbDist {m : Nat} (p : Fin m → ℝ) : Prop :=
  (∀ ω : Fin m, 0 ≤ p ω) ∧ (∑ ω : Fin m, p ω) = 1

/-- Tuple of vertex values observed on subset `S` (zeroed outside `S`). -/
def restrictObs {n m : Nat} (X : Fin n → Fin m → Nat) (S : Finset (Fin n)) (ω : Fin m) :
    Fin n → Nat :=
  fun v => if v ∈ S then X v ω else 0

/-- Joint Shannon entropy (in bits) of the random variables `(X v)_{v ∈ S}` under finite
probability mass function `p` on `Fin m`. -/
noncomputable def subsetEntropy {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) : ℝ :=
  (∑ y ∈ Finset.univ.image (restrictObs X S),
    Real.negMulLog (∑ ω ∈ Finset.univ.filter (fun ω => restrictObs X S ω = y), p ω)) /
    Real.log 2

/-- A vector `f` lies in the entropy closure `E(M)` if for every `ε > 0` there is a finite joint
probability distribution whose Shannon entropies (in bits) lie within `ε` of `f` on every
observed subset `S ∈ M`. -/
def InScenarioEntropyClosure {n : Nat} (M : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℝ) :
    Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧
      ∀ S ∈ M, |subsetEntropy p X S - f S| < ε

/-- Complete excluded-minor classification of Shannon-tight marginal scenarios (Fritz–Chaves §8,
Question 3, closure formulation) for all finite simplicial complexes of arbitrary dimension: for
every `n : Nat` and every downward-closed marginal scenario `M` on `Fin n`, the projection `P(M)`
of full Shannon polymatroids equals the Euclidean closure `E(M)` of finite-distribution entropies
if and only if `M` avoids all five minimal forbidden simplicial minors `K₅`, `W₅`, `Prism⁺`,
`W₄⁺`, and `Z₄`. -/
def statement : Prop :=
  ∀ (n : Nat) (M : Finset (Finset (Fin n))),
    IsMarginalScenario M →
    ((∀ f : Finset (Fin n) → ℝ, InScenarioPolymatroid M f ↔ InScenarioEntropyClosure M f) ↔
      (¬ HasSimplicialMinor M K5Scenario ∧
       ¬ HasSimplicialMinor M W5Scenario ∧
       ¬ HasSimplicialMinor M PrismPlusScenario ∧
       ¬ HasSimplicialMinor M W4PlusScenario ∧
       ¬ HasSimplicialMinor M Z4Scenario))

end SimplicialMarginalEntropy
```

[Automated scope and significance audit](../../formal/reviews/simplicial-marginal-entropy.json)

<!-- END LEAN CLAIM -->
