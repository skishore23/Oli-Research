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
