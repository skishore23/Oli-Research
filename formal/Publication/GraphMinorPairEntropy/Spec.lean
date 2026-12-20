import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

namespace GraphMinorPairEntropy

open scoped BigOperators

/-- `H` is a graph minor of `G` if there exist pairwise disjoint, nonempty vertex subsets
`B w` (branch sets) such that any two vertices within each `B w` are joined by a walk of `G`
staying inside `B w`, and every edge `H.Adj w₁ w₂` is witnessed by an edge of `G` between
`B w₁` and `B w₂`. -/
def HasMinor {n k : Nat} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ w, (B w).Nonempty) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
    (∀ w, ∀ u ∈ B w, ∀ v ∈ B w, ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ B w) ∧
    (∀ w₁ w₂, H.Adj w₁ w₂ → ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v)

/-- The complete graph `K₅` on five vertices (10 edges). -/
def K5Graph : SimpleGraph (Fin 5) := ⊤

/-- Adjacency relation of the 5-wheel `W₅` on `Fin 6`: apex `0` adjacent to `1, 2, 3, 4, 5`,
and 5-cycle `1 - 2 - 3 - 4 - 5 - 1` (10 edges). -/
def W5Adj (i j : Fin 6) : Prop :=
  (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) ∨
  (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
  (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
  (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
  (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
  (i.val = 5 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 5)

/-- The 5-wheel `W₅` on six vertices (10 edges). -/
def W5Graph : SimpleGraph (Fin 6) where
  Adj := W5Adj
  symm := ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [W5Adj] at h ⊢⟩
  loopless := ⟨fun i h => by
    fin_cases i <;> simp [W5Adj] at h⟩

/-- Adjacency relation of `Prism⁺` on `Fin 6`: triangles `{0, 1, 2}` and `{3, 4, 5}`,
matching `{0-3, 1-4, 2-5}`, and one square-face diagonal `0-4` (10 edges). -/
def PrismPlusAdj (i j : Fin 6) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
  (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
  (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
  (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
  (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
  (i.val = 3 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 3) ∨
  (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) ∨
  (i.val = 1 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 1) ∨
  (i.val = 2 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 2) ∨
  (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)

/-- The triangular prism plus one face diagonal (`Prism⁺`) on six vertices (10 edges). -/
def PrismPlusGraph : SimpleGraph (Fin 6) where
  Adj := PrismPlusAdj
  symm := ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [PrismPlusAdj] at h ⊢⟩
  loopless := ⟨fun i h => by
    fin_cases i <;> simp [PrismPlusAdj] at h⟩

/-- A subset `S` of vertices is observed by `G` if it is a singleton or an edge of `G`. -/
def Observed {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∃ v, S = {v}) ∨ (∃ u v, G.Adj u v ∧ S = {u, v})

/-- A full polymatroid (Shannon-type set function) on `Fin n`: normalized at `∅`, monotone,
and submodular. -/
def IsPolymatroid {n : Nat} (h : Finset (Fin n) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ S T : Finset (Fin n), S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T)

/-- A real vector `f` on `Finset (Fin n)` lies in the pairwise Shannon projection `P(G)` if it
agrees on all observed singletons and edges with some full polymatroid on `Fin n`. -/
def InPairPolymatroid {n : Nat} (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ h : Finset (Fin n) → ℝ, IsPolymatroid h ∧ ∀ S : Finset (Fin n), Observed G S → h S = f S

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

/-- A vector `f` lies in the pairwise entropy closure `E(G)` if for every `ε > 0` there is a
finite joint probability distribution whose Shannon entropies (in bits) lie within `ε` of `f`
on every singleton and every edge of `G`. -/
def InPairEntropyClosure {n : Nat} (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧
      ∀ S : Finset (Fin n), Observed G S → |subsetEntropy p X S - f S| < ε

/-- Complete excluded-minor classification of pairwise-entropy scenarios (Fritz–Chaves §8,
Question 3, closure formulation) for all finite simple graphs: for every finite simple graph
`G`, the singleton-and-edge projection of the full Shannon polymatroid cone equals the closure
of finite-distribution pairwise entropies if and only if `G` contains none of `K₅`, `W₅`, or
`Prism⁺` as a graph minor. -/
def statement : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)),
    ((∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) ↔
      (¬ HasMinor G K5Graph ∧ ¬ HasMinor G W5Graph ∧ ¬ HasMinor G PrismPlusGraph))

end GraphMinorPairEntropy
