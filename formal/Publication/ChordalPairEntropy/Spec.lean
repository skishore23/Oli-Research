import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Image

namespace ChordalPairEntropy

open scoped BigOperators

/-- A finite simple graph on `Fin n` is chordal if every simple cycle of length at least `4`
has a chord. -/
def IsChordal {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (L : Nat) (c : Fin L → Fin n) (hL : 4 ≤ L),
    Function.Injective c →
    (∀ i : Fin L, G.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
    ∃ i j : Fin L, i ≠ j ∧
      (i.val + 1) % L ≠ j.val ∧ (j.val + 1) % L ≠ i.val ∧
      G.Adj (c i) (c j)

/-- `G` contains an induced `K₅` (complete graph on five vertices). -/
def HasInducedK5 {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 5 → Fin n, Function.Injective f ∧ ∀ i j : Fin 5, i ≠ j → G.Adj (f i) (f j)

/-- Adjacency relation of the six-vertex graph `H₆`: a `K₄` on `{0, 1, 2, 3}` together with two
nonadjacent vertices `4` (adjacent exactly to `{0, 2, 3}`) and `5` (adjacent exactly to
`{1, 2, 3}`). -/
def H6Adj (i j : Fin 6) : Prop :=
  i ≠ j ∧
  ((i.val < 4 ∧ j.val < 4) ∨
   (i.val = 4 ∧ (j.val = 0 ∨ j.val = 2 ∨ j.val = 3)) ∨
   (j.val = 4 ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 3)) ∨
   (i.val = 5 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 3)) ∨
   (j.val = 5 ∧ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3)))

/-- `G` contains an induced copy of `H₆`. -/
def HasInducedH6 {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 6 → Fin n, Function.Injective f ∧ ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ H6Adj i j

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

/-- Classification of chordal pairwise-entropy scenarios (Fritz–Chaves §8, Question 3):
for every finite simple chordal graph `G`, the singleton-and-edge projection of the full
Shannon polymatroid cone equals the closure of finite-distribution pairwise entropies if and
only if `G` contains neither `K₅` nor `H₆` as an induced subgraph. -/
def statement : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), IsChordal G →
    ((∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) ↔
      (¬ HasInducedK5 G ∧ ¬ HasInducedH6 G))

end ChordalPairEntropy
