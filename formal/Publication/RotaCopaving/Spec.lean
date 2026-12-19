import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace RotaCopaving

/-- A matroid `M` is paving if every circuit of `M` has cardinality at least `M.eRank`. -/
def IsPaving {α : Type*} (M : Matroid α) : Prop :=
  ∀ C, M.IsCircuit C → M.eRank ≤ C.encard

/-- A matroid `M` is co-paving if its dual matroid `M✶` is paving. -/
def IsCopaving {α : Type*} (M : Matroid α) : Prop :=
  IsPaving M✶

/-- Rota's Basis Conjecture for finite co-paving matroids with pairwise disjoint bases:
given any finite co-paving matroid `M` of rank `n` and `n` pairwise disjoint bases
`B 0, ..., B (n - 1)` of `M`, their elements can be arranged into an `n × n` array `A`
whose `i`-th row is a bijection `Fin n → B i` and whose every column is a basis of `M`. -/
def statement : Prop :=
  ∀ (α : Type) (n : ℕ) (M : Matroid α) [M.Finite],
    IsCopaving M →
    M.eRank = (n : ℕ∞) →
    ∀ B : Fin n → Set α,
      (∀ i, M.IsBase (B i)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      ∃ A : Fin n → Fin n → α,
        (∀ i, Function.Injective (A i) ∧ Set.range (A i) = B i) ∧
        (∀ j, M.IsBase (Set.range (fun i => A i j)))

end RotaCopaving
