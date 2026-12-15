import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace OddFoldedCubeUniform

/-- Normalized recoverable entropy on a finite neighborhood system:
empty set zero, unit singletons, monotonicity, submodularity, and exact local recovery. -/
def Valid {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V) (h : Finset V → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Finset V, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset V, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (N v)) = h (N v))

/-- Antipodal quotient of the `(2k + 1)`-cube represented by subsets of `Fin (2 * k)`.
Two vertices are adjacent iff they differ in one coordinate or are complements. -/
def foldedCubeNeighbors (k : Nat) (u : Finset (Fin (2 * k))) :
    Finset (Finset (Fin (2 * k))) :=
  Finset.univ.filter fun v =>
    (u \ v).card + (v \ u).card = 1 ∨ v = Finset.univ \ u

/-- Dimension-uniform upper bound on normalized recoverable entropy for every
antipodal folded odd cube of dimension `2k + 1` (`k ≥ 1`), with `s = k / 2`. -/
def statement : Prop :=
  ∀ (k : Nat), 1 ≤ k →
    ∀ (h : Finset (Finset (Fin (2 * k))) → ℝ),
      Valid (foldedCubeNeighbors k) h →
      2 * h Finset.univ ≤
        ((4 ^ k + Nat.choose (2 * (k / 2)) (k / 2) *
          Nat.choose (2 * k - 2 * (k / 2)) (k - (k / 2)) : Nat) : ℝ)

end OddFoldedCubeUniform
