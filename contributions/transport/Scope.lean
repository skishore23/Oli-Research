import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Equal-weight empirical transport on the line. Indices label particles,
so repeated positions retain all their mass. -/
namespace CloudTransport

variable {n : ℕ}

/-- The two clouds have the same positive size by construction. -/
def distance (x y : Fin (n+1) → ℚ) : ℚ :=
  (∑ i, |x (Tuple.sort x i) - y (Tuple.sort y i)|) / (n+1 : ℚ)

/-- Plans use original particle indices. Splitting mass is allowed. -/
def coupling (p : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧
  (∀ i, ∑ j, p i j = 1 / (n+1 : ℝ)) ∧
  (∀ j, ∑ i, p i j = 1 / (n+1 : ℝ))

noncomputable def cost (x y : Fin (n+1) → ℚ) (p : Fin (n+1) → Fin (n+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j * |(x i : ℝ) - (y j : ℝ)|

def statement : Prop :=
  ∀ (m : ℕ) (x y : Fin (m+1) → ℚ),
    IsLeast {c : ℝ | ∃ p, coupling p ∧ cost x y p = c} (distance x y : ℝ) ∧
    ∀ σ τ : Equiv.Perm (Fin (m+1)), distance (x ∘ σ) (y ∘ τ) = distance x y

end CloudTransport
