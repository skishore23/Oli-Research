import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FirstHit

variable {α : Type} [DecidableEq α]

/-- Count through the first yes, or charge the entire list if every answer is no. -/
def queries : List α → Finset α → ℕ
  | [], _ => 0
  | x :: xs, s => if x ∈ s then 1 else 1 + queries xs s

def family (A : Finset α) := A.powerset.erase ∅

def covers (A : Finset α) (l : List α) : Prop :=
  ∀ s ∈ family A, ∃ a ∈ l, a ∈ s

def total (A : Finset α) (l : List α) := ∑ s ∈ family A, queries l s

def exactCost : Prop :=
  ∀ (β : Type) [DecidableEq β] (A : Finset β),
    (family A).card + 1 = 2 ^ A.card ∧
    (∀ l : List β, covers A l → 2 * (family A).card ≤ total A l + A.card) ∧
    (∀ l : List β, l.Nodup → l.toFinset = A →
      covers A l ∧ total A l + A.card = 2 * (family A).card) ∧
    (∃ l : List β, covers A l ∧ total A l + A.card = 2 * (family A).card)

/-- For every positive k some admissible family forces mean cost above 2 - 1/k. -/
def sharp : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A : Finset ℕ,
    (family A).Nonempty ∧ ∅ ∉ family A ∧
    (∀ s ∈ family A, ∀ t ∈ family A, s ∪ t ∈ family A) ∧
    ∀ l : List ℕ, covers A l →
      2 * k * (family A).card < k * total A l + (family A).card

def statement : Prop := exactCost ∧ sharp

end FirstHit
