import Scope
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Range

namespace FirstHit
open Finset
variable {α : Type} [DecidableEq α]

theorem size (A : Finset α) : (family A).card + 1 = 2 ^ A.card :=
  (card_erase_add_one (empty_mem_powerset A)).trans (card_powerset A)

theorem hits {A : Finset α} {l : List α} : covers A l ↔ A ⊆ l.toFinset := by
  constructor
  · intro h a ha
    obtain ⟨x, hx, hxa⟩ := h {a} (by simp [family, ha])
    obtain rfl := mem_singleton.mp hxa
    exact List.mem_toFinset.mpr hx
  · intro h s hs
    obtain ⟨hne, hsub⟩ := mem_erase.mp hs
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    exact ⟨x, List.mem_toFinset.mp (h (mem_powerset.mp hsub hx)), hx⟩

theorem step (A : Finset α) (x : α) (xs : List α) :
    total A (x :: xs) = (family A).card + total (A.erase x) xs := by
  have residual : family (A.erase x) = (family A).filter (fun s => x ∉ s) := by
    ext s
    simp only [family, mem_filter, mem_erase, mem_powerset, subset_erase, and_assoc]
  unfold total
  rw [residual, sum_filter, card_eq_sum_ones, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : x ∈ s <;> simp [queries, h]

theorem lower (A : Finset α) (l : List α) (h : covers A l) :
    2 * (family A).card ≤ total A l + A.card := by
  rw [hits] at h
  induction l generalizing A with
  | nil =>
    have he : A = ∅ := subset_empty.mp h
    simp [he, family]
  | cons x xs ih =>
    rw [step]
    have htail : A.erase x ⊆ xs.toFinset := by
      intro y hy
      have hm := h (mem_of_mem_erase hy)
      rw [List.toFinset_cons, mem_insert] at hm
      exact hm.resolve_left (ne_of_mem_erase hy)
    have bound := ih (A.erase x) htail
    by_cases hx : x ∈ A
    · have eq := size A
      rw [← card_erase_add_one hx, pow_succ] at eq
      have := size (A.erase x)
      have := card_erase_add_one hx
      omega
    · rw [erase_eq_of_notMem hx] at bound ⊢
      omega

theorem attained (l : List α) (h : l.Nodup) :
    total l.toFinset l + l.toFinset.card = 2 * (family l.toFinset).card := by
  induction l with
  | nil => simp [total, family]
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp h
    have ho : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons, step, erase_insert ho, card_insert_of_notMem ho]
    have eq := size (insert x xs.toFinset)
    rw [card_insert_of_notMem ho, pow_succ] at eq
    have := size xs.toFinset
    specialize ih hd
    omega

theorem optimum : exactCost := by
  intro β _ A
  refine ⟨size A, lower A, ?_, A.toList, hits.mpr (by simp), ?_⟩
  · rintro l hl rfl
    exact ⟨hits.mpr (by simp), attained l hl⟩
  · simpa using attained A.toList A.nodup_toList

theorem obstruction : sharp := by
  intro k _
  let A := range ((k + 2) + (k + 2))
  have gap : k * A.card < (family A).card := by
    have e := size A
    unfold A at *
    rw [card_range, pow_add, pow_succ, pow_succ] at e
    rw [card_range]
    have h := Nat.lt_two_pow_self (n := k)
    nlinarith
  refine ⟨A, card_pos.mp (by omega), notMem_erase _ _, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨hne, hsub⟩ := mem_erase.mp hs
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (union_subset (mem_powerset.mp hsub)
      (mem_powerset.mp (mem_erase.mp ht).2))⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    exact (show (s ∪ t).Nonempty from ⟨a, mem_union_left _ ha⟩).ne_empty
  · intro l hl
    nlinarith [Nat.mul_le_mul_left k (lower A l hl)]

theorem result : statement := ⟨optimum, obstruction⟩

end FirstHit
