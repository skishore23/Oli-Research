import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Publication.RotaCopaving.Spec

namespace RotaCopaving

open scoped BigOperators
open Set

section MatroidStructure

variable {α : Type*} {M : Matroid α}

/-- Any element of a circuit lies in the closure of the remaining elements. -/
private lemma isCircuit_mem_closure_sdiff {C : Set α} {e : α}
    (hC : M.IsCircuit C) (he : e ∈ C) :
    e ∈ M.closure (C \ {e}) := by
  have hI : M.Indep (C \ {e}) := hC.sdiff_singleton_indep he
  have heE : e ∈ M.E := hC.subset_ground he
  by_contra hnot
  have hIns : M.Indep (insert e (C \ {e})) :=
    (hI.notMem_closure_iff_of_notMem (by simp) heE).1 hnot
  rw [insert_sdiff_singleton, insert_eq_of_mem he] at hIns
  exact hC.not_indep hIns

/-- The fundamental cocircuit of `e ∈ B` is disjoint from `M.closure (B \ {e})`. -/
private lemma disjoint_fundCocircuit_closure_sdiff {B : Set α} {e : α}
    (hB : M.IsBase B) (he : e ∈ B) :
    Disjoint (M.fundCocircuit e B) (M.closure (B \ {e})) := by
  rw [Set.disjoint_left]
  intro x hxK hxcl
  have heF : e ∈ M.fundCircuit x B := (hB.mem_fundCocircuit_iff_mem_fundCircuit).1 hxK
  by_cases hxe : x = e
  · subst hxe
    exact hB.indep.notMem_closure_sdiff_of_mem he hxcl
  · by_cases hxB : x ∈ B
    · rw [M.fundCircuit_eq_of_mem hxB] at heF
      exact hxe (Set.mem_singleton_iff.1 heF).symm
    · have hI : M.Indep (B \ {e}) := hB.indep.subset sdiff_subset
      have hxI : x ∉ B \ {e} := fun h => hxB h.1
      have hC : M.IsCircuit (M.fundCircuit x (B \ {e})) :=
        hI.fundCircuit_isCircuit hxcl hxI
      have hCsub : M.fundCircuit x (B \ {e}) ⊆ insert x B :=
        (M.fundCircuit_subset_insert x (B \ {e})).trans (insert_subset_insert sdiff_subset)
      have hEq : M.fundCircuit x (B \ {e}) = M.fundCircuit x B :=
        hC.eq_fundCircuit_of_subset hB.indep hCsub
      have heSub : e ∈ insert x (B \ {e}) :=
        M.fundCircuit_subset_insert x (B \ {e}) (hEq.symm ▸ heF)
      rcases mem_insert_iff.1 heSub with rfl | hmem
      · exact hxe rfl
      · exact hmem.2 rfl

/-- In a finite co-paving matroid, every non-spanning subset has nullity at most `1`. -/
private lemma copaving_nonspanning_nullity [M.Finite] {n : ℕ}
    (hcop : IsCopaving M) (hrank : M.eRank = (n : ℕ∞))
    {X : Set α} (hXE : X ⊆ M.E) (hXrk : M.eRk X < (n : ℕ∞)) :
    X.encard ≤ M.eRk X + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X hXE
  obtain ⟨B₀, hB₀, hIB₀⟩ := hI.indep.exists_isBase_superset
  have hIfin : I.Finite := M.ground_finite.subset (hI.subset.trans hXE)
  have hB₀fin : B₀.Finite := M.ground_finite.subset hB₀.subset_ground
  have hIlt : I.encard < B₀.encard := by
    rw [hI.encard_eq_eRk, hB₀.encard_eq_eRank, hrank]
    exact hXrk
  have hne : (B₀ \ I).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have hEq : I = B₀ := subset_antisymm hIB₀ hempty
    rw [hEq] at hIlt
    exact lt_irrefl _ hIlt
  obtain ⟨e, heB₀, heI⟩ := hne
  set H := M.closure (B₀ \ {e})
  set K := M.fundCocircuit e B₀
  have hK : M✶.IsCircuit K := M.fundCocircuit_isCocircuit heB₀ hB₀
  have hKcard : M✶.eRank ≤ K.encard := hcop K hK
  have hdisjKH : Disjoint K H := disjoint_fundCocircuit_closure_sdiff hB₀ heB₀
  have hHsubE : H ⊆ M.E := M.closure_subset_ground _
  have hKsubE : K ⊆ M.E := hK.subset_ground
  have hBstar : M✶.IsBase (M.E \ B₀) := hB₀.compl_isBase_dual
  have hEcard : M.E.encard = M.eRank + M✶.eRank := by
    rw [← hB₀.encard_eq_eRank, ← hBstar.encard_eq_eRank,
      ← Set.encard_union_eq disjoint_sdiff_self_right,
      union_sdiff_cancel hB₀.subset_ground]
  have hHcard_le : H.encard ≤ (n : ℕ∞) := by
    have hKHle : H.encard + K.encard ≤ M.E.encard := by
      rw [← Set.encard_union_eq hdisjKH.symm]
      exact Set.encard_le_encard (union_subset hHsubE hKsubE)
    have h1 : H.encard + M✶.eRank ≤ (n : ℕ∞) + M✶.eRank := by
      calc H.encard + M✶.eRank
          ≤ H.encard + K.encard := add_le_add le_rfl hKcard
        _ ≤ M.E.encard := hKHle
        _ = M.eRank + M✶.eRank := hEcard
        _ = (n : ℕ∞) + M✶.eRank := by rw [hrank]
    have hfinDual : M✶.eRank ≠ ⊤ := by
      rw [← hBstar.encard_eq_eRank]
      exact (M.ground_finite.subset sdiff_subset).encard_lt_top.ne
    exact (ENat.add_le_add_iff_right hfinDual).1 h1
  have hIsubBe : I ⊆ B₀ \ {e} := subset_sdiff_singleton hIB₀ heI
  have hXsubH : X ⊆ H := hI.subset_closure.trans (M.closure_subset_closure hIsubBe)
  have hRemSubH : (B₀ \ {e}) \ I ⊆ H :=
    sdiff_subset.trans (M.subset_closure (B₀ \ {e}) (sdiff_subset.trans hB₀.subset_ground))
  have hdisjXRem : Disjoint X ((B₀ \ {e}) \ I) := by
    rw [Set.disjoint_left]
    intro y hyX hyRem
    have hyB₀ : y ∈ B₀ := hyRem.1.1
    have hyI : y ∉ I := hyRem.2
    have hind : M.Indep (insert y I) :=
      hB₀.indep.subset (insert_subset hyB₀ hIB₀)
    have hsubX : insert y I ⊆ X := insert_subset hyX hI.subset
    have hEq : I = insert y I := hI.eq_of_subset_indep hind (subset_insert y I) hsubX
    exact hyI (hEq ▸ mem_insert y I)
  have hsum : X.encard + ((B₀ \ {e}) \ I).encard ≤ (n : ℕ∞) := by
    calc X.encard + ((B₀ \ {e}) \ I).encard
        = (X ∪ ((B₀ \ {e}) \ I)).encard := (Set.encard_union_eq hdisjXRem).symm
      _ ≤ H.encard := Set.encard_le_encard (union_subset hXsubH hRemSubH)
      _ ≤ (n : ℕ∞) := hHcard_le
  have hBe_card : (B₀ \ {e}).encard + 1 = (n : ℕ∞) := by
    have h1 : (B₀ \ {e}).encard + 1 = B₀.encard := by
      rw [← Set.encard_singleton e, ← Set.encard_union_eq (disjoint_singleton_right.2 (by simp)),
        sdiff_union_of_subset (singleton_subset_iff.2 heB₀)]
    rw [h1, hB₀.encard_eq_eRank, hrank]
  have hRem_split : ((B₀ \ {e}) \ I).encard + I.encard = (B₀ \ {e}).encard := by
    rw [← Set.encard_union_eq disjoint_sdiff_self_left, sdiff_union_of_subset hIsubBe]
  have hXfin : X.encard ≠ ⊤ := (M.ground_finite.subset hXE).encard_lt_top.ne
  have hIfin' : I.encard ≠ ⊤ := hIfin.encard_lt_top.ne
  have hRemfin : ((B₀ \ {e}) \ I).encard ≠ ⊤ :=
    (hB₀fin.subset (sdiff_subset.trans sdiff_subset)).encard_lt_top.ne
  have hBefin : (B₀ \ {e}).encard ≠ ⊤ := (hB₀fin.subset sdiff_subset).encard_lt_top.ne
  rw [← hI.encard_eq_eRk]
  lift X.encard to ℕ using hXfin with a ha
  lift I.encard to ℕ using hIfin' with b hb
  lift ((B₀ \ {e}) \ I).encard to ℕ using hRemfin with c hc
  lift (B₀ \ {e}).encard to ℕ using hBefin with d hd
  norm_cast at hsum hBe_card hRem_split ⊢
  omega

/-- Any two distinct circuits in a finite co-paving matroid of rank `n` have union of
cardinality at least `n + 2`. -/
private lemma copaving_circuits_union_encard [M.Finite] {n : ℕ}
    (hcop : IsCopaving M) (hrank : M.eRank = (n : ℕ∞))
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (C₁ ∪ C₂).encard := by
  have h1 : (C₁ \ C₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hne (hC₁.eq_of_subset_isCircuit hC₂ hemp)
  have h2 : (C₂ \ C₁).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hne (hC₂.eq_of_subset_isCircuit hC₁ hemp).symm
  obtain ⟨e₁, he₁C₁, he₁C₂⟩ := h1
  obtain ⟨e₂, he₂C₂, he₂C₁⟩ := h2
  have hene : e₁ ≠ e₂ := fun h => he₁C₂ (h ▸ he₂C₂)
  set U := C₁ ∪ C₂
  set U' := U \ {e₁, e₂}
  have hUE : U ⊆ M.E := union_subset hC₁.subset_ground hC₂.subset_ground
  have hUfin : U.Finite := M.ground_finite.subset hUE
  have hC₁sub : C₁ \ {e₁} ⊆ U' := by
    intro x hx
    refine ⟨Or.inl hx.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hx.2, fun h => he₂C₁ (h ▸ hx.1)⟩
  have hC₂sub : C₂ \ {e₂} ⊆ U' := by
    intro x hx
    refine ⟨Or.inr hx.1, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => he₁C₂ (h ▸ hx.1), hx.2⟩
  have he₁cl : e₁ ∈ M.closure U' :=
    M.closure_subset_closure hC₁sub (isCircuit_mem_closure_sdiff hC₁ he₁C₁)
  have he₂cl : e₂ ∈ M.closure U' :=
    M.closure_subset_closure hC₂sub (isCircuit_mem_closure_sdiff hC₂ he₂C₂)
  have hUsubCl : U ⊆ M.closure U' := by
    intro x hx
    by_cases hx1 : x = e₁
    · exact hx1 ▸ he₁cl
    · by_cases hx2 : x = e₂
      · exact hx2 ▸ he₂cl
      · exact M.subset_closure U' (sdiff_subset.trans hUE)
          ⟨hx, by simp [hx1, hx2]⟩
  have hrkU : M.eRk U ≤ U'.encard := by
    calc M.eRk U
        ≤ M.eRk (M.closure U') := M.eRk_mono hUsubCl
      _ = M.eRk U' := M.eRk_closure_eq U'
      _ ≤ U'.encard := M.eRk_le_encard U'
  have hUcard : U'.encard + 2 = U.encard := by
    have hpair : ({e₁, e₂} : Set α).encard = 2 := Set.encard_pair hene
    have hsub : {e₁, e₂} ⊆ U := by
      intro x hx
      rcases mem_insert_iff.1 hx with rfl | hx2
      · exact Or.inl he₁C₁
      · rw [mem_singleton_iff] at hx2
        exact Or.inr (hx2 ▸ he₂C₂)
    rw [← hpair, ← Set.encard_union_eq disjoint_sdiff_self_left, sdiff_union_of_subset hsub]
  have hUspan : M.eRk U = (n : ℕ∞) := by
    apply le_antisymm
    · rw [← hrank]
      exact M.eRk_le_eRank U
    · by_contra hlt
      push Not at hlt
      have hnull := copaving_nonspanning_nullity hcop hrank hUE hlt
      have hU'fin : U'.encard ≠ ⊤ := (hUfin.subset sdiff_subset).encard_lt_top.ne
      have hUfin' : U.encard ≠ ⊤ := hUfin.encard_lt_top.ne
      have hRkfin : M.eRk U ≠ ⊤ := (lt_of_lt_of_le hlt (by simp)).ne
      lift U'.encard to ℕ using hU'fin with a ha
      lift U.encard to ℕ using hUfin' with b hb
      lift M.eRk U to ℕ using hRkfin with r hr
      norm_cast at hrkU hUcard hnull
      omega
  have hU'fin : U'.encard ≠ ⊤ := (hUfin.subset sdiff_subset).encard_lt_top.ne
  have hUfin' : U.encard ≠ ⊤ := hUfin.encard_lt_top.ne
  rw [hUspan] at hrkU
  lift U'.encard to ℕ using hU'fin with a ha
  lift U.encard to ℕ using hUfin' with b hb
  norm_cast at hrkU hUcard ⊢
  omega

end MatroidStructure

section CombinatorialCore

/-- The number of permutations `π : Equiv.Perm (Fin n)` sending `j` to `k` is independent
of `k`. -/
private lemma card_perm_apply_eq {n : ℕ} (j k₁ k₂ : Fin n) :
    Fintype.card {π : Equiv.Perm (Fin n) // π j = k₁} =
    Fintype.card {π : Equiv.Perm (Fin n) // π j = k₂} := by
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨π, hπ⟩ => ⟨Equiv.swap k₁ k₂ * π, by simp [hπ]⟩
      invFun := fun ⟨π, hπ⟩ => ⟨Equiv.swap k₁ k₂ * π, by simp [hπ]⟩
      left_inv := fun ⟨π, _⟩ => by ext x; simp
      right_inv := fun ⟨π, _⟩ => by ext x; simp }

/-- `n` times the number of permutations sending `j` to `k` equals `|Perm (Fin n)|`. -/
private lemma mul_card_perm_apply_eq {n : ℕ} (j k : Fin n) :
    n * Fintype.card {π : Equiv.Perm (Fin n) // π j = k} =
    Fintype.card (Equiv.Perm (Fin n)) := by
  have hsum :
      ∑ k' : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // π j = k'} =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨_, π, _⟩ => π
        invFun := fun π => ⟨π j, π, rfl⟩
        left_inv := fun ⟨k', π, h⟩ => by subst h; rfl
        right_inv := fun _ => rfl }
  calc n * Fintype.card {π : Equiv.Perm (Fin n) // π j = k}
      = ∑ _ : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // π j = k} := by
          simp
    _ = ∑ k' : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // π j = k'} := by
          refine Finset.sum_congr rfl fun k' _ => card_perm_apply_eq j k k'
    _ = Fintype.card (Equiv.Perm (Fin n)) := hsum

/-- Given two distinct elements `a ≠ b` in `Fin n` (with `n ≥ 2`), there exists a
permutation `π : Equiv.Perm (Fin n)` with `π ⟨0, _⟩ = a` and `π ⟨1, _⟩ = b`. -/
private lemma exists_perm_zero_one {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap z a
  have hπ₁z : π₁ z = a := Equiv.swap_apply_left z a
  have hπ₁o_ne_a : π₁ o ≠ a := by
    intro h
    exact hzo (π₁.injective (hπ₁z.trans h.symm))
  let π : Equiv.Perm (Fin n) := Equiv.swap (π₁ o) b * π₁
  refine ⟨π, ?_, ?_⟩
  · change Equiv.swap (π₁ o) b (π₁ z) = a
    rw [hπ₁z]
    exact Equiv.swap_apply_of_ne_of_ne hπ₁o_ne_a.symm hab
  · change Equiv.swap (π₁ o) b (π₁ o) = b
    exact Equiv.swap_apply_left (π₁ o) b

/-- Abstract subcube-packing + first-moment existence theorem for Rota's Basis Conjecture
on co-paving matroids of rank `n ≥ 2`. -/
private lemma rota_copaving_ge_two {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {M : Matroid α} [M.Finite]
    (hcop : IsCopaving M) (hrank : M.eRank = (n : ℕ∞))
    (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (e : Fin n → Fin n → α)
    (he_inj : ∀ i, Function.Injective (e i))
    (he_range : ∀ i, Set.range (e i) = B i) :
    ∃ σ : Fin n → Equiv.Perm (Fin n),
      ∀ j : Fin n, M.IsBase (Set.range (fun i => e i (σ i j))) := by
  classical
  have he_mem : ∀ i k, e i k ∈ B i := fun i k => by
    rw [← he_range i]; exact Set.mem_range_self k
  have he_eq : ∀ {i₁ i₂ k₁ k₂}, e i₁ k₁ = e i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂ := by
    intro i₁ i₂ k₁ k₂ h
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj i₁ i₂ hne) (he_mem i₁ k₁) (h ▸ he_mem i₂ k₂)
    subst hi
    exact ⟨rfl, he_inj i₁ h⟩
  let tupleSet : (Fin n → Fin n) → Set α := fun t => Set.range (fun i => e i (t i))
  have htuple_inj : ∀ t : Fin n → Fin n, Function.Injective (fun i => e i (t i)) := by
    intro t i₁ i₂ h
    exact (he_eq h).1
  have htuple_card : ∀ t : Fin n → Fin n, (tupleSet t).encard = (n : ℕ∞) := by
    intro t
    have hfin : (Finset.univ.image (fun i : Fin n => e i (t i)) : Set α) = tupleSet t := by
      ext x; simp [tupleSet]
    rw [← hfin, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (htuple_inj t), Finset.card_univ, Fintype.card_fin]
  have htuple_subE : ∀ t : Fin n → Fin n, tupleSet t ⊆ M.E := by
    intro t x hx
    rcases hx with ⟨i, rfl⟩
    exact (hB i).subset_ground (he_mem i (t i))
  have htuple_base_iff : ∀ t, M.IsBase (tupleSet t) ↔ M.Indep (tupleSet t) := by
    intro t
    refine ⟨fun h => h.indep, fun h => ?_⟩
    have hfin : (tupleSet t).Finite := Set.finite_range _
    apply h.isBase_of_eRk_ge hfin
    rw [h.eRk_eq_encard, htuple_card t, hrank]
  have htuple_notBase_iff : ∀ t, ¬ M.IsBase (tupleSet t) ↔ ∃ C, M.IsCircuit C ∧ C ⊆ tupleSet t := by
    intro t
    rw [htuple_base_iff]
    constructor
    · intro hnot
      have hdep : M.Dep (tupleSet t) := ⟨hnot, htuple_subE t⟩
      obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
      exact ⟨C, hC, hCsub⟩
    · rintro ⟨C, hC, hCsub⟩ hind
      exact hC.not_indep (hind.subset hCsub)
  have hcircuit_two : ∀ {t C}, M.IsCircuit C → C ⊆ tupleSet t →
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ e i₁ (t i₁) ∈ C ∧ e i₂ (t i₂) ∈ C := by
    intro t C hC hCsub
    obtain ⟨x, hxC⟩ := hC.nonempty
    obtain ⟨i₁, rfl⟩ := hCsub hxC
    have hne : (C \ {e i₁ (t i₁)}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty, subset_singleton_iff_eq] at hemp
      rcases hemp with h0 | h1
      · exact hC.nonempty.ne_empty h0
      · have hind : M.Indep {e i₁ (t i₁)} :=
          (hB i₁).indep.subset (singleton_subset_iff.2 (he_mem i₁ (t i₁)))
        exact hC.not_indep (h1 ▸ hind)
    obtain ⟨y, hyC, hyne⟩ := hne
    obtain ⟨i₂, rfl⟩ := hCsub hyC
    have hi12 : i₁ ≠ i₂ := fun h => hyne (by simp [h])
    exact ⟨i₁, i₂, hi12, hxC, hyC⟩
  let Bad : Finset (Fin n → Fin n) := Finset.univ.filter (fun t => ¬ M.IsBase (tupleSet t))
  have hfiber_bound : ∀ i₀ : Fin n,
      let H := {i : Fin n // i ≠ i₀} → Fin n
      let ySet : H → Set α := fun y => Set.range (fun j : {i : Fin n // i ≠ i₀} => e j.1 (y j))
      let R : Finset H := Finset.univ.filter (fun y => ∃ C, M.IsCircuit C ∧ C ⊆ ySet y)
      Bad.card + (n - 1) * R.card ≤ n ^ (n - 1) ∧
      ∀ y : H, y ∉ R →
        (Finset.univ.filter (fun a : Fin n =>
          (fun i => if h : i = i₀ then a else y ⟨i, h⟩) ∈ Bad)).card ≤ 1 := by
    intro i₀
    let H := {i : Fin n // i ≠ i₀} → Fin n
    let ext : H → Fin n → (Fin n → Fin n) :=
      fun y a i => if h : i = i₀ then a else y ⟨i, h⟩
    let ySet : H → Set α := fun y => Set.range (fun j : {i : Fin n // i ≠ i₀} => e j.1 (y j))
    let R : Finset H := Finset.univ.filter (fun y => ∃ C, M.IsCircuit C ∧ C ⊆ ySet y)
    let Y : Finset H := Finset.univ.filter (fun y => y ∉ R ∧ ∃ a : Fin n, ext y a ∈ Bad)
    let G : Finset H := Finset.univ.filter (fun y => y ∉ R ∧ ∀ a : Fin n, ext y a ∉ Bad)
    have hcardSub : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcardH : Fintype.card H = n ^ (n - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, hcardSub]
    have hySet_card : ∀ y : H, (ySet y).encard = ((n - 1 : ℕ) : ℕ∞) := by
      intro y
      have hinj : Function.Injective (fun j : {i : Fin n // i ≠ i₀} => e j.1 (y j)) := by
        intro j₁ j₂ h
        exact Subtype.ext (he_eq h).1
      have hfin : (Finset.univ.image (fun j : {i : Fin n // i ≠ i₀} => e j.1 (y j)) : Set α) =
          ySet y := by
        ext x; simp [ySet]
      rw [← hfin, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, hcardSub]
    have hext_set : ∀ (y : H) (a : Fin n),
        tupleSet (ext y a) = insert (e i₀ a) (ySet y) := by
      intro y a
      ext x
      simp only [tupleSet, ySet, Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h : i = i₀
        · subst h; left; simp [ext]
        · right; refine ⟨⟨i, h⟩, ?_⟩; simp [ext, h]
      · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
        · exact ⟨i₀, by simp [ext]⟩
        · exact ⟨i, by simp [ext, hi]⟩
    have hY_le_one : ∀ y : H, y ∉ R →
        (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card ≤ 1 := by
      intro y hyR
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at ha₁ ha₂
      obtain ⟨C₁, hC₁, hC₁sub⟩ := (htuple_notBase_iff _).1 ha₁
      obtain ⟨C₂, hC₂, hC₂sub⟩ := (htuple_notBase_iff _).1 ha₂
      by_contra hne
      have hCeq : C₁ = C₂ := by
        by_contra hCne
        have hge := copaving_circuits_union_encard hcop hrank hC₁ hC₂ hCne
        have hsub : C₁ ∪ C₂ ⊆ insert (e i₀ a₁) (insert (e i₀ a₂) (ySet y)) := by
          refine union_subset ?_ ?_
          · rw [hext_set] at hC₁sub
            exact hC₁sub.trans (insert_subset_insert (subset_insert (e i₀ a₂) (ySet y)))
          · rw [hext_set] at hC₂sub
            exact hC₂sub.trans (subset_insert _ _)
        have hle : (C₁ ∪ C₂).encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
          calc (C₁ ∪ C₂).encard
              ≤ (insert (e i₀ a₁) (insert (e i₀ a₂) (ySet y))).encard :=
                Set.encard_le_encard hsub
            _ ≤ (insert (e i₀ a₂) (ySet y)).encard + 1 := Set.encard_insert_le _ _
            _ ≤ ((ySet y).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
            _ = (((n - 1 : ℕ) : ℕ∞) + 1) + 1 := by rw [hySet_card]
            _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
        have hcontra := le_trans hge hle
        norm_cast at hcontra
        omega
      subst hCeq
      have hCsub_y : C₁ ⊆ ySet y := by
        intro x hx
        have hx1 : x ∈ insert (e i₀ a₁) (ySet y) := (hext_set y a₁) ▸ hC₁sub hx
        have hx2 : x ∈ insert (e i₀ a₂) (ySet y) := (hext_set y a₂) ▸ hC₂sub hx
        rcases mem_insert_iff.1 hx1 with rfl | h1
        · rcases mem_insert_iff.1 hx2 with h12 | h2
          · exact False.elim (hne (he_inj i₀ h12))
          · exact h2
        · exact h1
      exact hyR (Finset.mem_filter.2 ⟨Finset.mem_univ _, C₁, hC₁, hCsub_y⟩)
    let equivExt : H × Fin n ≃ (Fin n → Fin n) :=
      { toFun := fun p => ext p.1 p.2
        invFun := fun t => (fun j => t j.1, t i₀)
        left_inv := fun ⟨y, a⟩ => by
          ext j
          · simp [ext, j.2]
          · simp [ext]
        right_inv := fun t => by
          ext i
          by_cases h : i = i₀
          · subst h; simp [ext]
          · simp [ext, h] }
    have hBad_sum : Bad.card =
        ∑ y : H, (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card := by
      have h1 : Bad.card = (Finset.univ.filter (fun p : H × Fin n => ext p.1 p.2 ∈ Bad)).card := by
        refine Finset.card_bij (fun t _ => equivExt.symm t) ?_ ?_ ?_
        · intro t ht
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          change equivExt (equivExt.symm t) ∈ Bad
          rw [equivExt.apply_symm_apply]
          exact ht
        · intro t₁ _ t₂ _ h
          exact equivExt.symm.injective h
        · intro p hp
          refine ⟨equivExt p, ?_, equivExt.symm_apply_apply p⟩
          exact (Finset.mem_filter.1 hp).2
      rw [h1]
      trans ∑ y : H, ∑ a : Fin n, if ext y a ∈ Bad then 1 else 0
      · rw [Finset.card_filter, ← Fintype.sum_prod_type']
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_filter]
    have hR_fiber : ∀ y ∈ R,
        (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card = n := by
      intro y hyR
      obtain ⟨C, hC, hCsub⟩ := (Finset.mem_filter.1 hyR).2
      have hall : Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad) = Finset.univ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Bad]
        rw [htuple_notBase_iff]
        exact ⟨C, hC, hCsub.trans (by rw [hext_set]; exact subset_insert _ _)⟩
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hY_fiber : ∀ y ∈ Y,
        (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card = 1 := by
      intro y hyY
      obtain ⟨hyR, ⟨a, ha⟩⟩ := (Finset.mem_filter.1 hyY).2
      have hge : 1 ≤ (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card :=
        Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
      exact le_antisymm (hY_le_one y hyR) hge
    have hG_fiber : ∀ y ∈ G,
        (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card = 0 := by
      intro y hyG
      obtain ⟨_, hnone⟩ := (Finset.mem_filter.1 hyG).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _
      exact hnone a
    have hRYG_union : (Finset.univ : Finset H) = R ∪ (Y ∪ G) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      by_cases hyR : y ∈ R
      · exact Or.inl hyR
      · right
        by_cases hex : ∃ a : Fin n, ext y a ∈ Bad
        · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyR, hex⟩)
        · push Not at hex
          exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyR, hex⟩)
    have hdisj_R_YG : Disjoint R (Y ∪ G) := by
      rw [Finset.disjoint_left]
      intro y hyR hyYG
      rcases Finset.mem_union.1 hyYG with hyY | hyG
      · exact (Finset.mem_filter.1 hyY).2.1 hyR
      · exact (Finset.mem_filter.1 hyG).2.1 hyR
    have hdisj_Y_G : Disjoint Y G := by
      rw [Finset.disjoint_left]
      intro y hyY hyG
      obtain ⟨_, a, ha⟩ := (Finset.mem_filter.1 hyY).2
      exact (Finset.mem_filter.1 hyG).2.2 a ha
    have hRYG_card : R.card + Y.card + G.card = n ^ (n - 1) := by
      have h := congrArg Finset.card hRYG_union
      rw [Finset.card_univ, hcardH, Finset.card_union_of_disjoint hdisj_R_YG,
        Finset.card_union_of_disjoint hdisj_Y_G] at h
      omega
    have hBad_eq : Bad.card = n * R.card + Y.card := by
      rw [hBad_sum, hRYG_union, Finset.sum_union hdisj_R_YG, Finset.sum_union hdisj_Y_G]
      have sR : ∑ y ∈ R, (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card =
          n * R.card := by
        rw [Finset.sum_congr rfl hR_fiber, Finset.sum_const, smul_eq_mul, mul_comm]
      have sY : ∑ y ∈ Y, (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card =
          Y.card := by
        rw [Finset.sum_congr rfl hY_fiber, Finset.sum_const, smul_eq_mul, mul_one]
      have sG : ∑ y ∈ G, (Finset.univ.filter (fun a : Fin n => ext y a ∈ Bad)).card = 0 := by
        rw [Finset.sum_congr rfl hG_fiber, Finset.sum_const_zero]
      rw [sR, sY, sG, add_zero]
    let Adj : H → H → Prop := fun y y' => (Finset.univ.filter (fun j => y j ≠ y' j)).card = 1
    have hdeg_out : ∀ y ∈ R, 2 * (n - 1) ≤ (G.filter (Adj y)).card := by
      intro y hyR
      obtain ⟨C, hC, hCsub⟩ := (Finset.mem_filter.1 hyR).2
      have hCsub_t : C ⊆ tupleSet (ext y ⟨0, by omega⟩) :=
        hCsub.trans (by rw [hext_set]; exact subset_insert _ _)
      obtain ⟨i₁, i₂, hi12, hx₁C, hx₂C⟩ := hcircuit_two hC hCsub_t
      have hi₁_ne : i₁ ≠ i₀ := by
        intro hEq
        subst hEq
        obtain ⟨j, hj⟩ := hCsub hx₁C
        exact j.2 (he_eq hj).1
      have hi₂_ne : i₂ ≠ i₀ := by
        intro hEq
        subst hEq
        obtain ⟨j, hj⟩ := hCsub hx₂C
        exact j.2 (he_eq hj).1
      let j₁ : {i : Fin n // i ≠ i₀} := ⟨i₁, hi₁_ne⟩
      let j₂ : {i : Fin n // i ≠ i₀} := ⟨i₂, hi₂_ne⟩
      have hj12 : j₁ ≠ j₂ := fun h => hi12 (congrArg Subtype.val h)
      have hj₁C : e j₁.1 (y j₁) ∈ C := by
        simpa [ext, hi₁_ne, j₁] using hx₁C
      have hj₂C : e j₂.1 (y j₂) ∈ C := by
        simpa [ext, hi₂_ne, j₂] using hx₂C
      let S₁ := Finset.univ.filter (fun v : Fin n => v ≠ y j₁)
      let S₂ := Finset.univ.filter (fun v : Fin n => v ≠ y j₂)
      have hS₁ : S₁.card = n - 1 := by
        rw [show S₁ = Finset.univ.erase (y j₁) by ext v; simp [S₁],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hS₂ : S₂.card = n - 1 := by
        rw [show S₂ = Finset.univ.erase (y j₂) by ext v; simp [S₂],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      let upd : {i : Fin n // i ≠ i₀} → Fin n → H :=
        fun j v k => if k = j then v else y k
      have hupd_mem : ∀ (j : {i : Fin n // i ≠ i₀}) (v : Fin n),
          e j.1 (y j) ∈ C → v ≠ y j → upd j v ∈ G.filter (Adj y) := by
        intro j v hjC hv
        have hadj : Adj y (upd j v) := by
          have hfilt : Finset.univ.filter (fun k => y k ≠ upd j v k) = {j} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, upd]
            by_cases hkj : k = j
            · subst hkj; simp [hv.symm]
            · simp [hkj]
          simp [Adj, hfilt]
        have hnoBad : ∀ a : Fin n, ext (upd j v) a ∉ Bad := by
          intro a ha
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨C', hC', hC'sub⟩ := (htuple_notBase_iff _).1 ha
          have hCne : C ≠ C' := by
            intro hEq
            subst hEq
            have hmem := hC'sub hjC
            rcases hmem with ⟨k, hk⟩
            have hk_eq := he_eq hk
            have hkj : k = j.1 := hk_eq.1
            subst hkj
            have hv_eq : v = y j := by
              have hval := hk_eq.2
              simp [ext, j.2, upd] at hval
              exact hval
            exact hv hv_eq
          have hge := copaving_circuits_union_encard hcop hrank hC hC' hCne
          have hC'sub2 : C' ⊆ insert (e i₀ a) (insert (e j.1 v) (ySet y)) := by
            intro x hx
            have hx' := (hext_set (upd j v) a) ▸ hC'sub hx
            rcases mem_insert_iff.1 hx' with rfl | ⟨k, rfl⟩
            · exact mem_insert _ _
            · by_cases hkj : k = j
              · subst hkj; exact mem_insert_of_mem _ (by simp [upd])
              · exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨k, by simp [upd, hkj]⟩)
          have hUsub : C ∪ C' ⊆ insert (e i₀ a) (insert (e j.1 v) (ySet y)) :=
            union_subset (hCsub.trans ((subset_insert _ _).trans (subset_insert _ _))) hC'sub2
          have hle : (C ∪ C').encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
            calc (C ∪ C').encard
                ≤ (insert (e i₀ a) (insert (e j.1 v) (ySet y))).encard :=
                  Set.encard_le_encard hUsub
              _ ≤ (insert (e j.1 v) (ySet y)).encard + 1 := Set.encard_insert_le _ _
              _ ≤ ((ySet y).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
              _ = (((n - 1 : ℕ) : ℕ∞) + 1) + 1 := by rw [hySet_card]
              _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
          have hcontra := le_trans hge hle
          norm_cast at hcontra
          omega
        have hnotR : upd j v ∉ R := by
          intro hR'
          obtain ⟨C', hC', hC'sub⟩ := (Finset.mem_filter.1 hR').2
          apply hnoBad ⟨0, by omega⟩
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [htuple_notBase_iff]
          exact ⟨C', hC', hC'sub.trans (by rw [hext_set]; exact subset_insert _ _)⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotR, hnoBad⟩, hadj⟩
      let img₁ := S₁.image (upd j₁)
      let img₂ := S₂.image (upd j₂)
      have himg₁_card : img₁.card = n - 1 := by
        rw [Finset.card_image_of_injective]
        · exact hS₁
        · intro v₁ v₂ h
          have := congrFun h j₁
          simpa [upd] using this
      have himg₂_card : img₂.card = n - 1 := by
        rw [Finset.card_image_of_injective]
        · exact hS₂
        · intro v₁ v₂ h
          have := congrFun h j₂
          simpa [upd] using this
      have hdisj_img : Disjoint img₁ img₂ := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_image.1 hz₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.1 hz₂ with ⟨v₂, hv₂, hEq⟩
        have hval := congrFun hEq j₁
        simp only [upd, ↓reduceIte, hj12] at hval
        exact (Finset.mem_filter.1 hv₁).2 hval.symm
      have hsub_img : img₁ ∪ img₂ ⊆ G.filter (Adj y) := by
        refine Finset.union_subset ?_ ?_
        · intro z hz
          rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
          exact hupd_mem j₁ v hj₁C (Finset.mem_filter.1 hv).2
        · intro z hz
          rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
          exact hupd_mem j₂ v hj₂C (Finset.mem_filter.1 hv).2
      calc 2 * (n - 1)
          = img₁.card + img₂.card := by rw [himg₁_card, himg₂_card]; omega
        _ = (img₁ ∪ img₂).card := (Finset.card_union_of_disjoint hdisj_img).symm
        _ ≤ (G.filter (Adj y)).card := Finset.card_le_card hsub_img
    have hdeg_in : ∀ y' ∈ G, (R.filter (fun y => Adj y y')).card ≤ 1 := by
      intro y' hy'G
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      have hy₁R := (Finset.mem_filter.1 hy₁).1
      have hadj₁ : Adj y₁ y' := (Finset.mem_filter.1 hy₁).2
      have hy₂R := (Finset.mem_filter.1 hy₂).1
      have hadj₂ : Adj y₂ y' := (Finset.mem_filter.1 hy₂).2
      obtain ⟨C₁, hC₁, hC₁sub⟩ := (Finset.mem_filter.1 hy₁R).2
      obtain ⟨C₂, hC₂, hC₂sub⟩ := (Finset.mem_filter.1 hy₂R).2
      obtain ⟨j₁, hj₁eq⟩ := Finset.card_eq_one.1 hadj₁
      obtain ⟨j₂, hj₂eq⟩ := Finset.card_eq_one.1 hadj₂
      have hy₁_sub : ySet y₁ ⊆ insert (e j₁.1 (y₁ j₁)) (ySet y') := by
        rintro _ ⟨k, rfl⟩
        by_cases hkj : k = j₁
        · subst hkj; exact mem_insert _ _
        · have hEqk : y₁ k = y' k := by
            by_contra hne
            have hkmem : k ∈ Finset.univ.filter (fun j => y₁ j ≠ y' j) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
            rw [hj₁eq, Finset.mem_singleton] at hkmem
            exact hkj hkmem
          exact mem_insert_of_mem _ ⟨k, by dsimp only; rw [hEqk]⟩
      have hy₂_sub : ySet y₂ ⊆ insert (e j₂.1 (y₂ j₂)) (ySet y') := by
        rintro _ ⟨k, rfl⟩
        by_cases hkj : k = j₂
        · subst hkj; exact mem_insert _ _
        · have hEqk : y₂ k = y' k := by
            by_contra hne
            have hkmem : k ∈ Finset.univ.filter (fun j => y₂ j ≠ y' j) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
            rw [hj₂eq, Finset.mem_singleton] at hkmem
            exact hkj hkmem
          exact mem_insert_of_mem _ ⟨k, by dsimp only; rw [hEqk]⟩
      have hCeq : C₁ = C₂ := by
        by_contra hCne
        have hge := copaving_circuits_union_encard hcop hrank hC₁ hC₂ hCne
        have hUsub : C₁ ∪ C₂ ⊆ insert (e j₁.1 (y₁ j₁)) (insert (e j₂.1 (y₂ j₂)) (ySet y')) :=
          union_subset
            (hC₁sub.trans (hy₁_sub.trans (insert_subset_insert (subset_insert (e j₂.1 (y₂ j₂)) (ySet y')))))
            (hC₂sub.trans (hy₂_sub.trans (subset_insert _ _)))
        have hle : (C₁ ∪ C₂).encard ≤ ((n + 1 : ℕ) : ℕ∞) := by
          calc (C₁ ∪ C₂).encard
              ≤ (insert (e j₁.1 (y₁ j₁)) (insert (e j₂.1 (y₂ j₂)) (ySet y'))).encard :=
                Set.encard_le_encard hUsub
            _ ≤ (insert (e j₂.1 (y₂ j₂)) (ySet y')).encard + 1 := Set.encard_insert_le _ _
            _ ≤ ((ySet y').encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
            _ = (((n - 1 : ℕ) : ℕ∞) + 1) + 1 := by rw [hySet_card]
            _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
        have hcontra := le_trans hge hle
        norm_cast at hcontra
        omega
      subst hCeq
      by_contra hyne
      have hCsub_y' : C₁ ⊆ ySet y' := by
        intro x hx
        have hx1 := hy₁_sub (hC₁sub hx)
        have hx2 := hy₂_sub (hC₂sub hx)
        rcases mem_insert_iff.1 hx1 with rfl | h1
        · rcases mem_insert_iff.1 hx2 with h12 | h2
          · obtain ⟨hj_eq, hv_eq⟩ := he_eq h12
            have hj12 : j₁ = j₂ := Subtype.ext hj_eq
            subst hj12
            exfalso
            apply hyne
            funext k
            by_cases hkj : k = j₁
            · subst hkj; exact hv_eq
            · have hk1 : y₁ k = y' k := by
                by_contra hne
                have hkmem : k ∈ Finset.univ.filter (fun j => y₁ j ≠ y' j) :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
                rw [hj₁eq, Finset.mem_singleton] at hkmem
                exact hkj hkmem
              have hk2 : y₂ k = y' k := by
                by_contra hne
                have hkmem : k ∈ Finset.univ.filter (fun j => y₂ j ≠ y' j) :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
                rw [hj₂eq, Finset.mem_singleton] at hkmem
                exact hkj hkmem
              rw [hk1, hk2]
          · exact h2
        · exact h1
      have hy'R : y' ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, C₁, hC₁, hCsub_y'⟩
      exact (Finset.mem_filter.1 hy'G).2.1 hy'R
    have hG_ge : 2 * (n - 1) * R.card ≤ G.card := by
      calc 2 * (n - 1) * R.card
          = ∑ _ ∈ R, 2 * (n - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ R, (G.filter (Adj y)).card := Finset.sum_le_sum hdeg_out
        _ = ∑ y' ∈ G, (R.filter (fun y => Adj y y')).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
        _ ≤ ∑ _ ∈ G, 1 := Finset.sum_le_sum hdeg_in
        _ = G.card := by simp
    refine ⟨?_, hY_le_one⟩
    have hmul : n * R.card = R.card + (n - 1) * R.card := by
      have hn1 : n = 1 + (n - 1) := by omega
      conv_lhs => rw [hn1, add_mul, one_mul]
    have h2 : 2 * (n - 1) * R.card = (n - 1) * R.card + (n - 1) * R.card := by ring
    rw [h2] at hG_ge
    change Bad.card + (n - 1) * R.card ≤ n ^ (n - 1)
    omega
  have hBad_le : Bad.card ≤ n ^ (n - 1) := by
    have h0 := (hfiber_bound ⟨0, by omega⟩).1
    omega
  let Ω := Fin n → Equiv.Perm (Fin n)
  let col : Ω → Fin n → (Fin n → Fin n) := fun σ j i => σ i j
  let X : Ω → ℕ := fun σ => (Finset.univ.filter (fun j : Fin n => col σ j ∈ Bad)).card
  let z0 : Fin n := ⟨0, by omega⟩
  let c0 : ℕ := Fintype.card {π : Equiv.Perm (Fin n) // π z0 = z0}
  have hc0_eq : ∀ j k : Fin n, Fintype.card {π : Equiv.Perm (Fin n) // π j = k} = c0 := by
    intro j k
    have h1 : Fintype.card {π : Equiv.Perm (Fin n) // π j = k} =
        Fintype.card {π : Equiv.Perm (Fin n) // π z0 = k} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨π, hπ⟩ => ⟨π * Equiv.swap j z0, by simp [hπ]⟩
          invFun := fun ⟨π, hπ⟩ => ⟨π * Equiv.swap j z0, by simp [hπ]⟩
          left_inv := fun ⟨π, _⟩ => by ext x; simp
          right_inv := fun ⟨π, _⟩ => by ext x; simp }
    rw [h1]
    exact card_perm_apply_eq z0 k z0
  have hcol_card : ∀ (j : Fin n) (t : Fin n → Fin n),
      (Finset.univ.filter (fun σ : Ω => col σ j = t)).card = c0 ^ n := by
    intro j t
    have heq : (Finset.univ.filter (fun σ : Ω => col σ j = t)).card =
        Fintype.card (∀ i : Fin n, {π : Equiv.Perm (Fin n) // π j = t i}) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨σ, hσ⟩ i =>
            ⟨σ i, congrFun (Finset.mem_filter.1 hσ).2 i⟩
          invFun := fun f =>
            ⟨fun i => (f i).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => (f i).2⟩⟩
          left_inv := fun ⟨σ, _⟩ => by ext i x; rfl
          right_inv := fun f => by ext i x; rfl }
    rw [heq, Fintype.card_pi]
    simp [hc0_eq]
  have hsumX : ∑ σ : Ω, X σ = n * Bad.card * c0 ^ n := by
    calc ∑ σ : Ω, X σ
        = ∑ σ : Ω, ∑ j : Fin n, if col σ j ∈ Bad then 1 else 0 := by
            refine Finset.sum_congr rfl fun σ _ => Finset.card_filter _ _
      _ = ∑ j : Fin n, ∑ σ : Ω, if col σ j ∈ Bad then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ t ∈ Bad, (Finset.univ.filter (fun σ : Ω => col σ j = t)).card := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hstep : ∀ σ : Ω, (if col σ j ∈ Bad then (1 : ℕ) else 0) =
                ∑ t ∈ Bad, if col σ j = t then 1 else 0 := by
              intro σ
              simp
            simp_rw [hstep]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
      _ = ∑ _ : Fin n, ∑ _ ∈ Bad, c0 ^ n := by
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun t _ => hcol_card j t
      _ = n * Bad.card * c0 ^ n := by
            simp [mul_assoc]
  have hcardΩ : Fintype.card Ω = n ^ n * c0 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ← mul_card_perm_apply_eq z0 z0, mul_pow]
  have hmoment : n ^ (n - 1) * (∑ σ : Ω, X σ) = Bad.card * Fintype.card Ω := by
    have hpow : n ^ (n - 1) * n = n ^ n := by
      rw [← pow_succ, show (n - 1) + 1 = n by omega]
    rw [hsumX, hcardΩ]
    calc n ^ (n - 1) * (n * Bad.card * c0 ^ n)
        = Bad.card * ((n ^ (n - 1) * n) * c0 ^ n) := by ring
      _ = Bad.card * (n ^ n * c0 ^ n) := by rw [hpow]
  have hexZero : ∃ σ : Ω, X σ = 0 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ σ : Ω, 1 ≤ X σ := fun σ => Nat.pos_of_ne_zero (hall σ)
    rcases lt_or_eq_of_le hBad_le with hlt | heq
    · have hsum_ge : Fintype.card Ω ≤ ∑ σ : Ω, X σ := by
        calc Fintype.card Ω = ∑ _ : Ω, 1 := by simp
          _ ≤ ∑ σ : Ω, X σ := Finset.sum_le_sum fun σ _ => hall1 σ
      have hΩpos : 0 < Fintype.card Ω := Fintype.card_pos
      have h1 : n ^ (n - 1) * Fintype.card Ω ≤ Bad.card * Fintype.card Ω := by
        rw [← hmoment]
        exact Nat.mul_le_mul_left _ hsum_ge
      have h2 : n ^ (n - 1) ≤ Bad.card := Nat.le_of_mul_le_mul_right h1 hΩpos
      omega
    · have hdiff2 : ∀ {t₁ t₂ : Fin n → Fin n}, t₁ ∈ Bad → t₂ ∈ Bad → t₁ ≠ t₂ →
          ∀ j : Fin n, ∃ k : Fin n, k ≠ j ∧ t₁ k ≠ t₂ k := by
        intro t₁ t₂ ht₁ ht₂ hne j
        by_contra hallEq
        push Not at hallEq
        have hfb := hfiber_bound j
        have hR0 : (Finset.univ.filter (fun y : {i : Fin n // i ≠ j} → Fin n =>
            ∃ C, M.IsCircuit C ∧ C ⊆ Set.range (fun k : {i : Fin n // i ≠ j} => e k.1 (y k)))).card = 0 := by
          have h1 := hfb.1
          rw [heq] at h1
          have hn1 : 0 < n - 1 := by omega
          nlinarith
        let y : {i : Fin n // i ≠ j} → Fin n := fun k => t₁ k.1
        have hyR : y ∉ Finset.univ.filter (fun y : {i : Fin n // i ≠ j} → Fin n =>
            ∃ C, M.IsCircuit C ∧ C ⊆ Set.range (fun k : {i : Fin n // i ≠ j} => e k.1 (y k))) := by
          rw [Finset.card_eq_zero.1 hR0]
          exact Finset.notMem_empty _
        have hle1 := hfb.2 y hyR
        have ha1 : t₁ j ∈ Finset.univ.filter (fun a : Fin n =>
            (fun i => if h : i = j then a else y ⟨i, h⟩) ∈ Bad) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          convert ht₁ using 1
          funext i
          by_cases h : i = j
          · subst h; simp
          · simp [h, y]
        have ha2 : t₂ j ∈ Finset.univ.filter (fun a : Fin n =>
            (fun i => if h : i = j then a else y ⟨i, h⟩) ∈ Bad) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          convert ht₂ using 1
          funext i
          by_cases h : i = j
          · subst h; simp
          · simp [h, y, hallEq i h]
        have hj_eq : t₁ j = t₂ j := Finset.card_le_one.1 hle1 (t₁ j) ha1 (t₂ j) ha2
        apply hne
        funext i
        by_cases h : i = j
        · exact h ▸ hj_eq
        · exact hallEq i h
      have hBad_pos : 0 < Bad.card := by
        rw [heq]
        exact pow_pos (by omega) _
      obtain ⟨t₁, ht₁⟩ := Finset.card_pos.1 hBad_pos
      have hexDisj : ∃ t₂ ∈ Bad, ∀ i : Fin n, t₁ i ≠ t₂ i := by
        let Hits : Finset (Fin n → Fin n) :=
          Bad.filter (fun t => ∃ i : Fin n, t i = t₁ i)
        have hHits_sub : Hits ⊆ insert t₁ (Finset.univ.biUnion fun i : Fin n =>
            (Bad.erase t₁).filter (fun t => t i = t₁ i)) := by
          intro t ht
          rcases Finset.mem_filter.1 ht with ⟨htB, i, hi⟩
          by_cases hteq : t = t₁
          · subst hteq; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hteq, htB⟩, hi⟩⟩)
        have hslice_le : ∀ i : Fin n,
            ((Bad.erase t₁).filter (fun t => t i = t₁ i)).card ≤ n ^ (n - 2) - 1 := by
          intro i
          have hexj : ∃ j : Fin n, j ≠ i := by
            by_cases hi0 : i = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, by intro h; rw [hi0] at h; have := congrArg Fin.val h; simp at this⟩
            · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
          obtain ⟨j, hji⟩ := hexj
          let K := {k : Fin n // k ≠ i ∧ k ≠ j}
          have hcardK : Fintype.card K = n - 2 := by
            have hset : (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j)) =
                (Finset.univ.erase i).erase j := by
              ext k; simp [and_comm]
            rw [Fintype.card_subtype, hset,
              Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          let S := Bad.filter (fun t => t i = t₁ i)
          have hinj : Set.InjOn (fun (t : Fin n → Fin n) (k : K) => t k.1) (S : Set _) := by
            intro a ha b hb hEq
            have haB := (Finset.mem_filter.1 ha).1
            have hai := (Finset.mem_filter.1 ha).2
            have hbB := (Finset.mem_filter.1 hb).1
            have hbi := (Finset.mem_filter.1 hb).2
            by_contra hab
            obtain ⟨k, hkj, hkab⟩ := hdiff2 haB hbB hab j
            by_cases hki : k = i
            · subst hki; exact hkab (hai.trans hbi.symm)
            · have hkEq := congrFun hEq ⟨k, hki, hkj⟩
              exact hkab hkEq
          have hScard : S.card ≤ n ^ (n - 2) := by
            calc S.card
                = (S.image (fun (t : Fin n → Fin n) (k : K) => t k.1)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ : Finset (K → Fin n)).card := Finset.card_le_univ _
              _ = n ^ (n - 2) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardK]
          have ht₁S : t₁ ∈ S := Finset.mem_filter.2 ⟨ht₁, rfl⟩
          have hSerase : (Bad.erase t₁).filter (fun t => t i = t₁ i) = S.erase t₁ := by
            ext t; simp [S, and_left_comm, and_comm]
          rw [hSerase, Finset.card_erase_of_mem ht₁S]
          exact Nat.sub_le_sub_right hScard 1
        have hHits_lt : Hits.card < Bad.card := by
          have hpow2 : n * n ^ (n - 2) = n ^ (n - 1) := by
            conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
          have h1 : Hits.card ≤ 1 + n * (n ^ (n - 2) - 1) := by
            calc Hits.card
                ≤ (insert t₁ (Finset.univ.biUnion fun i : Fin n =>
                    (Bad.erase t₁).filter (fun t => t i = t₁ i))).card :=
                  Finset.card_le_card hHits_sub
              _ ≤ 1 + (Finset.univ.biUnion fun i : Fin n =>
                    (Bad.erase t₁).filter (fun t => t i = t₁ i)).card := by
                  rw [add_comm]
                  exact Finset.card_insert_le t₁ _
              _ ≤ 1 + ∑ i : Fin n, ((Bad.erase t₁).filter (fun t => t i = t₁ i)).card :=
                  Nat.add_le_add_left Finset.card_biUnion_le 1
              _ ≤ 1 + ∑ _ : Fin n, (n ^ (n - 2) - 1) :=
                  Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hslice_le i) 1
              _ = 1 + n * (n ^ (n - 2) - 1) := by simp
          have hpos2 : 1 ≤ n ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
          have hmul_sub : n * (n ^ (n - 2) - 1) + n = n * n ^ (n - 2) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos2]
          omega
        have hnonemp : (Bad \ Hits).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Bad ⊆ Hits := Finset.sdiff_eq_empty_iff_subset.1 hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨t₂, ht₂⟩ := hnonemp
        rcases Finset.mem_sdiff.1 ht₂ with ⟨ht₂B, ht₂H⟩
        refine ⟨t₂, ht₂B, fun i hEq => ?_⟩
        exact ht₂H (Finset.mem_filter.2 ⟨ht₂B, i, hEq.symm⟩)
      obtain ⟨t₂, ht₂, hdisj12⟩ := hexDisj
      choose π hπ0 hπ1 using fun i : Fin n => exists_perm_zero_one hn (hdisj12 i)
      let σ₀ : Ω := π
      have hcol0 : col σ₀ ⟨0, by omega⟩ = t₁ := funext hπ0
      have hcol1 : col σ₀ ⟨1, by omega⟩ = t₂ := funext hπ1
      have hX0_ge2 : 2 ≤ X σ₀ := by
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun j : Fin n => col σ₀ j ∈ Bad) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases hj with rfl | rfl
          · rw [hcol0]; exact ht₁
          · rw [hcol1]; exact ht₂
        have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        calc 2 = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card :=
              (Finset.card_pair hne01).symm
          _ ≤ X σ₀ := Finset.card_le_card hsub
      have hsum_gt : Fintype.card Ω < ∑ σ : Ω, X σ := by
        have hsplit := Finset.add_sum_erase Finset.univ X (Finset.mem_univ σ₀)
        have hrest : Fintype.card Ω - 1 ≤ ∑ σ ∈ Finset.univ.erase σ₀, X σ := by
          calc Fintype.card Ω - 1
              = (Finset.univ.erase σ₀ : Finset Ω).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            _ = ∑ _ ∈ Finset.univ.erase σ₀, 1 := by simp
            _ ≤ ∑ σ ∈ Finset.univ.erase σ₀, X σ := Finset.sum_le_sum fun σ _ => hall1 σ
        have hΩpos : 1 ≤ Fintype.card Ω := Fintype.card_pos
        omega
      have hpowpos : 0 < n ^ (n - 1) := pow_pos (by omega) _
      rw [heq] at hmoment
      have hlt_mul := Nat.mul_lt_mul_of_pos_left hsum_gt hpowpos
      omega
  obtain ⟨σ, hσ⟩ := hexZero
  refine ⟨σ, fun j => ?_⟩
  by_contra hnot
  have hmem : col σ j ∈ Bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
  have hpos : 0 < X σ := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩⟩
  omega

end CombinatorialCore

/-- Rota's Basis Conjecture holds for every finite co-paving matroid and any `n`
pairwise disjoint bases. -/
theorem result : statement := by
  classical
  intro α n M _ hcop hrank B hB hdisj
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun i => i.elim0, fun j => j.elim0⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hcard : (B 0).encard = 1 := by
      rw [(hB 0).encard_eq_eRank, hrank]; rfl
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 hcard
    refine ⟨fun _ _ => x, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      refine ⟨fun a b _ => Subsingleton.elim a b, ?_⟩
      ext y
      simp [hx]
    · intro j
      have hrange : Set.range (fun _ : Fin 1 => x) = B 0 := by
        ext y; simp [hx]
      rw [hrange]
      exact hB 0
  have hn2 : 2 ≤ n := by omega
  have hex_e : ∀ i : Fin n, ∃ f : Fin n → α, Function.Injective f ∧ Set.range f = B i := by
    intro i
    have hfin : (B i).Finite := M.ground_finite.subset (hB i).subset_ground
    have hcard : hfin.toFinset.card = n := by
      have h1 : (hfin.toFinset.card : ℕ∞) = (n : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
          (hB i).encard_eq_eRank, hrank]
      exact Nat.cast_injective h1
    let eqv : Fin n ≃ hfin.toFinset := (hfin.toFinset.equivFinOfCardEq hcard).symm
    refine ⟨fun k => (eqv k).1, ?_, ?_⟩
    · intro k₁ k₂ h
      exact eqv.injective (Subtype.ext h)
    · ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        exact (Set.Finite.mem_toFinset hfin).1 (eqv k).2
      · intro hx
        refine ⟨eqv.symm ⟨x, (Set.Finite.mem_toFinset hfin).2 hx⟩, ?_⟩
        simp
  choose e he_inj he_range using hex_e
  obtain ⟨σ, hσ⟩ := rota_copaving_ge_two hn2 hcop hrank B hB hdisj e he_inj he_range
  refine ⟨fun i j => e i (σ i j), ?_, hσ⟩
  intro i
  refine ⟨(he_inj i).comp (σ i).injective, ?_⟩
  ext x
  simp only [Set.mem_range]
  rw [← he_range i]
  simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ => ⟨σ i j, hj⟩, fun ⟨k, hk⟩ => ⟨(σ i).symm k, by simpa using hk⟩⟩

end RotaCopaving
