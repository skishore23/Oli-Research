import Publication.OddFoldedCubeUniform.Spec
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace OddFoldedCubeUniform

section InvolutionHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

private def Recoverable (N : V → Finset V) (known target : Finset V) : Prop :=
  ∀ v ∈ target, v ∈ known ∨ N v ⊆ known

private theorem recoverExtra {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S : Finset V) (v : V) (hn : N v ⊆ S) : h (insert v S) = h S := by
  obtain ⟨_, _, hmono, hsub, hrec⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
  · have hu : S ∪ insert v (N v) = insert v S := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hn]
    have hi : S ∩ insert v (N v) = N v := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hx'⟩
        · exact (hv hx).elim
        · exact hx'
      · exact fun hx => ⟨hn hx, Or.inr hx⟩
    have hs := hsub S (insert v (N v))
    rw [hu, hi, hrec] at hs
    exact le_antisymm (by linarith) (hmono _ _ (Finset.subset_insert _ _))

private theorem recoverBound {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S T : Finset V) (hr : Recoverable N S T) : h T ≤ h S := by
  have same : h (S ∪ T) = h S := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      have ht := ih (fun w hw => hr w (Finset.mem_insert_of_mem hw))
      rw [Finset.union_insert]
      obtain hs | hn := hr v (Finset.mem_insert_self v T)
      · rw [Finset.insert_eq_of_mem (Finset.mem_union_left T hs), ht]
      · rw [recoverExtra hh _ v (hn.trans (Finset.subset_union_left)), ht]
  exact (hh.2.2.1 T (S ∪ T) Finset.subset_union_right).trans_eq same

private theorem singleCost {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (S : Finset V) (v : V) : h (insert v S) ≤ h S + 1 := by
  obtain ⟨hzero, hcap, _, hsub, _⟩ := hh
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
    linarith
  · have hu : ({v} : Finset V) ∪ S = insert v S := by
      ext x
      simp
    have hi : ({v} : Finset V) ∩ S = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hv hx
    have hs := hsub {v} S
    rw [hu, hi, hzero] at hs
    linarith [hcap v]

private theorem cardBound {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h) (S : Finset V) :
    h S ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [singleCost hh S v]

private noncomputable def average (p : Equiv.Perm V) (h : Finset V → ℝ) (S : Finset V) : ℝ :=
  (h S + h (S.map p.toEmbedding)) / 2

private theorem averageValid {N : V → Finset V} {h : Finset V → ℝ} (hh : Valid N h)
    (p : Equiv.Perm V) (hp : ∀ v, (N v).map p.toEmbedding = N (p v)) :
    Valid N (average p h) := by
  obtain ⟨hzero, hcap, hmono, hsub, hrec⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [average, hzero]
  · intro v
    unfold average
    rw [Finset.map_singleton]
    change (h {v} + h {p v}) / 2 ≤ 1
    linarith [hcap v, hcap (p v)]
  · intro S T hST
    have hr : S.map p.toEmbedding ⊆ T.map p.toEmbedding := Finset.map_subset_map.mpr hST
    unfold average
    linarith [hmono S T hST, hmono _ _ hr]
  · intro S T
    unfold average
    rw [Finset.map_union, Finset.map_inter]
    linarith [hsub S T, hsub (S.map p.toEmbedding) (T.map p.toEmbedding)]
  · intro v
    unfold average
    rw [Finset.map_insert, hp]
    change (h (insert v (N v)) + h (insert (p v) (N (p v)))) / 2 = _
    rw [hrec, hrec]

omit [DecidableEq V] in
private theorem averageUniv (p : Equiv.Perm V) (h : Finset V → ℝ) :
    average p h Finset.univ = h Finset.univ := by
  unfold average
  rw [Finset.map_univ_equiv]
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem averageReflect (p : Equiv.Perm V) (pp : ∀ v, p (p v) = v)
    (h : Finset V → ℝ) (S : Finset V) : average p h (S.map p.toEmbedding) = average p h S := by
  have he : p.toEmbedding.trans p.toEmbedding = Function.Embedding.refl V := by
    ext v
    exact pp v
  unfold average
  rw [Finset.map_map, he, Finset.map_refl, add_comm]

private theorem involutionBound
    (N : V → Finset V) (p : Equiv.Perm V)
    (pp : ∀ v, p (p v) = v)
    (hp : ∀ v, (N v).map p.toEmbedding = N (p v))
    (h : Finset V → ℝ) (S T A B : Finset V)
    (hh : Valid N h)
    (ha : Recoverable N S A)
    (recoverV : Recoverable N (A ∪ B) Finset.univ)
    (hb : Recoverable N ((A ∩ B) ∪ T) (B.map p.toEmbedding)) :
    h Finset.univ ≤ (S.card : ℝ) + (T.card : ℝ) := by
  let g := average p h
  let K := A ∩ B
  have hg : Valid N g := averageValid hh p hp
  have hA : g A ≤ (S.card : ℝ) :=
    (recoverBound hg S A ha).trans (cardBound hg S)
  have hB := recoverBound hg (K ∪ T) (B.map p.toEmbedding) hb
  have hreflect : g (B.map p.toEmbedding) = g B := averageReflect p pp h B
  rw [hreflect] at hB
  have hK : 0 ≤ g (K ∩ T) := by
    have := hg.2.2.1 ∅ (K ∩ T) (Finset.empty_subset _)
    simpa only [hg.1] using this
  have hUnion := hg.2.2.2.1 K T
  have hT := cardBound hg T
  have hFull := recoverBound hg (A ∪ B) Finset.univ recoverV
  have hSub := hg.2.2.2.1 A B
  rw [← averageUniv p h]
  change g Finset.univ ≤ (S.card : ℝ) + (T.card : ℝ)
  change g (A ∪ B) + g K ≤ g A + g B at hSub
  linarith

end InvolutionHelpers

section ShadowHelpers

variable {V : Type} [DecidableEq V]

private theorem majorityIntersection
    (s : Nat) (block A B : Finset V)
    (hsize : block.card = 2 * s)
    (hA : s < (A ∩ block).card)
    (hB : s < (B ∩ block).card) :
    2 ≤ (A ∩ B).card := by
  let X := A ∩ block
  let Y := B ∩ block
  have hu : X ∪ Y ⊆ block :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hi : X ∩ Y ⊆ A ∩ B := by
    intro v hv
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
  have huCard := Finset.card_le_card hu
  have hiCard := Finset.card_le_card hi
  have balance := Finset.card_union_add_card_inter X Y
  change s < X.card at hA
  change s < Y.card at hB
  omega

private theorem shadowSeparation [Fintype V]
    (A B : Finset V) (hcard : 2 ≤ (A ∩ B).card) :
    A ≠ Finset.univ \ B ∧
    ∀ v ∈ A, ∀ w ∈ (Finset.univ \ B), A.erase v ≠ (Finset.univ \ B).erase w := by
  constructor
  · intro heq
    have hs : A ∩ B ⊆ ∅ := by
      intro x hx
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
      rw [heq] at ha
      exact ((Finset.mem_sdiff.mp ha).2 hb).elim
    have small := Finset.card_le_card hs
    rw [Finset.card_empty] at small
    omega
  · intro v _ w _ heq
    have hs : A ∩ B ⊆ {v} := by
      intro x hx
      by_cases h : x = v
      · exact Finset.mem_singleton.mpr h
      · obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
        have deleted : x ∈ A.erase v := Finset.mem_erase.mpr ⟨h, ha⟩
        rw [heq] at deleted
        exact ((Finset.mem_sdiff.mp (Finset.mem_of_mem_erase deleted)).2 hb).elim
    have small := Finset.card_le_card hs
    rw [Finset.card_singleton] at small
    omega

end ShadowHelpers

private abbrev Vert (k : Nat) := Finset (Fin (2 * k))

private def compPerm (k : Nat) : Equiv.Perm (Vert k) where
  toFun u := Finset.univ \ u
  invFun u := Finset.univ \ u
  left_inv u := by
    ext x
    simp
  right_inv u := by
    ext x
    simp

private theorem compPerm_invol (k : Nat) (u : Vert k) :
    compPerm k (compPerm k u) = u := by
  ext x
  simp [compPerm]

private theorem comp_card {k : Nat} (u : Vert k) :
    (Finset.univ \ u).card = 2 * k - u.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin]

private theorem comp_sdiff {k : Nat} (u v : Vert k) :
    (Finset.univ \ u) \ (Finset.univ \ v) = v \ u := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact and_comm

private theorem compPerm_preserves_neighbors (k : Nat) (u : Vert k) :
    (foldedCubeNeighbors k u).map (compPerm k).toEmbedding =
      foldedCubeNeighbors k (compPerm k u) := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, foldedCubeNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with h1 | rfl
    · left
      change ((Finset.univ \ u) \ (Finset.univ \ v)).card +
          ((Finset.univ \ v) \ (Finset.univ \ u)).card = 1
      rw [comp_sdiff, comp_sdiff, add_comm]
      exact h1
    · right
      rfl
  · intro hw
    refine ⟨compPerm k w, ?_, compPerm_invol k w⟩
    rcases hw with h1 | h2
    · left
      have hs1 : ((Finset.univ \ u) \ w) = (Finset.univ \ w) \ u := by
        ext x; simp [and_comm]
      have hs2 : (w \ (Finset.univ \ u)) = u \ (Finset.univ \ w) := by
        ext x; simp [and_comm]
      change (u \ (Finset.univ \ w)).card + ((Finset.univ \ w) \ u).card = 1
      rw [← hs1, ← hs2, add_comm]
      exact h1
    · right
      have h2' : w = u := by
        calc w = Finset.univ \ (Finset.univ \ u) := h2
          _ = u := compPerm_invol k u
      subst h2'
      rfl

private theorem diff_one_cases {k : Nat} {u v : Vert k}
    (h : (u \ v).card + (v \ u).card = 1) :
    (v ⊆ u ∧ u.card = v.card + 1) ∨ (u ⊆ v ∧ v.card = u.card + 1) := by
  have h1 : ((u \ v).card = 1 ∧ (v \ u).card = 0) ∨ ((u \ v).card = 0 ∧ (v \ u).card = 1) := by
    omega
  rcases h1 with ⟨huv, hvu⟩ | ⟨huv, hvu⟩
  · left
    have hsub : v ⊆ u := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hvu)
    have hcard := Finset.card_sdiff_of_subset hsub
    exact ⟨hsub, by omega⟩
  · right
    have hsub : u ⊆ v := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp huv)
    have hcard := Finset.card_sdiff_of_subset hsub
    exact ⟨hsub, by omega⟩

private theorem subset_card_succ_exists_erase {α : Type} [DecidableEq α] {u d : Finset α}
    (hsub : u ⊆ d) (hcard : d.card = u.card + 1) :
    ∃ x ∈ d, u = d.erase x := by
  have hd : (d \ u).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
  have hxd : x ∈ d ∧ x ∉ u := by
    have : x ∈ d \ u := by rw [hx]; exact Finset.mem_singleton_self x
    exact Finset.mem_sdiff.mp this
  refine ⟨x, hxd.1, ?_⟩
  ext y
  simp only [Finset.mem_erase]
  constructor
  · intro hy
    exact ⟨fun h => hxd.2 (h ▸ hy), hsub hy⟩
  · rintro ⟨hne, hyd⟩
    by_contra hyu
    have : y ∈ d \ u := Finset.mem_sdiff.mpr ⟨hyd, hyu⟩
    rw [hx, Finset.mem_singleton] at this
    exact hne this

private def block (k : Nat) : Vert k :=
  Finset.univ.filter fun i : Fin (2 * k) => i.val < 2 * (k / 2)

private theorem block_card (k : Nat) : (block k).card = 2 * (k / 2) := by
  have hle : 2 * (k / 2) ≤ 2 * k := by omega
  have hbij : (block k).card = (Finset.univ : Finset (Fin (2 * (k / 2)))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact Fin.ext (congrArg (fun x : Fin (2 * (k / 2)) => x.val) h)
    · intro b _
      refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hle⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
      · exact Fin.ext rfl
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem comp_inter_block_card {k : Nat} (u : Vert k) :
    ((Finset.univ \ u) ∩ block k).card = 2 * (k / 2) - (u ∩ block k).card := by
  have heq : (Finset.univ \ u) ∩ block k = block k \ (u ∩ block k) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right, block_card]

private def Mid (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k

private def D (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k ∧ k / 2 < (u ∩ block k).card

private def E (k : Nat) : Finset (Vert k) :=
  (D k).map (compPerm k).toEmbedding

private def Ties (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k ∧ (u ∩ block k).card = k / 2

private theorem mem_E_iff {k : Nat} (u : Vert k) :
    u ∈ E k ↔ u.card = k ∧ (u ∩ block k).card < k / 2 := by
  simp only [E, Finset.mem_map, Equiv.coe_toEmbedding, D, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨d, ⟨hdcard, hdblock⟩, rfl⟩
    change (Finset.univ \ d).card = k ∧ ((Finset.univ \ d) ∩ block k).card < k / 2
    rw [comp_card, comp_inter_block_card]
    have hle : (d ∩ block k).card ≤ 2 * (k / 2) := by
      calc (d ∩ block k).card ≤ (block k).card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 * (k / 2) := block_card k
    omega
  · rintro ⟨hucard, hublock⟩
    refine ⟨compPerm k u, ⟨?_, ?_⟩, compPerm_invol k u⟩
    · change (Finset.univ \ u).card = k
      rw [comp_card]; omega
    · change k / 2 < ((Finset.univ \ u) ∩ block k).card
      rw [comp_inter_block_card]; omega

private theorem D_disjoint_E (k : Nat) : Disjoint (D k) (E k) := by
  rw [Finset.disjoint_left]
  intro u huD huE
  have h1 := (Finset.mem_filter.mp huD).2.2
  have h2 := (mem_E_iff u).mp huE
  omega

private def Dminus (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k - 1 ∧ ∃ d ∈ D k, u ⊆ d

private def Eminus (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k - 1 ∧ ∃ e ∈ E k, u ⊆ e

private def Dplus (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u => u.card = k + 1 ∧ ∃ d ∈ D k, d ⊆ u

private theorem Dminus_disjoint_Eminus {k : Nat} (hk : 1 ≤ k) :
    Disjoint (Dminus k) (Eminus k) := by
  rw [Finset.disjoint_left]
  intro u huD huE
  obtain ⟨hucard, d, hdD, hud⟩ := (Finset.mem_filter.mp huD).2
  obtain ⟨_, e, heE, hue⟩ := (Finset.mem_filter.mp huE).2
  obtain ⟨d', hd'D, rfl⟩ := Finset.mem_map.mp heE
  have hdcard : d.card = k := (Finset.mem_filter.mp hdD).2.1
  have hd'card : d'.card = k := (Finset.mem_filter.mp hd'D).2.1
  have hdblock : k / 2 < (d ∩ block k).card := (Finset.mem_filter.mp hdD).2.2
  have hd'block : k / 2 < (d' ∩ block k).card := (Finset.mem_filter.mp hd'D).2.2
  have h2 : 2 ≤ (d ∩ d').card :=
    majorityIntersection (k / 2) (block k) d d' (block_card k) hdblock hd'block
  have hsep := (shadowSeparation d d' h2).2
  obtain ⟨x, hxd, hux⟩ := subset_card_succ_exists_erase hud (by omega)
  have hecard : (Finset.univ \ d').card = k := by rw [comp_card]; omega
  change u ⊆ Finset.univ \ d' at hue
  obtain ⟨y, hye, huy⟩ := subset_card_succ_exists_erase hue (by omega)
  exact hsep x hxd y hye (hux.symm.trans huy)

private def J (k : Nat) : Finset (Vert k) :=
  Finset.univ.filter fun u =>
    (k < u.card ∧ (u.card + k) % 2 = 0) ∨ (u.card < k ∧ (u.card + k) % 2 = 1)

private theorem J_comp_disjoint (k : Nat) :
    Disjoint (J k) ((J k).map (compPerm k).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu2
  have h1 := (Finset.mem_filter.mp hu1).2
  have h2 := (Finset.mem_filter.mp hv).2
  change (k < (Finset.univ \ v).card ∧ ((Finset.univ \ v).card + k) % 2 = 0) ∨
      ((Finset.univ \ v).card < k ∧ ((Finset.univ \ v).card + k) % 2 = 1) at h1
  rw [comp_card] at h1
  have hvle : v.card ≤ 2 * k := by
    calc v.card ≤ (Finset.univ : Vert k).card := Finset.card_le_card (Finset.subset_univ v)
      _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]
  omega

private theorem J_indep {k : Nat} {u v : Vert k}
    (hu : u ∈ J k) (hv : v ∈ J k) : v ∉ foldedCubeNeighbors k u := by
  intro hmem
  have hcond := (Finset.mem_filter.mp hmem).2
  rcases hcond with h1 | rfl
  · have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rcases diff_one_cases h1 with ⟨_, hcard⟩ | ⟨_, hcard⟩ <;> omega
  · have hvmap : compPerm k u ∈ (J k).map (compPerm k).toEmbedding :=
      Finset.mem_map.mpr ⟨u, hu, rfl⟩
    exact Finset.disjoint_left.mp (J_comp_disjoint k) hv hvmap

private def P (k : Nat) : Finset (Vert k) := D k ∪ E k ∪ Dminus k ∪ Eminus k
private def Q (k : Nat) : Finset (Vert k) := D k ∪ Dplus k ∪ Eminus k
private def A (k : Nat) : Finset (Vert k) := Finset.univ \ P k
private def B (k : Nat) : Finset (Vert k) := Finset.univ \ Q k
private def S (k : Nat) : Finset (Vert k) := Finset.univ \ (J k ∪ D k ∪ E k)
private def T (k : Nat) : Finset (Vert k) := D k

private theorem recover_A {k : Nat} (hk : 1 ≤ k) :
    Recoverable (foldedCubeNeighbors k) (S k) (A k) := by
  intro v hvA
  by_cases hvS : v ∈ S k
  · exact Or.inl hvS
  · right
    have hvnotP : v ∉ P k := (Finset.mem_sdiff.mp hvA).2
    have hvJDE : v ∈ J k ∪ D k ∪ E k := by
      by_contra h
      exact hvS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    have hvnotD : v ∉ D k := fun h => hvnotP (by simp [P, h])
    have hvnotE : v ∉ E k := fun h => hvnotP (by simp [P, h])
    have hvnotDm : v ∉ Dminus k := fun h => hvnotP (by simp [P, h])
    have hvnotEm : v ∉ Eminus k := fun h => hvnotP (by simp [P, h])
    have hvJ : v ∈ J k := by
      simp only [Finset.mem_union] at hvJDE
      rcases hvJDE with (hJ | hD) | hE
      · exact hJ
      · exact (hvnotD hD).elim
      · exact (hvnotE hE).elim
    intro w hw
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨fun hwJ => J_indep hvJ hwJ hw, ?_⟩, ?_⟩
    · intro hwD
      have hcond := (Finset.mem_filter.mp hw).2
      have hvJ' := (Finset.mem_filter.mp hvJ).2
      have hwcard : w.card = k := (Finset.mem_filter.mp hwD).2.1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨_, hcard⟩ | ⟨hsub, hcard⟩
        · omega
        · exact hvnotDm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, w, hwD, hsub⟩)
      · rw [comp_card] at hwcard
        omega
    · intro hwE
      have hcond := (Finset.mem_filter.mp hw).2
      have hvJ' := (Finset.mem_filter.mp hvJ).2
      have hwcard : w.card = k := ((mem_E_iff w).mp hwE).1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨_, hcard⟩ | ⟨hsub, hcard⟩
        · omega
        · exact hvnotEm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, w, hwE, hsub⟩)
      · rw [comp_card] at hwcard
        omega

private theorem mem_P_inter_Q {k : Nat} (hk : 1 ≤ k) {v : Vert k}
    (hvP : v ∈ P k) (hvQ : v ∈ Q k) : v ∈ D k ∨ v ∈ Eminus k := by
  simp only [P, Q, Finset.mem_union] at hvP hvQ
  rcases hvQ with (hD | hDp) | hEm
  · exact Or.inl hD
  · exfalso
    have hcard : v.card = k + 1 := (Finset.mem_filter.mp hDp).2.1
    rcases hvP with ((h1 | h2) | h3) | h4
    · have := (Finset.mem_filter.mp h1).2.1; omega
    · have := ((mem_E_iff v).mp h2).1; omega
    · have := (Finset.mem_filter.mp h3).2.1; omega
    · have := (Finset.mem_filter.mp h4).2.1; omega
  · exact Or.inr hEm

private theorem recover_univ {k : Nat} (hk : 1 ≤ k) :
    Recoverable (foldedCubeNeighbors k) (A k ∪ B k) Finset.univ := by
  intro v _
  by_cases hv : v ∈ A k ∪ B k
  · exact Or.inl hv
  · right
    have hvP : v ∈ P k := by
      by_contra h
      exact hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hvQ : v ∈ Q k := by
      by_contra h
      exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hvDEm := mem_P_inter_Q hk hvP hvQ
    intro w hw
    by_contra hwAB
    have hwP : w ∈ P k := by
      by_contra h
      exact hwAB (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hwQ : w ∈ Q k := by
      by_contra h
      exact hwAB (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    have hwDEm := mem_P_inter_Q hk hwP hwQ
    have hcond := (Finset.mem_filter.mp hw).2
    rcases hvDEm with hvD | hvEm <;> rcases hwDEm with hwD | hwEm
    · have hvc := (Finset.mem_filter.mp hvD).2.1
      have hwc := (Finset.mem_filter.mp hwD).2.1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · have hE : compPerm k v ∈ E k := Finset.mem_map.mpr ⟨v, hvD, rfl⟩
        exact Finset.disjoint_left.mp (D_disjoint_E k) hwD hE
    · have hvc := (Finset.mem_filter.mp hvD).2.1
      have hwc := (Finset.mem_filter.mp hwEm).2.1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨hsub, _⟩ | ⟨_, h⟩
        · have hwDm : w ∈ Dminus k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, v, hvD, hsub⟩
          exact Finset.disjoint_left.mp (Dminus_disjoint_Eminus hk) hwDm hwEm
        · omega
      · rw [comp_card] at hwc; omega
    · have hvc := (Finset.mem_filter.mp hvEm).2.1
      have hwc := (Finset.mem_filter.mp hwD).2.1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨hsub, _⟩
        · omega
        · have hvDm : v ∈ Dminus k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, w, hwD, hsub⟩
          exact Finset.disjoint_left.mp (Dminus_disjoint_Eminus hk) hvDm hvEm
      · rw [comp_card] at hwc; omega
    · have hvc := (Finset.mem_filter.mp hvEm).2.1
      have hwc := (Finset.mem_filter.mp hwEm).2.1
      rcases hcond with h1 | rfl
      · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [comp_card] at hwc; omega

private theorem recover_pB {k : Nat} (hk : 1 ≤ k) :
    Recoverable (foldedCubeNeighbors k) ((A k ∩ B k) ∪ T k)
      ((B k).map (compPerm k).toEmbedding) := by
  intro v hvB
  by_cases hknown : v ∈ (A k ∩ B k) ∪ T k
  · exact Or.inl hknown
  · right
    obtain ⟨u, huB, rfl⟩ := Finset.mem_map.mp hvB
    have huNotQ : u ∉ Q k := (Finset.mem_sdiff.mp huB).2
    have hvNotD : compPerm k u ∉ D k := fun h =>
      hknown (Finset.mem_union_right _ h)
    have hvNotE : compPerm k u ∉ E k := by
      intro hE
      obtain ⟨d, hdD, hdeq⟩ := Finset.mem_map.mp hE
      have huD : u ∈ D k := by
        have : u = d := by
          calc u = compPerm k (compPerm k u) := (compPerm_invol k u).symm
            _ = compPerm k (compPerm k d) := congrArg (compPerm k) hdeq.symm
            _ = d := compPerm_invol k d
        exact this ▸ hdD
      exact huNotQ (by simp [Q, huD])
    have hvNotEm : compPerm k u ∉ Eminus k := by
      intro hEm
      obtain ⟨hcard, e, heE, hsub⟩ := (Finset.mem_filter.mp hEm).2
      obtain ⟨d, hdD, rfl⟩ := Finset.mem_map.mp heE
      have huDp : u ∈ Dplus k := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, d, hdD, ?_⟩
        · change (Finset.univ \ u).card = k - 1 at hcard
          rw [comp_card] at hcard
          have hule : u.card ≤ 2 * k := by
            calc u.card ≤ (Finset.univ : Vert k).card := Finset.card_le_card (Finset.subset_univ u)
              _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]
          omega
        · intro x hxd
          by_contra hxu
          have h1 : x ∈ Finset.univ \ u := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxu⟩
          have h2 : x ∈ Finset.univ \ d := hsub h1
          exact (Finset.mem_sdiff.mp h2).2 hxd
      exact huNotQ (by simp [Q, huDp])
    have hvNotDp : compPerm k u ∉ Dplus k := by
      intro hDp
      obtain ⟨hcard, d, hdD, hsub⟩ := (Finset.mem_filter.mp hDp).2
      have huEm : u ∈ Eminus k := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, compPerm k d, Finset.mem_map.mpr ⟨d, hdD, rfl⟩, ?_⟩
        · change (Finset.univ \ u).card = k + 1 at hcard
          rw [comp_card] at hcard
          have hule : u.card ≤ 2 * k := by
            calc u.card ≤ (Finset.univ : Vert k).card := Finset.card_le_card (Finset.subset_univ u)
              _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]
          omega
        · intro x hxu
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_univ _, fun hxd => ?_⟩
          have h1 : x ∈ Finset.univ \ u := hsub hxd
          exact (Finset.mem_sdiff.mp h1).2 hxu
      exact huNotQ (by simp [Q, huEm])
    have hvDm : compPerm k u ∈ Dminus k := by
      by_contra hDm
      have hvA : compPerm k u ∈ A k := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [P, hvNotD, hvNotE, hDm, hvNotEm]
      have hvB' : compPerm k u ∈ B k := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [Q, hvNotD, hvNotDp, hvNotEm]
      exact hknown (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvA, hvB'⟩))
    have hvc : (compPerm k u).card = k - 1 := (Finset.mem_filter.mp hvDm).2.1
    intro w hw
    dsimp only [Equiv.coe_toEmbedding] at hw
    by_cases hwD : w ∈ D k
    · exact Finset.mem_union_right _ hwD
    · apply Finset.mem_union_left
      have hcond := (Finset.mem_filter.mp hw).2
      have hwNotE : w ∉ E k := by
        intro hwE
        have hwc := ((mem_E_iff w).mp hwE).1
        rcases hcond with h1 | rfl
        · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨hsub, _⟩
          · omega
          · have hvEm : compPerm k u ∈ Eminus k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, w, hwE, hsub⟩
            exact Finset.disjoint_left.mp (Dminus_disjoint_Eminus hk) hvDm hvEm
        · rw [comp_card] at hwc; omega
      have hwNotDm : w ∉ Dminus k := by
        intro hwDm
        have hwc := (Finset.mem_filter.mp hwDm).2.1
        rcases hcond with h1 | rfl
        · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · rw [comp_card] at hwc; omega
      have hwNotEm : w ∉ Eminus k := by
        intro hwEm
        have hwc := (Finset.mem_filter.mp hwEm).2.1
        rcases hcond with h1 | rfl
        · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · rw [comp_card] at hwc; omega
      have hwNotDp : w ∉ Dplus k := by
        intro hwDp
        have hwc := (Finset.mem_filter.mp hwDp).2.1
        rcases hcond with h1 | rfl
        · rcases diff_one_cases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · obtain ⟨_, d, hdD, hsub⟩ := (Finset.mem_filter.mp hwDp).2
          have hvEm : compPerm k u ∈ Eminus k := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, hvc, compPerm k d, Finset.mem_map.mpr ⟨d, hdD, rfl⟩, ?_⟩
            intro x hxv
            apply Finset.mem_sdiff.mpr
            refine ⟨Finset.mem_univ _, fun hxd => ?_⟩
            have h1 : x ∈ Finset.univ \ compPerm k u := hsub hxd
            exact (Finset.mem_sdiff.mp h1).2 hxv
          exact Finset.disjoint_left.mp (Dminus_disjoint_Eminus hk) hvDm hvEm
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ _, by simp [P, hwD, hwNotE, hwNotDm, hwNotEm]⟩
      · apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ _, by simp [Q, hwD, hwNotDp, hwNotEm]⟩

private theorem card_univ_vert (k : Nat) :
    (Finset.univ : Finset (Vert k)).card = 4 ^ k := by
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_mul]
  norm_num

private theorem card_Mid (k : Nat) : (Mid k).card = Nat.choose (2 * k) k := by
  have heq : Mid k = Finset.powersetCard k (Finset.univ : Vert k) := by
    ext u
    simp [Mid, Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem two_mul_J_add_Mid (k : Nat) :
    2 * (J k).card + (Mid k).card = 4 ^ k := by
  have hpart : Finset.univ \ Mid k = J k ∪ (J k).map (compPerm k).toEmbedding := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Mid, Finset.mem_filter,
      Finset.mem_union, J, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hne
      have hule : u.card ≤ 2 * k := by
        calc u.card ≤ (Finset.univ : Vert k).card := Finset.card_le_card (Finset.subset_univ u)
          _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]
      by_cases hlt : u.card < k
      · by_cases hp : (u.card + k) % 2 = 1
        · exact Or.inl (Or.inr ⟨hlt, hp⟩)
        · right
          refine ⟨compPerm k u, Or.inl ⟨?_, ?_⟩, compPerm_invol k u⟩
          · change k < (Finset.univ \ u).card
            rw [comp_card]; omega
          · change ((Finset.univ \ u).card + k) % 2 = 0
            rw [comp_card]; omega
      · have hgt : k < u.card := by omega
        by_cases hp : (u.card + k) % 2 = 0
        · exact Or.inl (Or.inl ⟨hgt, hp⟩)
        · right
          refine ⟨compPerm k u, Or.inr ⟨?_, ?_⟩, compPerm_invol k u⟩
          · change (Finset.univ \ u).card < k
            rw [comp_card]; omega
          · change ((Finset.univ \ u).card + k) % 2 = 1
            rw [comp_card]
            omega
    · rintro (h | ⟨v, hv, rfl⟩)
      · omega
      · change (Finset.univ \ v).card ≠ k
        rw [comp_card]
        have hvle : v.card ≤ 2 * k := by
          calc v.card ≤ (Finset.univ : Vert k).card := Finset.card_le_card (Finset.subset_univ v)
            _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]
        omega
  have hsdiff := Finset.card_sdiff_of_subset (Finset.subset_univ (Mid k))
  rw [hpart, Finset.card_union_of_disjoint (J_comp_disjoint k), Finset.card_map,
    card_univ_vert] at hsdiff
  have hle : (Mid k).card ≤ 4 ^ k := by
    calc (Mid k).card ≤ (Finset.univ : Finset (Vert k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 ^ k := card_univ_vert k
  omega

private theorem two_mul_D_add_Ties (k : Nat) :
    2 * (D k).card + (Ties k).card = (Mid k).card := by
  have hpart : Mid k = (D k ∪ E k) ∪ Ties k := by
    ext u
    simp only [Mid, D, Ties, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_E_iff]
    constructor
    · intro h
      have htri : (u ∩ block k).card < k / 2 ∨ (u ∩ block k).card = k / 2 ∨
          k / 2 < (u ∩ block k).card := by omega
      rcases htri with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inl ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (D k ∪ E k) (Ties k) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have ht := (Finset.mem_filter.mp hu2).2.2
    simp only [Finset.mem_union] at hu1
    rcases hu1 with hD | hE
    · have := (Finset.mem_filter.mp hD).2.2; omega
    · have := ((mem_E_iff u).mp hE).2; omega
  have hcard : (Mid k).card = ((D k ∪ E k) ∪ Ties k).card := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint (D_disjoint_E k)] at hcard
  have hEcard : (E k).card = (D k).card := Finset.card_map _
  omega

private theorem card_Ties (k : Nat) :
    (Ties k).card =
      Nat.choose (2 * (k / 2)) (k / 2) *
        Nat.choose (2 * k - 2 * (k / 2)) (k - k / 2) := by
  set s := k / 2
  set blk := block k
  set compBlk := (Finset.univ : Vert k) \ blk
  have hcompCard : compBlk.card = 2 * k - 2 * s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ blk), Finset.card_univ, Fintype.card_fin, block_card]
  have hbij :
      (Ties k).card =
        (Finset.powersetCard s blk ×ˢ Finset.powersetCard (k - s) compBlk).card := by
    refine Finset.card_bij (fun u _ => (u ∩ blk, u \ blk)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hucard, hublk⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hublk⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
        · dsimp only
          have hs := Finset.card_sdiff_add_card_inter u blk
          have hub : (u ∩ blk).card = s := hublk
          omega
    · intro u₁ _ u₂ _ heq
      have h1 : u₁ ∩ blk = u₂ ∩ blk := congrArg Prod.fst heq
      have h2 : u₁ \ blk = u₂ \ blk := congrArg Prod.snd heq
      ext a
      by_cases ha : a ∈ blk
      · have : a ∈ u₁ ∩ blk ↔ a ∈ u₂ ∩ blk := by rw [h1]
        simpa [ha] using this
      · have : a ∈ u₁ \ blk ↔ a ∈ u₂ \ blk := by rw [h2]
        simpa [ha] using this
    · rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hxsub, hxcard⟩ := Finset.mem_powersetCard.mp hx
      obtain ⟨hysub, hycard⟩ := Finset.mem_powersetCard.mp hy
      have hdisj : Disjoint x y := by
        rw [Finset.disjoint_left]
        intro a hax hay
        exact (Finset.mem_sdiff.mp (hysub hay)).2 (hxsub hax)
      have hinter : (x ∪ y) ∩ blk = x := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hax | hay, habl⟩
          · exact hax
          · exact ((Finset.mem_sdiff.mp (hysub hay)).2 habl).elim
        · intro hax
          exact ⟨Or.inl hax, hxsub hax⟩
      have hsdiff : (x ∪ y) \ blk = y := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hax | hay, hab⟩
          · exact (hab (hxsub hax)).elim
          · exact hay
        · intro hay
          exact ⟨Or.inr hay, (Finset.mem_sdiff.mp (hysub hay)).2⟩
      refine ⟨x ∪ y, ?_, Prod.ext hinter hsdiff⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hxcard, hycard]
        omega
      · rw [hinter, hxcard]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    block_card, hcompCard]

private theorem two_mul_S_add_T (k : Nat) :
    2 * ((S k).card + (T k).card) =
      4 ^ k +
        Nat.choose (2 * (k / 2)) (k / 2) *
          Nat.choose (2 * k - 2 * (k / 2)) (k - k / 2) := by
  have hJD : Disjoint (J k) (D k) := by
    rw [Finset.disjoint_left]
    intro u huJ huD
    have h1 := (Finset.mem_filter.mp huJ).2
    have h2 := (Finset.mem_filter.mp huD).2.1
    omega
  have hJE : Disjoint (J k) (E k) := by
    rw [Finset.disjoint_left]
    intro u huJ huE
    have h1 := (Finset.mem_filter.mp huJ).2
    have h2 := ((mem_E_iff u).mp huE).1
    omega
  have hJDE_card : (J k ∪ D k ∪ E k).card = (J k).card + (D k).card + (D k).card := by
    have h1 : Disjoint (J k ∪ D k) (E k) :=
      Finset.disjoint_union_left.mpr ⟨hJE, D_disjoint_E k⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hJD]
    have hEcard : (E k).card = (D k).card := Finset.card_map _
    omega
  have hS : (S k).card = 4 ^ k - ((J k).card + 2 * (D k).card) := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ_vert, hJDE_card]
    omega
  have hle : (J k).card + 2 * (D k).card ≤ 4 ^ k := by
    have := Finset.card_le_card (Finset.subset_univ (J k ∪ D k ∪ E k))
    rw [card_univ_vert, hJDE_card] at this
    omega
  have hT : (T k).card = (D k).card := rfl
  have h1 := two_mul_J_add_Mid k
  have h2 := two_mul_D_add_Ties k
  have h3 := card_Ties k
  omega

theorem result : statement := by
  intro k hk h hh
  have hbound : h Finset.univ ≤ ((S k).card : ℝ) + ((T k).card : ℝ) :=
    involutionBound (foldedCubeNeighbors k) (compPerm k)
      (compPerm_invol k) (compPerm_preserves_neighbors k)
      h (S k) (T k) (A k) (B k) hh
      (recover_A hk) (recover_univ hk) (recover_pB hk)
  have hcount :
      (2 * ((S k).card + (T k).card) : Nat) =
        4 ^ k +
          Nat.choose (2 * (k / 2)) (k / 2) *
            Nat.choose (2 * k - 2 * (k / 2)) (k - k / 2) :=
    two_mul_S_add_T k
  have hcast :
      2 * (((S k).card : ℝ) + ((T k).card : ℝ)) =
        ((4 ^ k +
          Nat.choose (2 * (k / 2)) (k / 2) *
            Nat.choose (2 * k - 2 * (k / 2)) (k - k / 2) : Nat) : ℝ) := by
    rw [← hcount]
    push_cast
    rfl
  linarith

end OddFoldedCubeUniform
