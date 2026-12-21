import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Publication.ChordalPairEntropy.BinaryRealization
import Publication.GraphMinorPairEntropy.Spec
import Publication.GraphMinorPairEntropy.ForbiddenMinors
import Publication.GraphMinorPairEntropy.PrismRealization
import Publication.GraphMinorPairEntropy.MinorStructure

namespace GraphMinorPairEntropy

open scoped BigOperators

/-! ### Helper lemmas: polymatroid pullback and binary realization transport -/

private lemma isRatPolymatroid_pullback {n m : Nat} (g : Fin m → Fin n)
    (hg : Function.Injective g) {h : Finset (Fin n) → ℚ}
    (hh : ChordalPairEntropy.IsRatPolymatroid h) :
    ChordalPairEntropy.IsRatPolymatroid (fun S => h (S.image g)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simpa using hh.1
  · intro S T hST
    exact hh.2.1 (S.image g) (T.image g) (Finset.image_subset_image hST)
  · intro S T
    dsimp only
    have hinter : (S ∩ T).image g = S.image g ∩ T.image g := by
      ext x
      simp only [Finset.mem_image, Finset.mem_inter]
      exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨⟨a, h1, h3⟩, ⟨a, h2, h3⟩⟩,
             fun ⟨⟨a, h1, h3⟩, ⟨b, h2, h4⟩⟩ => ⟨a, ⟨h1, hg (h3.trans h4.symm) ▸ h2⟩, h3⟩⟩
    rw [Finset.image_union, hinter]
    exact hh.2.2 (S.image g) (T.image g)

private def binRealization_mono {n : Nat} {G₁ G₂ : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {h : Finset (Fin n) → ℚ}
    (hle : ∀ u v : Fin n, G₁.Adj u v → G₂.Adj u v)
    (R : ChordalPairEntropy.BinRealization G₂ U h) :
    ChordalPairEntropy.BinRealization G₁ U h where
  N := R.N
  hN := R.hN
  D := R.D
  L := R.L
  dim_single := R.dim_single
  dim_edge := fun u hu v hv hadj => R.dim_edge u hu v hv (hle u v hadj)

private noncomputable def binRealization_lift_equiv {n m : Nat} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (e : Fin m ≃ U) {H : SimpleGraph (Fin m)}
    (hGH : ∀ i j : Fin m, G.Adj (e i).val (e j).val → H.Adj i j)
    {h : Finset (Fin n) → ℚ}
    (R : ChordalPairEntropy.BinRealization H Finset.univ (fun S => h (S.image (fun i => (e i).val)))) :
    ChordalPairEntropy.BinRealization G U h := by
  classical
  let L : Fin n → Submodule (ZMod 2) (Fin R.D → ZMod 2) :=
    fun v => if hv : v ∈ U then R.L (e.symm ⟨v, hv⟩) else ⊥
  refine
    { N := R.N
      hN := R.hN
      D := R.D
      L := L
      dim_single := fun v hv => by
        have hLv : L v = R.L (e.symm ⟨v, hv⟩) := by simp [L, hv]
        rw [hLv]
        have h1 := R.dim_single (e.symm ⟨v, hv⟩) (Finset.mem_univ _)
        simpa [Finset.image_singleton] using h1
      dim_edge := fun u hu v hv hadj => by
        have hLu : L u = R.L (e.symm ⟨u, hu⟩) := by simp [L, hu]
        have hLv : L v = R.L (e.symm ⟨v, hv⟩) := by simp [L, hv]
        rw [hLu, hLv]
        have hHadj : H.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
          hGH _ _ (by simpa using hadj)
        have h1 := R.dim_edge (e.symm ⟨u, hu⟩) (Finset.mem_univ _) (e.symm ⟨v, hv⟩) (Finset.mem_univ _) hHadj
        have himg : ({e.symm ⟨u, hu⟩, e.symm ⟨v, hv⟩} : Finset (Fin m)).image (fun i => (e i).val) = {u, v} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rwa [himg] at h1 }

private noncomputable def binRealization_of_iso {n m : Nat} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (e : Fin n ≃ Fin m)
    (he : ∀ u v : Fin n, G.Adj u v → H.Adj (e u) (e v))
    {h : Finset (Fin n) → ℚ}
    (R : ChordalPairEntropy.BinRealization H Finset.univ (fun S => h (S.image e.symm))) :
    ChordalPairEntropy.BinRealization G Finset.univ h where
  N := R.N
  hN := R.hN
  D := R.D
  L := fun v => R.L (e v)
  dim_single := fun v _ => by
    have h1 := R.dim_single (e v) (Finset.mem_univ _)
    simpa [Finset.image_singleton] using h1
  dim_edge := fun u _ v _ hadj => by
    have h1 := R.dim_edge (e u) (Finset.mem_univ _) (e v) (Finset.mem_univ _) (he u v hadj)
    have himg : ({e u, e v} : Finset (Fin m)).image e.symm = {u, v} := by
      simp [Finset.image_insert, Finset.image_singleton]
    rwa [himg] at h1

/-- Adding a single virtual edge `a - b` (`a ≠ b`) to `G`. -/
private def addEdgeGraph {n : Nat} (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.ne_of_adj h rfl
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩

/-- Helper: induced subgraph on `U` indexed by `e : Fin m ≃ U` is a minor of `G`. -/
private lemma hasMinor_induced_equiv {n m : Nat} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (e : Fin m ≃ U) :
    let H : SimpleGraph (Fin m) :=
      { Adj := fun i j => G.Adj (e i).val (e j).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
    HasMinor G H :=
  hasMinor_of_emb (fun i => (e i).val) (fun _ _ h => e.injective (Subtype.ext h))
    (fun _ _ hadj => hadj)

/-! ### Main realization theorem for all `{K₅, W₅, Prism⁺}`-minor-free graphs -/

/-- Every rational polymatroid on a `{K₅, W₅, Prism⁺}`-minor-free graph `G` admits an exact
scaled binary vector-subspace realization on all singletons and edges of `G`. -/
theorem realize_minor_free :
    ∀ (n : Nat) (G : SimpleGraph (Fin n)),
      ¬ HasMinor G K5Graph → ¬ HasMinor G W5Graph → ¬ HasMinor G PrismPlusGraph →
      ∀ {h : Finset (Fin n) → ℚ}, ChordalPairEntropy.IsRatPolymatroid h →
        Nonempty (ChordalPairEntropy.BinRealization G Finset.univ h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hK5 hW5 hPP h hh
    classical
    -- Small base cases `n ≤ 2`
    by_cases hn2 : n ≤ 2
    · exact ChordalPairEntropy.realize_card_le2 G Finset.univ hh (by simp; omega)
    -- Small base case `n = 3`: book with empty page set `P = ∅`
    by_cases hn3 : n = 3
    · have huniv : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∪ ∅ = Finset.univ := by
        ext v
        simp only [Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
        rcases hv with h0 | h0 | h0 <;> simp [Fin.ext_iff, h0]
      rw [← huniv]
      exact ChordalPairEntropy.realize_book G ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        ∅ (by simp) (by simp) (by simp) (fun _ hx => absurd hx (Finset.notMem_empty _)) hh
    -- Now `n ≥ 4`! Split on whether `G` is 3-connected.
    have hn4 : 4 ≤ n := by omega
    by_cases h3 : IsKConnected G 3
    · -- 3-connected case: apply `threeConn_structure`!
      rcases threeConn_structure n hn4 G h3 hK5 hW5 hPP with h3vc | hPrism
      · -- 3-vertex cover `{v0, v1, v2}` → book with `P = univ \ {v0, v1, v2}`!
        rcases h3vc with ⟨v0, v1, v2, h01, h02, h12, hcov⟩
        let P : Finset (Fin n) := Finset.univ \ {v0, v1, v2}
        have huniv : ({v0, v1, v2} : Finset (Fin n)) ∪ P = Finset.univ := by
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y := by
          intro x hx y hy hxy
          have hx' : x ∉ ({v0, v1, v2} : Finset (Fin n)) := (Finset.mem_sdiff.mp hx).2
          have hy' : y ∉ ({v0, v1, v2} : Finset (Fin n)) := (Finset.mem_sdiff.mp hy).2
          rcases hcov x y hxy with h1 | h2
          · exact hx' h1
          · exact hy' h2
        rw [← huniv]
        exact ChordalPairEntropy.realize_book G v0 v1 v2 h01 h02 h12 P
          (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
          (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
          (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
          hPindep hh
      · -- Triangular prism `G ≅ PrismGraph` → transport `realize_prism`!
        rcases hPrism with ⟨e, he⟩
        have hh6 : ChordalPairEntropy.IsRatPolymatroid (fun S => h (S.image e.symm)) :=
          isRatPolymatroid_pullback e.symm e.symm.injective hh
        rcases realize_prism hh6 with ⟨R6⟩
        exact ⟨binRealization_of_iso e (fun u v huv => (he u v).mp huv) R6⟩
    · -- Not 3-connected (`n ≥ 4`): find a separator `S` of minimum size `kmin ≤ 2`!
      have hex_sep : ∃ k : Nat, k ≤ 2 ∧ ∃ S : Finset (Fin n), S.card = k ∧
          ∃ u₀ w₀ : Fin n, u₀ ∉ S ∧ w₀ ∉ S ∧ w₀ ∉ compAvoid G S u₀ := by
        by_contra hno
        push Not at hno
        apply h3
        refine ⟨by omega, fun S hS u v hu hv => ?_⟩
        exact mem_compAvoid.mp (hno S.card (by omega) S rfl u v hu hv)
      let kmin : Nat := Nat.find hex_sep
      have hkmin_spec := Nat.find_spec hex_sep
      rcases hkmin_spec with ⟨hkmin_le2, S, hScard, u₀, w₀, hu₀S, hw₀S, hw₀_not⟩
      let C₁ : Finset (Fin n) := compAvoid G S u₀
      have hu₀C₁ : u₀ ∈ C₁ := self_mem_compAvoid hu₀S
      have hC₁_disj : Disjoint C₁ S := compAvoid_disjoint
      let U₁ : Finset (Fin n) := S ∪ C₁
      let U₂ : Finset (Fin n) := Finset.univ \ C₁
      have hU_union : U₁ ∪ U₂ = Finset.univ := by
        ext v
        simp only [U₁, U₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        tauto
      have hU_inter : U₁ ∩ U₂ = S := by
        ext v
        simp only [U₁, U₂, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hvS | hvC, hvNotC⟩
          · exact hvS
          · exact absurd hvC hvNotC
        · intro hvS
          exact ⟨Or.inl hvS, fun hvC => Finset.disjoint_left.mp hC₁_disj hvC hvS⟩
      have hU₁_lt : U₁.card < n := by
        have hw₀_notU₁ : w₀ ∉ U₁ := by
          simp only [U₁, Finset.mem_union, not_or]; exact ⟨hw₀S, hw₀_not⟩
        have hss : U₁ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq =>
          hw₀_notU₁ (hEq ▸ Finset.mem_univ w₀)
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
      have hU₂_lt : U₂.card < n := by
        have hu₀_notU₂ : u₀ ∉ U₂ := by simp [U₂, hu₀C₁]
        have hss : U₂ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq =>
          hu₀_notU₂ (hEq ▸ Finset.mem_univ u₀)
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
      have hnoCross : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ G.Adj u v := by
        intro u hu1 v _ hu_not2 hv_not1 hadj
        have huC : u ∈ C₁ := by
          simp only [U₂, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu_not2
          exact hu_not2
        have hvS : v ∉ S := fun h => hv_not1 (Finset.mem_union_left _ h)
        exact hv_not1 (Finset.mem_union_right _ (compAvoid_closed huC hvS hadj))
      -- Split on `kmin ≤ 1` vs `kmin = 2`!
      by_cases hk1 : kmin ≤ 1
      · -- `S.card ≤ 1`: glue induced subgraphs `G[U₁]` and `G[U₂]` directly along `S`!
        let e₁ : Fin U₁.card ≃ U₁ := (Fintype.equivFinOfCardEq (by simp)).symm
        let e₂ : Fin U₂.card ≃ U₂ := (Fintype.equivFinOfCardEq (by simp)).symm
        let H₁ : SimpleGraph (Fin U₁.card) :=
          { Adj := fun i j => G.Adj (e₁ i).val (e₁ j).val
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
        let H₂ : SimpleGraph (Fin U₂.card) :=
          { Adj := fun i j => G.Adj (e₂ i).val (e₂ j).val
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
        have hm₁ : HasMinor G H₁ := hasMinor_induced_equiv e₁
        have hm₂ : HasMinor G H₂ := hasMinor_induced_equiv e₂
        have hh₁ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₁ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₁ i).val) (fun _ _ h => e₁.injective (Subtype.ext h)) hh
        have hh₂ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₂ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₂ i).val) (fun _ _ h => e₂.injective (Subtype.ext h)) hh
        rcases ih U₁.card hU₁_lt H₁ (fun hm => hK5 (hm₁.trans hm))
          (fun hm => hW5 (hm₁.trans hm)) (fun hm => hPP (hm₁.trans hm)) hh₁ with ⟨R₁⟩
        rcases ih U₂.card hU₂_lt H₂ (fun hm => hK5 (hm₂.trans hm))
          (fun hm => hW5 (hm₂.trans hm)) (fun hm => hPP (hm₂.trans hm)) hh₂ with ⟨R₂⟩
        have hR₁ : Nonempty (ChordalPairEntropy.BinRealization G U₁ h) :=
          ⟨binRealization_lift_equiv e₁ (fun _ _ hadj => hadj) R₁⟩
        have hR₂ : Nonempty (ChordalPairEntropy.BinRealization G U₂ h) :=
          ⟨binRealization_lift_equiv e₂ (fun _ _ hadj => hadj) R₂⟩
        have hcl : ∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → G.Adj u v := by
          intro u hu v hv huv
          rw [hU_inter] at hu hv
          have hle1 : S.card ≤ 1 := by omega
          exact absurd (Finset.card_le_one.mp hle1 u hu v hv) huv
        rw [← hU_union]
        exact ChordalPairEntropy.realize_glue_le2 hR₁ hR₂ (by rw [hU_inter]; omega) hcl hnoCross
      · -- `kmin = 2`: `G` is 2-connected! Add virtual edge `a - b` on both sides via `hasMinor_add_virtual_edge`!
        have hk2 : kmin = 2 := by omega
        have h2conn : IsKConnected G 2 := by
          refine ⟨by omega, fun T hT u v hu hv => ?_⟩
          have hnoT := Nat.find_min hex_sep (show T.card < kmin by omega)
          push Not at hnoT
          exact mem_compAvoid.mp (hnoT (by omega) T rfl u v hu hv)
        have hS2 : S.card = 2 := by omega
        rcases Finset.card_eq_two.mp hS2 with ⟨a, b, hab, hSeq⟩
        have haS : a ∈ S := by rw [hSeq]; simp
        have hbS : b ∈ S := by rw [hSeq]; simp
        -- Neighbors of `a` and `b` inside `C₁ = compAvoid G S u₀`
        have ha_C₁ : ∃ x ∈ C₁, G.Adj a x :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hu₀S hw₀S hw₀_not a haS
        have hb_C₁ : ∃ y ∈ C₁, G.Adj b y :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hu₀S hw₀S hw₀_not b hbS
        -- Let `C₂ = compAvoid G S w₀` (disjoint from `U₁ = S ∪ C₁`!)
        let C₂ : Finset (Fin n) := compAvoid G S w₀
        have hu₀_notC₂ : u₀ ∉ C₂ := by
          intro huC₂
          rcases mem_compAvoid.mp huC₂ with ⟨p, hp⟩
          exact hw₀_not (mem_compAvoid.mpr ⟨p.reverse, fun z hz => by
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hp z hz⟩)
        have ha_C₂ : ∃ x ∈ C₂, G.Adj a x :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hw₀S hu₀S hu₀_notC₂ a haS
        have hb_C₂ : ∃ y ∈ C₂, G.Adj b y :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hw₀S hu₀S hu₀_notC₂ b hbS
        have hU₁C₂_disj : Disjoint U₁ C₂ := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_union.mp hz1 with hzS | hzC₁
          · exact Finset.disjoint_left.mp compAvoid_disjoint hz2 hzS
          · rcases mem_compAvoid.mp hz2 with ⟨p2, hp2⟩
            have hwalk : ∀ {x y : Fin n} (q : G.Walk x y), x ∈ C₁ → (∀ r ∈ q.support, r ∉ S) → y ∈ C₁ := by
              intro x y q
              induction q with
              | nil => intro hx _; exact hx
              | @cons x y z' hadj q' ih =>
                intro hx hq
                have hyS : y ∉ S := hq y (by simp [SimpleGraph.Walk.support_cons])
                exact ih (compAvoid_closed hx hyS hadj)
                  (fun r hr => hq r (by simp [SimpleGraph.Walk.support_cons, hr]))
            exact hw₀_not (hwalk p2.reverse hzC₁ (fun r hr => by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr; exact hp2 r hr))
        have hU₂C₁_disj : Disjoint U₂ C₁ := by
          rw [Finset.disjoint_left]; intro z hz2 hz1; exact (Finset.mem_sdiff.mp hz2).2 hz1
        -- Build `G⁺ = addEdgeGraph G hab`, and `H₁ = G⁺[U₁]`, `H₂ = G⁺[U₂]`!
        let Gplus := addEdgeGraph G hab
        let e₁ : Fin U₁.card ≃ U₁ := (Fintype.equivFinOfCardEq (by simp)).symm
        let e₂ : Fin U₂.card ≃ U₂ := (Fintype.equivFinOfCardEq (by simp)).symm
        let H₁ : SimpleGraph (Fin U₁.card) :=
          { Adj := fun i j => G.Adj (e₁ i).val (e₁ j).val ∨
              ((e₁ i).val = a ∧ (e₁ j).val = b) ∨ ((e₁ i).val = b ∧ (e₁ j).val = a)
            symm := ⟨fun _ _ h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun _ h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G.ne_of_adj h rfl
              · exact hab (h1.symm.trans h2)
              · exact hab (h2.symm.trans h1)⟩ }
        let H₂ : SimpleGraph (Fin U₂.card) :=
          { Adj := fun i j => G.Adj (e₂ i).val (e₂ j).val ∨
              ((e₂ i).val = a ∧ (e₂ j).val = b) ∨ ((e₂ i).val = b ∧ (e₂ j).val = a)
            symm := ⟨fun _ _ h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun _ h => by
              rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G.ne_of_adj h rfl
              · exact hab (h1.symm.trans h2)
              · exact hab (h2.symm.trans h1)⟩ }
        have hm₁ : HasMinor G H₁ :=
          hasMinor_add_virtual_edge hab (fun u hu v hv => compAvoid_conn hu hv) ha_C₂ hb_C₂ hU₁C₂_disj e₁
        have hm₂ : HasMinor G H₂ :=
          hasMinor_add_virtual_edge hab (fun u hu v hv => compAvoid_conn hu hv) ha_C₁ hb_C₁ hU₂C₁_disj e₂
        have hh₁ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₁ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₁ i).val) (fun _ _ h => e₁.injective (Subtype.ext h)) hh
        have hh₂ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₂ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₂ i).val) (fun _ _ h => e₂.injective (Subtype.ext h)) hh
        rcases ih U₁.card hU₁_lt H₁ (fun hm => hK5 (hm₁.trans hm))
          (fun hm => hW5 (hm₁.trans hm)) (fun hm => hPP (hm₁.trans hm)) hh₁ with ⟨R₁⟩
        rcases ih U₂.card hU₂_lt H₂ (fun hm => hK5 (hm₂.trans hm))
          (fun hm => hW5 (hm₂.trans hm)) (fun hm => hPP (hm₂.trans hm)) hh₂ with ⟨R₂⟩
        have hR₁ : Nonempty (ChordalPairEntropy.BinRealization Gplus U₁ h) :=
          ⟨binRealization_lift_equiv e₁ (fun _ _ hadj => hadj) R₁⟩
        have hR₂ : Nonempty (ChordalPairEntropy.BinRealization Gplus U₂ h) :=
          ⟨binRealization_lift_equiv e₂ (fun _ _ hadj => hadj) R₂⟩
        have hcl : ∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → Gplus.Adj u v := by
          intro u hu v hv huv
          rw [hU_inter, hSeq] at hu hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact absurd rfl huv
        have hnoCrossPlus : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ Gplus.Adj u v := by
          intro u hu1 v hv2 hu_not2 hv_not1 hadj
          rcases hadj with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnoCross u hu1 v hv2 hu_not2 hv_not1 hG
          · exact hv_not1 (Finset.mem_union_left _ hbS)
          · exact hv_not1 (Finset.mem_union_left _ haS)
        have hGlued : Nonempty (ChordalPairEntropy.BinRealization Gplus Finset.univ h) := by
          rw [← hU_union]
          exact ChordalPairEntropy.realize_glue_le2 hR₁ hR₂ (by rw [hU_inter]; omega) hcl hnoCrossPlus
        rcases hGlued with ⟨Rplus⟩
        exact ⟨binRealization_mono (fun _ _ hG => Or.inl hG) Rplus⟩

/-! ### Complete excluded-minor classification theorem (`GraphMinorPairEntropy.statement`) -/

/-- Complete excluded-minor classification of pairwise-entropy scenarios (Fritz–Chaves §8,
Question 3, closure formulation) for all finite simple graphs: for every `n : Nat` and every
simple graph `G` on `Fin n`, `P(G) = E(G)` if and only if `G` contains none of `K₅`, `W₅`, or
`Prism⁺` as a graph minor. -/
theorem result : GraphMinorPairEntropy.statement := by
  intro n G
  constructor
  · exact no_forbidden_minors_of_pairEntropyEq
  · rintro ⟨hK5, hW5, hPP⟩ f
    constructor
    · intro hf
      rcases hf with ⟨h, hh, hagree⟩
      intro ε hε
      rcases ChordalPairEntropy.exists_rat_polymatroid_approx hh (show 0 < ε / 2 by linarith) with
        ⟨q, hqpoly, hqclose⟩
      have hR := realize_minor_free n G hK5 hW5 hPP hqpoly
      have hqE := ChordalPairEntropy.realization_to_entropy_closure hR
      rcases hqE (ε / 2) (by linarith) with ⟨m, p, X, hp, happrox⟩
      refine ⟨m, p, X, hp, fun S hobs => ?_⟩
      have h1 := happrox S hobs
      have h2 := hqclose S
      rw [hagree S hobs] at h2
      rw [subsetEntropy_eq_chordal]
      have htri : |ChordalPairEntropy.subsetEntropy p X S - f S| ≤
          |ChordalPairEntropy.subsetEntropy p X S - (q S : ℝ)| + |(q S : ℝ) - f S| := abs_sub_le _ _ _
      change |ChordalPairEntropy.subsetEntropy p X S - (q S : ℝ)| < ε / 2 at h1
      linarith
    · exact pairEntropyClosure_sub_pairPolymatroid G f

end GraphMinorPairEntropy
