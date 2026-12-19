import Publication.ChordalPairEntropy.Spec
import Publication.ChordalPairEntropy.EntropyCore
import Publication.ChordalPairEntropy.OnePageCone
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace ChordalPairEntropy

open scoped BigOperators
open OnePageConeCert

private abbrev F2 := ZMod 2
private abbrev F2Plane := F2 × F2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma finrank_submodule_prod {A B : Type} [AddCommGroup A] [Module F2 A]
    [FiniteDimensional F2 A] [AddCommGroup B] [Module F2 B] [FiniteDimensional F2 B]
    (S : Submodule F2 A) (T : Submodule F2 B) :
    Module.finrank F2 ↥(S.prod T) = Module.finrank F2 S + Module.finrank F2 T := by
  let e : ↥(S.prod T) ≃ₗ[F2] (S × T) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma rays26_len : rays26.length = 23 := rfl

/-- The `b`-th binary block vector (`b : Fin 23`) from `OnePageConeCert.rays26`. -/
private def blockRay (b : Fin 23) : V12 :=
  rays26.get ⟨b.val, by rw [rays26_len]; exact b.isLt⟩

/-! ### Binary subspace realizations and basic operations -/

/-- A binary vector-subspace realization of a rational polymatroid `h` on the observed
singletons and edges inside `U ⊆ Fin n`, scaled by a positive integer `N`. -/
structure BinRealization {n : Nat} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (h : Finset (Fin n) → ℚ) where
  N : Nat
  hN : 0 < N
  D : Nat
  L : Fin n → Submodule F2 (Fin D → F2)
  dim_single : ∀ v ∈ U, (Module.finrank F2 (L v) : ℚ) = (N : ℚ) * h {v}
  dim_edge : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
    (Module.finrank F2 ↥(L u ⊔ L v) : ℚ) = (N : ℚ) * h {u, v}

/-- Transport a realization in any finite-dimensional `ZMod 2`-space `V` to `Fin D → ZMod 2`. -/
noncomputable def BinRealization.ofSpace {n : Nat} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {h : Finset (Fin n) → ℚ}
    {V : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (N : Nat) (hN : 0 < N) (L : Fin n → Submodule F2 V)
    (hs : ∀ v ∈ U, (Module.finrank F2 (L v) : ℚ) = (N : ℚ) * h {v})
    (he : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
      (Module.finrank F2 ↥(L u ⊔ L v) : ℚ) = (N : ℚ) * h {u, v}) :
    BinRealization G U h := by
  classical
  let e : V ≃ₗ[F2] (Fin (Module.finrank F2 V) → F2) :=
    (Module.finBasis F2 V).equivFun
  refine
    { N := N
      hN := hN
      D := Module.finrank F2 V
      L := fun v => (L v).map e.toLinearMap
      dim_single := fun v hv => ?_
      dim_edge := fun u hu v hv hadj => ?_ }
  · have hdim : Module.finrank F2 ((L v).map e.toLinearMap) = Module.finrank F2 (L v) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective (L v)).symm.finrank_eq
    rw [hdim]; exact hs v hv
  · rw [← Submodule.map_sup]
    have hdim : Module.finrank F2 ↥((L u ⊔ L v).map e.toLinearMap) =
        Module.finrank F2 ↥(L u ⊔ L v) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective (L u ⊔ L v)).symm.finrank_eq
    rw [hdim]; exact he u hu v hv hadj

/-- Scale a realization by any positive integer `k` via `k`-fold direct sum. -/
noncomputable def BinRealization.scale {n : Nat} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {h : Finset (Fin n) → ℚ}
    (R : BinRealization G U h) (k : Nat) (hk : 0 < k) :
    BinRealization G U h := by
  classical
  let L' : Fin n → Submodule F2 (Fin k → Fin R.D → F2) :=
    fun v => Submodule.pi Set.univ (fun _ => R.L v)
  have hpi_finrank : ∀ W : Submodule F2 (Fin R.D → F2),
      Module.finrank F2 ↥(Submodule.pi Set.univ (fun _ : Fin k => W)) =
        k * Module.finrank F2 W := by
    intro W
    let e : ↥(Submodule.pi Set.univ (fun _ : Fin k => W)) ≃ₗ[F2] (Fin k → W) :=
      { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hpi_sup : ∀ W₁ W₂ : Submodule F2 (Fin R.D → F2),
      Submodule.pi Set.univ (fun _ : Fin k => W₁) ⊔ Submodule.pi Set.univ (fun _ : Fin k => W₂) =
        Submodule.pi Set.univ (fun _ : Fin k => W₁ ⊔ W₂) := by
    intro W₁ W₂
    ext f
    simp only [Submodule.mem_sup, Submodule.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩ i
      exact ⟨a i, ha i, b i, hb i, rfl⟩
    · intro hf
      choose a ha b hb hab using hf
      exact ⟨a, ha, b, hb, funext hab⟩
  refine BinRealization.ofSpace (k * R.N) (Nat.mul_pos hk R.hN) L' ?_ ?_
  · intro v hv
    dsimp only [L']
    rw [hpi_finrank (R.L v)]
    push_cast
    rw [R.dim_single v hv]; ring
  · intro u hu v hv hadj
    dsimp only [L']
    rw [hpi_sup, hpi_finrank]
    push_cast
    rw [R.dim_edge u hu v hv hadj]; ring

/-! ### Pushout gluing along a clique separator of size `≤ 2` -/

/-- General pushout gluing: given two equal-scale realizations on `U₁` and `U₂` with no edges
crossing between `U₁ \ U₂` and `U₂ \ U₁`, and a linear equivalence between the spans of the
separator `S = U₁ ∩ U₂` matching `L₁ w` to `L₂ w` for all `w ∈ S`, glue them into a realization
on `U₁ ∪ U₂`. -/
noncomputable def glue_with_equiv {n : Nat} {G : SimpleGraph (Fin n)}
    {U₁ U₂ : Finset (Fin n)} {h : Finset (Fin n) → ℚ}
    (R₁ : BinRealization G U₁ h) (R₂ : BinRealization G U₂ h)
    (hN : R₁.N = R₂.N)
    (hnoCross : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ G.Adj u v)
    (W₁ : Submodule F2 (Fin R₁.D → F2))
    (W₂ : Submodule F2 (Fin R₂.D → F2))
    (hW₁ : ∀ w ∈ U₁ ∩ U₂, R₁.L w ≤ W₁)
    (hW₂ : ∀ w ∈ U₁ ∩ U₂, R₂.L w ≤ W₂)
    (e : W₁ ≃ₗ[F2] W₂)
    (he : ∀ w ∈ U₁ ∩ U₂, ∀ x : W₁, x.val ∈ R₁.L w ↔ (e x).val ∈ R₂.L w) :
    BinRealization G (U₁ ∪ U₂) h := by
  classical
  let V₁ := Fin R₁.D → F2
  let V₂ := Fin R₂.D → F2
  let diagMap : W₁ →ₗ[F2] (V₁ × V₂) :=
    { toFun := fun x => (x.val, -(e x).val)
      map_add' := fun x y => Prod.ext rfl (by
        change -(e (x + y)).val = -(e x).val + -(e y).val
        rw [map_add, Submodule.coe_add, neg_add])
      map_smul' := fun c x => Prod.ext rfl (by
        change -(e (c • x)).val = c • -(e x).val
        rw [map_smul, Submodule.coe_smul, smul_neg]) }
  let K : Submodule F2 (V₁ × V₂) := LinearMap.range diagMap
  let V := (V₁ × V₂) ⧸ K
  let ι₁ : V₁ →ₗ[F2] V := K.mkQ.comp (LinearMap.inl F2 V₁ V₂)
  let ι₂ : V₂ →ₗ[F2] V := K.mkQ.comp (LinearMap.inr F2 V₁ V₂)
  have hι₁_inj : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : (x, (0 : V₂)) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
    rcases LinearMap.mem_range.mp hmem with ⟨w, hw⟩
    have h1 : w.val = x := congrArg Prod.fst hw
    have h2 : -(e w).val = 0 := congrArg Prod.snd hw
    have hew : e w = 0 := Subtype.ext (neg_eq_zero.mp h2)
    have hw0 : w = 0 := e.injective (by rw [hew, map_zero])
    rw [← h1, hw0]; rfl
  have hι₂_inj : Function.Injective ι₂ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hmem : ((0 : V₁), y) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hy
    rcases LinearMap.mem_range.mp hmem with ⟨w, hw⟩
    have h1 : w.val = 0 := congrArg Prod.fst hw
    have h2 : -(e w).val = y := congrArg Prod.snd hw
    have hw0 : w = 0 := Subtype.ext h1
    rw [← h2, hw0, map_zero]; simp
  have hι_agree : ∀ w : W₁, ι₁ w.val = ι₂ (e w).val := by
    intro w
    change K.mkQ (w.val, 0) = K.mkQ (0, (e w).val)
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    refine LinearMap.mem_range.mpr ⟨w, ?_⟩
    exact Prod.ext (by simp [diagMap]) (by simp [diagMap])
  have hL_agree : ∀ w ∈ U₁ ∩ U₂, (R₁.L w).map ι₁ = (R₂.L w).map ι₂ := by
    intro w hw
    ext z
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      let xw : W₁ := ⟨x, hW₁ w hw hx⟩
      refine ⟨(e xw).val, (he w hw xw).mp hx, (hι_agree xw).symm⟩
    · rintro ⟨y, hy, rfl⟩
      let yw : W₂ := ⟨y, hW₂ w hw hy⟩
      refine ⟨(e.symm yw).val, (he w hw (e.symm yw)).mpr (by simpa using hy), ?_⟩
      have := hι_agree (e.symm yw)
      simpa using this
  let L : Fin n → Submodule F2 V := fun v =>
    if v ∈ U₁ then (R₁.L v).map ι₁ else (R₂.L v).map ι₂
  have hL1 : ∀ v ∈ U₁, L v = (R₁.L v).map ι₁ := fun v hv => by simp [L, hv]
  have hL2 : ∀ v ∈ U₂, L v = (R₂.L v).map ι₂ := by
    intro v hv
    by_cases hv1 : v ∈ U₁
    · simp only [L, hv1, ↓reduceIte]
      exact hL_agree v (Finset.mem_inter.mpr ⟨hv1, hv⟩)
    · simp [L, hv1]
  refine BinRealization.ofSpace R₁.N R₁.hN L ?_ ?_
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rw [hL1 v hv1, (Submodule.equivMapOfInjective ι₁ hι₁_inj (R₁.L v)).symm.finrank_eq]
      exact R₁.dim_single v hv1
    · rw [hL2 v hv2, (Submodule.equivMapOfInjective ι₂ hι₂_inj (R₂.L v)).symm.finrank_eq, hN]
      exact R₂.dim_single v hv2
  · intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      · rw [hL1 u hu1, hL1 v hv1, ← Submodule.map_sup,
          (Submodule.equivMapOfInjective ι₁ hι₁_inj (R₁.L u ⊔ R₁.L v)).symm.finrank_eq]
        exact R₁.dim_edge u hu1 v hv1 hadj
      · by_cases hu2 : u ∈ U₂
        · rw [hL2 u hu2, hL2 v hv2, ← Submodule.map_sup,
            (Submodule.equivMapOfInjective ι₂ hι₂_inj (R₂.L u ⊔ R₂.L v)).symm.finrank_eq, hN]
          exact R₂.dim_edge u hu2 v hv2 hadj
        · by_cases hv1 : v ∈ U₁
          · rw [hL1 u hu1, hL1 v hv1, ← Submodule.map_sup,
              (Submodule.equivMapOfInjective ι₁ hι₁_inj (R₁.L u ⊔ R₁.L v)).symm.finrank_eq]
            exact R₁.dim_edge u hu1 v hv1 hadj
          · exact absurd hadj (hnoCross u hu1 v hv2 hu2 hv1)
    · rcases Finset.mem_union.mp hv with hv1 | hv2
      · by_cases hu1 : u ∈ U₁
        · rw [hL1 u hu1, hL1 v hv1, ← Submodule.map_sup,
            (Submodule.equivMapOfInjective ι₁ hι₁_inj (R₁.L u ⊔ R₁.L v)).symm.finrank_eq]
          exact R₁.dim_edge u hu1 v hv1 hadj
        · by_cases hv2 : v ∈ U₂
          · rw [hL2 u hu2, hL2 v hv2, ← Submodule.map_sup,
              (Submodule.equivMapOfInjective ι₂ hι₂_inj (R₂.L u ⊔ R₂.L v)).symm.finrank_eq, hN]
            exact R₂.dim_edge u hu2 v hv2 hadj
          · exact absurd hadj.symm (hnoCross v hv1 u hu2 hv2 hu1)
      · rw [hL2 u hu2, hL2 v hv2, ← Submodule.map_sup,
          (Submodule.equivMapOfInjective ι₂ hι₂_inj (R₂.L u ⊔ R₂.L v)).symm.finrank_eq, hN]
        exact R₂.dim_edge u hu2 v hv2 hadj

/-- Gluing along a clique separator of size `≤ 2`. -/
theorem realize_glue_le2 {n : Nat} {G : SimpleGraph (Fin n)}
    {U₁ U₂ : Finset (Fin n)} {h : Finset (Fin n) → ℚ}
    (hR₁ : Nonempty (BinRealization G U₁ h)) (hR₂ : Nonempty (BinRealization G U₂ h))
    (hcard : (U₁ ∩ U₂).card ≤ 2)
    (hclique : ∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → G.Adj u v)
    (hnoCross : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ G.Adj u v) :
    Nonempty (BinRealization G (U₁ ∪ U₂) h) := by
  classical
  rcases hR₁ with ⟨R₁₀⟩
  rcases hR₂ with ⟨R₂₀⟩
  let R₁ := R₁₀.scale R₂₀.N R₂₀.hN
  let R₂ := R₂₀.scale R₁₀.N R₁₀.hN
  have hN : R₁.N = R₂.N := by
    simp only [R₁, R₂, BinRealization.scale, BinRealization.ofSpace]
    exact Nat.mul_comm R₂₀.N R₁₀.N
  by_cases h0 : (U₁ ∩ U₂).card = 0
  · have hemp : U₁ ∩ U₂ = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨glue_with_equiv R₁ R₂ hN hnoCross ⊥ ⊥
      (fun w hw => by simp [hemp] at hw)
      (fun w hw => by simp [hemp] at hw)
      (LinearEquiv.ofFinrankEq _ _ (by simp))
      (fun w hw => by simp [hemp] at hw)⟩
  · by_cases h1 : (U₁ ∩ U₂).card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      have ha1 : a ∈ U₁ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
      have ha2 : a ∈ U₂ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
      have hfr : Module.finrank F2 (R₁.L a) = Module.finrank F2 (R₂.L a) := by
        have hq : (Module.finrank F2 (R₁.L a) : ℚ) = (Module.finrank F2 (R₂.L a) : ℚ) := by
          rw [R₁.dim_single a ha1, R₂.dim_single a ha2, hN]
        exact_mod_cast hq
      let e : R₁.L a ≃ₗ[F2] R₂.L a := LinearEquiv.ofFinrankEq _ _ hfr
      exact ⟨glue_with_equiv R₁ R₂ hN hnoCross (R₁.L a) (R₂.L a)
        (fun w hw => by rw [ha, Finset.mem_singleton] at hw; subst hw; exact le_rfl)
        (fun w hw => by rw [ha, Finset.mem_singleton] at hw; subst hw; exact le_rfl)
        e (fun w hw x => by
          rw [ha, Finset.mem_singleton] at hw; subst hw
          simp [x.property, (e x).property])⟩
    · have h2 : (U₁ ∩ U₂).card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hS⟩
      have haS : a ∈ U₁ ∩ U₂ := by rw [hS]; simp
      have hbS : b ∈ U₁ ∩ U₂ := by rw [hS]; simp
      have ha1 : a ∈ U₁ := (Finset.mem_inter.mp haS).1
      have ha2 : a ∈ U₂ := (Finset.mem_inter.mp haS).2
      have hb1 : b ∈ U₁ := (Finset.mem_inter.mp hbS).1
      have hb2 : b ∈ U₂ := (Finset.mem_inter.mp hbS).2
      have hadj : G.Adj a b := hclique a haS b hbS hab
      set A₁ := R₁.L a; set B₁ := R₁.L b
      set A₂ := R₂.L a; set B₂ := R₂.L b
      have hfrA : Module.finrank F2 A₁ = Module.finrank F2 A₂ := by
        have : (Module.finrank F2 A₁ : ℚ) = (Module.finrank F2 A₂ : ℚ) := by
          rw [R₁.dim_single a ha1, R₂.dim_single a ha2, hN]
        exact_mod_cast this
      have hfrB : Module.finrank F2 B₁ = Module.finrank F2 B₂ := by
        have : (Module.finrank F2 B₁ : ℚ) = (Module.finrank F2 B₂ : ℚ) := by
          rw [R₁.dim_single b hb1, R₂.dim_single b hb2, hN]
        exact_mod_cast this
      have hfrAB : Module.finrank F2 ↥(A₁ ⊔ B₁) = Module.finrank F2 ↥(A₂ ⊔ B₂) := by
        have : (Module.finrank F2 ↥(A₁ ⊔ B₁) : ℚ) = (Module.finrank F2 ↥(A₂ ⊔ B₂) : ℚ) := by
          rw [R₁.dim_edge a ha1 b hb1 hadj, R₂.dim_edge a ha2 b hb2 hadj, hN]
        exact_mod_cast this
      have hfrI : Module.finrank F2 ↥(A₁ ⊓ B₁) = Module.finrank F2 ↥(A₂ ⊓ B₂) := by
        have h1' := Submodule.finrank_sup_add_finrank_inf_eq A₁ B₁
        have h2' := Submodule.finrank_sup_add_finrank_inf_eq A₂ B₂
        omega
      let I₁A : Submodule F2 A₁ := (A₁ ⊓ B₁).comap A₁.subtype
      let I₁B : Submodule F2 B₁ := (A₁ ⊓ B₁).comap B₁.subtype
      let I₂A : Submodule F2 A₂ := (A₂ ⊓ B₂).comap A₂.subtype
      let I₂B : Submodule F2 B₂ := (A₂ ⊓ B₂).comap B₂.subtype
      obtain ⟨C₁A', hC₁A'⟩ := Submodule.exists_isCompl I₁A
      obtain ⟨C₁B', hC₁B'⟩ := Submodule.exists_isCompl I₁B
      obtain ⟨C₂A', hC₂A'⟩ := Submodule.exists_isCompl I₂A
      obtain ⟨C₂B', hC₂B'⟩ := Submodule.exists_isCompl I₂B
      let C₁A : Submodule F2 (Fin R₁.D → F2) := C₁A'.map A₁.subtype
      let C₁B : Submodule F2 (Fin R₁.D → F2) := C₁B'.map B₁.subtype
      let C₂A : Submodule F2 (Fin R₂.D → F2) := C₂A'.map A₂.subtype
      let C₂B : Submodule F2 (Fin R₂.D → F2) := C₂B'.map B₂.subtype
      have split_pair : ∀ {V : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
          (A B : Submodule F2 V)
          (CA' : Submodule F2 A) (hCA' : IsCompl ((A ⊓ B).comap A.subtype) CA')
          (CB' : Submodule F2 B) (hCB' : IsCompl ((A ⊓ B).comap B.subtype) CB'),
          let CA := CA'.map A.subtype
          let CB := CB'.map B.subtype
          (Module.finrank F2 CA + Module.finrank F2 ↥(A ⊓ B) = Module.finrank F2 A) ∧
          (Module.finrank F2 CB + Module.finrank F2 ↥(A ⊓ B) = Module.finrank F2 B) ∧
          ∃ φ : (↥(A ⊓ B) × ↥CA × ↥CB) ≃ₗ[F2] ↥(A ⊔ B),
            (∀ x, (φ x).val ∈ A ↔ x.2.2 = 0) ∧
            (∀ x, (φ x).val ∈ B ↔ x.2.1 = 0) := by
        intro V _ _ _ A B CA' hCA' CB' hCB' CA CB
        have hCA_le : CA ≤ A := Submodule.map_subtype_le A CA'
        have hCB_le : CB ≤ B := Submodule.map_subtype_le B CB'
        have hIA_eq : ((A ⊓ B).comap A.subtype).map A.subtype = A ⊓ B := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left]
        have hIB_eq : ((A ⊓ B).comap B.subtype).map B.subtype = A ⊓ B := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_right]
        have hdisjA : (A ⊓ B) ⊓ CA = ⊥ := by
          dsimp only [CA]
          rw [← hIA_eq, ← Submodule.map_inf _ (Submodule.injective_subtype A),
            hCA'.disjoint.eq_bot, Submodule.map_bot]
        have hsupA : (A ⊓ B) ⊔ CA = A := by
          dsimp only [CA]
          rw [← hIA_eq, ← Submodule.map_sup, hCA'.codisjoint.eq_top, Submodule.map_top,
            Submodule.range_subtype]
        have hdisjB : (A ⊓ B) ⊓ CB = ⊥ := by
          dsimp only [CB]
          rw [← hIB_eq, ← Submodule.map_inf _ (Submodule.injective_subtype B),
            hCB'.disjoint.eq_bot, Submodule.map_bot]
        have hsupB : (A ⊓ B) ⊔ CB = B := by
          dsimp only [CB]
          rw [← hIB_eq, ← Submodule.map_sup, hCB'.codisjoint.eq_top, Submodule.map_top,
            Submodule.range_subtype]
        have hdimA : Module.finrank F2 CA + Module.finrank F2 ↥(A ⊓ B) = Module.finrank F2 A := by
          have := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) CA
          rw [hsupA, hdisjA, finrank_bot, add_zero] at this; omega
        have hdimB : Module.finrank F2 CB + Module.finrank F2 ↥(A ⊓ B) = Module.finrank F2 B := by
          have := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) CB
          rw [hsupB, hdisjB, finrank_bot, add_zero] at this; omega
        let f : (↥(A ⊓ B) × ↥CA × ↥CB) →ₗ[F2] ↥(A ⊔ B) :=
          { toFun := fun x =>
              ⟨x.1.val + x.2.1.val + x.2.2.val,
               Submodule.add_mem _
                 (Submodule.add_mem _ (Submodule.mem_sup_left x.1.property.1)
                   (Submodule.mem_sup_left (hCA_le x.2.1.property)))
                 (Submodule.mem_sup_right (hCB_le x.2.2.property))⟩
            map_add' := fun x y => by ext; simp; abel
            map_smul' := fun c x => by ext; simp [smul_add] }
        have hfinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨xi, xa, xb⟩ h0
          have hval : xi.val + xa.val + xb.val = 0 := congrArg Subtype.val h0
          have hxbA : xb.val ∈ A := by
            have h1 : xb.val = -(xi.val + xa.val) := eq_neg_of_add_eq_zero_right hval
            rw [h1]
            exact Submodule.neg_mem A (Submodule.add_mem A xi.property.1 (hCA_le xa.property))
          have hxb0 : xb.val = 0 := by
            have : xb.val ∈ (A ⊓ B) ⊓ CB := ⟨⟨hxbA, hCB_le xb.property⟩, xb.property⟩
            rwa [hdisjB, Submodule.mem_bot] at this
          have hxaI : xa.val ∈ A ⊓ B := by
            have h1 : xa.val = -xi.val := by
              rw [hxb0, add_zero] at hval; exact eq_neg_of_add_eq_zero_right hval
            rw [h1]; exact Submodule.neg_mem _ xi.property
          have hxa0 : xa.val = 0 := by
            have : xa.val ∈ (A ⊓ B) ⊓ CA := ⟨hxaI, xa.property⟩
            rwa [hdisjA, Submodule.mem_bot] at this
          have hxi0 : xi.val = 0 := by rw [hxa0, hxb0, add_zero, add_zero] at hval; exact hval
          exact Prod.ext (Subtype.ext hxi0) (Prod.ext (Subtype.ext hxa0) (Subtype.ext hxb0))
        have hfsurj : Function.Surjective f := by
          rintro ⟨z, hz⟩
          rcases Submodule.mem_sup.mp hz with ⟨za, hza, zb, hzb, rfl⟩
          rw [← hsupA] at hza
          rcases Submodule.mem_sup.mp hza with ⟨i1, hi1, ca, hca, rfl⟩
          rw [← hsupB] at hzb
          rcases Submodule.mem_sup.mp hzb with ⟨i2, hi2, cb, hcb, rfl⟩
          refine ⟨(⟨i1 + i2, Submodule.add_mem _ hi1 hi2⟩, ⟨ca, hca⟩, ⟨cb, hcb⟩), ?_⟩
          ext; simp [f]; abel
        let φ := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
        refine ⟨hdimA, hdimB, φ, ?_, ?_⟩
        · rintro ⟨xi, xa, xb⟩
          change xi.val + xa.val + xb.val ∈ A ↔ xb = 0
          constructor
          · intro hmem
            have hxbA : xb.val ∈ A := by
              have : xi.val + xa.val ∈ A := Submodule.add_mem A xi.property.1 (hCA_le xa.property)
              have hsub := Submodule.sub_mem A hmem this
              simpa using hsub
            have hxb0 : xb.val = 0 := by
              have : xb.val ∈ (A ⊓ B) ⊓ CB := ⟨⟨hxbA, hCB_le xb.property⟩, xb.property⟩
              rwa [hdisjB, Submodule.mem_bot] at this
            exact Subtype.ext hxb0
          · intro h0
            rw [h0]; simp only [ZeroMemClass.coe_zero, add_zero]
            exact Submodule.add_mem A xi.property.1 (hCA_le xa.property)
        · rintro ⟨xi, xa, xb⟩
          change xi.val + xa.val + xb.val ∈ B ↔ xa = 0
          constructor
          · intro hmem
            have hxaB : xa.val ∈ B := by
              have : xi.val + xb.val ∈ B := Submodule.add_mem B xi.property.2 (hCB_le xb.property)
              have hsub := Submodule.sub_mem B hmem this
              have heq : xi.val + xa.val + xb.val - (xi.val + xb.val) = xa.val := by abel
              rwa [heq] at hsub
            have hxa0 : xa.val = 0 := by
              have : xa.val ∈ (A ⊓ B) ⊓ CA := ⟨⟨hCA_le xa.property, hxaB⟩, xa.property⟩
              rwa [hdisjA, Submodule.mem_bot] at this
            exact Subtype.ext hxa0
          · intro h0
            rw [h0]; simp only [ZeroMemClass.coe_zero, add_zero]
            exact Submodule.add_mem B xi.property.2 (hCB_le xb.property)
      rcases split_pair A₁ B₁ C₁A' hC₁A' C₁B' hC₁B' with ⟨hdA1, hdB1, φ₁, hφ₁A, hφ₁B⟩
      rcases split_pair A₂ B₂ C₂A' hC₂A' C₂B' hC₂B' with ⟨hdA2, hdB2, φ₂, hφ₂A, hφ₂B⟩
      have hfrCA : Module.finrank F2 C₁A = Module.finrank F2 C₂A := by
        change Module.finrank F2 ↥(C₁A'.map A₁.subtype) = Module.finrank F2 ↥(C₂A'.map A₂.subtype)
        omega
      have hfrCB : Module.finrank F2 C₁B = Module.finrank F2 C₂B := by
        change Module.finrank F2 ↥(C₁B'.map B₁.subtype) = Module.finrank F2 ↥(C₂B'.map B₂.subtype)
        omega
      let eI : ↥(A₁ ⊓ B₁) ≃ₗ[F2] ↥(A₂ ⊓ B₂) := LinearEquiv.ofFinrankEq _ _ hfrI
      let eCA : ↥C₁A ≃ₗ[F2] ↥C₂A := LinearEquiv.ofFinrankEq _ _ hfrCA
      let eCB : ↥C₁B ≃ₗ[F2] ↥C₂B := LinearEquiv.ofFinrankEq _ _ hfrCB
      let eProd : (↥(A₁ ⊓ B₁) × ↥C₁A × ↥C₁B) ≃ₗ[F2] (↥(A₂ ⊓ B₂) × ↥C₂A × ↥C₂B) :=
        eI.prodCongr (eCA.prodCongr eCB)
      let e : ↥(A₁ ⊔ B₁) ≃ₗ[F2] ↥(A₂ ⊔ B₂) := φ₁.symm.trans (eProd.trans φ₂)
      refine ⟨glue_with_equiv R₁ R₂ hN hnoCross (A₁ ⊔ B₁) (A₂ ⊔ B₂)
        (fun w hw => by
          rw [hS] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact le_sup_left
          · rw [Finset.mem_singleton.mp hw']; exact le_sup_right)
        (fun w hw => by
          rw [hS] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact le_sup_left
          · rw [Finset.mem_singleton.mp hw']; exact le_sup_right)
        e (fun w hw x => ?_)⟩
      have hx : φ₁ (φ₁.symm x) = x := φ₁.apply_symm_apply x
      rw [hS] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · change x.val ∈ A₁ ↔ (φ₂ (eProd (φ₁.symm x))).val ∈ A₂
        rw [← hx, hφ₁A, hφ₂A]
        simp [eProd, eCB.map_eq_zero_iff]
      · rw [Finset.mem_singleton.mp hw']
        change x.val ∈ B₁ ↔ (φ₂ (eProd (φ₁.symm x))).val ∈ B₂
        rw [← hx, hφ₁B, hφ₂B]
        simp [eProd, eCA.map_eq_zero_iff]

/-! ### Direct realizations for small sets (`|U| ≤ 2`) and books (§5) -/

/-- Clear denominators of a finite set of nonnegative rationals. -/
private lemma clear_denoms {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∃ N : Nat, 0 < N ∧ ∀ i ∈ s, ∃ k : Nat, (k : ℚ) = (N : ℚ) * f i := by
  classical
  let N : Nat := ∏ i ∈ s, (f i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (f i).den_pos
  refine ⟨N, hN, fun i hi => ?_⟩
  have hdvd : (f i).den ∣ N := Finset.dvd_prod_of_mem (fun x => (f x).den) hi
  rcases hdvd with ⟨q, hq⟩
  have hnum_nonneg : 0 ≤ (f i).num := Rat.num_nonneg.mpr (hf i hi)
  refine ⟨q * (f i).num.toNat, ?_⟩
  have hcast : ((f i).num.toNat : ℚ) = ((f i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hmul : (N : ℚ) * f i = (q : ℚ) * (f i * ((f i).den : ℚ)) := by
    rw [hq]; push_cast; ring
  rw [hmul, Rat.mul_den_eq_num]
  push_cast
  rw [hcast]

/-- Realize any subset `U` with `U.card ≤ 2`. -/
theorem realize_card_le2 {n : Nat} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {h : Finset (Fin n) → ℚ} (hh : IsRatPolymatroid h)
    (hcard : U.card ≤ 2) :
    Nonempty (BinRealization G U h) := by
  classical
  have hnonneg : ∀ S : Finset (Fin n), 0 ≤ h S := fun S => by
    rw [← hh.1]; exact hh.2.1 ∅ S (Finset.empty_subset S)
  by_cases h0 : U.card = 0
  · have hemp : U = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨
      { N := 1, hN := Nat.one_pos, D := 0, L := fun _ => ⊥
        dim_single := fun v hv => by simp [hemp] at hv
        dim_edge := fun u hu => by simp [hemp] at hu }⟩
  · by_cases h1 : U.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      rcases clear_denoms ({a} : Finset (Fin n)) (fun v => h {v})
        (fun v _ => hnonneg {v}) with ⟨N, hN, hk⟩
      rcases hk a (Finset.mem_singleton_self a) with ⟨ka, hka⟩
      refine ⟨
        { N := N, hN := hN, D := ka, L := fun _ => ⊤
          dim_single := fun v hv => ?_
          dim_edge := fun u hu v hv hadj => ?_ }⟩
      · rw [Finset.mem_singleton.mp hv, finrank_top, Module.finrank_fin_fun]
        exact hka
      · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
        exact absurd rfl (G.ne_of_adj hadj)
    · have h2 : U.card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
      have hI_nonneg : 0 ≤ h {a} + h {b} - h {a, b} := by
        have hs := hh.2.2 {a} {b}
        have hu : ({a} : Finset (Fin n)) ∪ {b} = {a, b} := by ext w; simp
        have hm := hh.2.1 ∅ ({a} ∩ {b}) (Finset.empty_subset _)
        rw [hu] at hs; rw [hh.1] at hm; linarith
      have hA_nonneg : 0 ≤ h {a, b} - h {b} := by
        linarith [hh.2.1 {b} {a, b} (by intro w hw; simp at hw ⊢; tauto)]
      have hB_nonneg : 0 ≤ h {a, b} - h {a} := by
        linarith [hh.2.1 {a} {a, b} (by intro w hw; simp at hw ⊢; tauto)]
      let vals : Fin 3 → ℚ := ![h {a} + h {b} - h {a, b}, h {a, b} - h {b}, h {a, b} - h {a}]
      rcases clear_denoms (Finset.univ : Finset (Fin 3)) vals (fun i _ => by
        fin_cases i
        · exact hI_nonneg
        · exact hA_nonneg
        · exact hB_nonneg) with ⟨N, hN, hk⟩
      rcases hk 0 (Finset.mem_univ 0) with ⟨kI, hkI⟩
      rcases hk 1 (Finset.mem_univ 1) with ⟨kA, hkA⟩
      rcases hk 2 (Finset.mem_univ 2) with ⟨kB, hkB⟩
      simp only [vals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hkI hkA hkB
      let V := (Fin kI → F2) × (Fin kA → F2) × (Fin kB → F2)
      let LA : Submodule F2 V :=
        (⊤ : Submodule F2 (Fin kI → F2)).prod
          ((⊤ : Submodule F2 (Fin kA → F2)).prod ⊥)
      let LB : Submodule F2 V :=
        (⊤ : Submodule F2 (Fin kI → F2)).prod
          ((⊥ : Submodule F2 (Fin kA → F2)).prod ⊤)
      have hdimLA : Module.finrank F2 LA = kI + kA := by
        dsimp only [LA]
        rw [finrank_submodule_prod, finrank_submodule_prod, finrank_top, finrank_top, finrank_bot,
          Module.finrank_fin_fun, Module.finrank_fin_fun]
        omega
      have hdimLB : Module.finrank F2 LB = kI + kB := by
        dsimp only [LB]
        rw [finrank_submodule_prod, finrank_submodule_prod, finrank_top, finrank_top, finrank_bot,
          Module.finrank_fin_fun, Module.finrank_fin_fun]
        omega
      have hsup : LA ⊔ LB = ⊤ := by
        ext ⟨xi, xa, xb⟩
        simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, LA, LB]
        exact ⟨(xi, xa, 0), ⟨trivial, trivial, rfl⟩, (0, 0, xb), ⟨trivial, rfl, trivial⟩,
          Prod.ext (add_zero xi) (Prod.ext (add_zero xa) (zero_add xb))⟩
      have hdimLAB : Module.finrank F2 ↥(LA ⊔ LB) = kI + kA + kB := by
        rw [hsup, finrank_top, Module.finrank_prod, Module.finrank_prod,
          Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fin_fun]
        omega
      let L : Fin n → Submodule F2 V := fun v => if v = a then LA else LB
      refine ⟨BinRealization.ofSpace N hN L ?_ ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have hLv : L v = LA := by simp [L]
          rw [hLv, hdimLA]; push_cast; linarith
        · have hvb : v = b := Finset.mem_singleton.mp hv'
          subst hvb
          have hLv : L v = LB := by simp [L, hab.symm]
          rw [hLv, hdimLB]; push_cast; linarith
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with h_ua | hu'
        · subst h_ua
          rcases Finset.mem_insert.mp hv with h_va | hv'
          · subst h_va; exact absurd rfl (G.ne_of_adj hadj)
          · have h_vb : v = b := Finset.mem_singleton.mp hv'
            subst h_vb
            have hLu : L u = LA := by simp [L]
            have hLv : L v = LB := by simp [L, hab.symm]
            rw [hLu, hLv, hdimLAB]; push_cast; linarith
        · have h_ub : u = b := Finset.mem_singleton.mp hu'
          subst h_ub
          rcases Finset.mem_insert.mp hv with h_va | hv'
          · subst h_va
            have hLu : L u = LB := by simp [L, hab.symm]
            have hLv : L v = LA := by simp [L]
            rw [hLu, hLv, sup_comm, hdimLAB, Finset.pair_comm u v]; push_cast; linarith
          · have h_vb : v = u := Finset.mem_singleton.mp hv'
            subst h_vb; exact absurd rfl (G.ne_of_adj hadj)

/-! ### Section 5: Canonical book realization (`{v0, v1, v2} ∪ P`) via the 23 binary blocks -/

private def line10 : Submodule F2 F2Plane := LinearMap.range (LinearMap.inl F2 F2 F2)
private def line01 : Submodule F2 F2Plane := LinearMap.range (LinearMap.inr F2 F2 F2)
private def line11 : Submodule F2 F2Plane :=
  LinearMap.range ((LinearMap.inl F2 F2 F2) + (LinearMap.inr F2 F2 F2))

private lemma finrank_line10 : Module.finrank F2 line10 = 1 := by
  have hinj : Function.Injective (LinearMap.inl F2 F2 F2) := fun _ _ h => congrArg Prod.fst h
  rw [line10, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

private lemma finrank_line01 : Module.finrank F2 line01 = 1 := by
  have hinj : Function.Injective (LinearMap.inr F2 F2 F2) := fun _ _ h => congrArg Prod.snd h
  rw [line01, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

private lemma finrank_line11 : Module.finrank F2 line11 = 1 := by
  have hinj : Function.Injective ((LinearMap.inl F2 F2 F2) + (LinearMap.inr F2 F2 F2)) := by
    intro x y h
    have := congrArg Prod.fst h
    simpa using this
  rw [line11, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

private lemma sup_line10_line01 : line10 ⊔ line01 = ⊤ := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, line10, line01, LinearMap.mem_range]
  exact ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩

private lemma sup_line10_line11 : line10 ⊔ line11 = ⊤ := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, line10, line11, LinearMap.mem_range,
    LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  exact ⟨(x - y, 0), ⟨x - y, rfl⟩, (y, y), ⟨y, by ext <;> simp⟩, by ext <;> simp⟩

private lemma sup_line01_line11 : line01 ⊔ line11 = ⊤ := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, line01, line11, LinearMap.mem_range,
    LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  exact ⟨(0, y - x), ⟨y - x, rfl⟩, (x, x), ⟨x, by ext <;> simp⟩, by ext <;> simp⟩

private lemma finrank_F2Plane : Module.finrank F2 F2Plane = 2 := by
  simp [F2Plane, Module.finrank_prod]

private lemma finrank_top_F2 : Module.finrank F2 (⊤ : Submodule F2 F2) = 1 := by
  rw [finrank_top, Module.finrank_self]

private lemma finrank_bot_F2 : Module.finrank F2 (⊥ : Submodule F2 F2) = 0 :=
  finrank_bot F2 F2

private lemma finrank_top_F2Plane : Module.finrank F2 (⊤ : Submodule F2 F2Plane) = 2 := by
  rw [finrank_top, finrank_F2Plane]

private lemma finrank_bot_F2Plane : Module.finrank F2 (⊥ : Submodule F2 F2Plane) = 0 :=
  finrank_bot F2 F2Plane

private def sub1Of (t : Bool) : Submodule F2 F2 := if t then ⊤ else ⊥

private lemma finrank_sub1Of (t : Bool) :
    (Module.finrank F2 (sub1Of t) : ℚ) = if t then 1 else 0 := by
  cases t
  · change (Module.finrank F2 (⊥ : Submodule F2 F2) : ℚ) = 0
    rw [finrank_bot_F2]; rfl
  · change (Module.finrank F2 (⊤ : Submodule F2 F2) : ℚ) = 1
    rw [finrank_top_F2]; rfl

private lemma sup_sub1Of (a b : Bool) : sub1Of a ⊔ sub1Of b = sub1Of (a || b) := by
  cases a <;> cases b <;> simp [sub1Of]

private def block1Tag (b : Fin 15) (slot : Fin 4) : Bool :=
  (((b.val + 1) >>> slot.val) &&& 1) == 1

/-- The 15 one-dimensional binary blocks (`b : Fin 15`) on `F2`. -/
private def block1Sub (b : Fin 15) (slot : Fin 4) : Submodule F2 F2 :=
  sub1Of (block1Tag b slot)

private inductive PlaneTag | bot | l10 | l01 | l11 | top deriving DecidableEq

private def sub2Of : PlaneTag → Submodule F2 F2Plane
  | .bot => ⊥
  | .l10 => line10
  | .l01 => line01
  | .l11 => line11
  | .top => ⊤

private def PlaneTag.join : PlaneTag → PlaneTag → PlaneTag
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .l10, .l10 => .l10
  | .l01, .l01 => .l01
  | .l11, .l11 => .l11
  | _, _ => .top

private def PlaneTag.dimQ : PlaneTag → ℚ
  | .bot => 0
  | .top => 2
  | _ => 1

private lemma sup_sub2Of (a b : PlaneTag) : sub2Of a ⊔ sub2Of b = sub2Of (a.join b) := by
  have h0110 : line01 ⊔ line10 = ⊤ := by rw [sup_comm]; exact sup_line10_line01
  have h1110 : line11 ⊔ line10 = ⊤ := by rw [sup_comm]; exact sup_line10_line11
  have h1101 : line11 ⊔ line01 = ⊤ := by rw [sup_comm]; exact sup_line01_line11
  cases a <;> cases b <;>
    simp only [sub2Of, PlaneTag.join, top_sup_eq, sup_top_eq, bot_sup_eq, sup_bot_eq, sup_idem,
      sup_line10_line01, sup_line10_line11, sup_line01_line11, h0110, h1110, h1101]

private lemma finrank_sub2Of (a : PlaneTag) :
    (Module.finrank F2 (sub2Of a) : ℚ) = a.dimQ := by
  cases a
  · change (Module.finrank F2 (⊥ : Submodule F2 F2Plane) : ℚ) = 0
    rw [finrank_bot_F2Plane]; rfl
  · change (Module.finrank F2 line10 : ℚ) = 1
    rw [finrank_line10]; rfl
  · change (Module.finrank F2 line01 : ℚ) = 1
    rw [finrank_line01]; rfl
  · change (Module.finrank F2 line11 : ℚ) = 1
    rw [finrank_line11]; rfl
  · change (Module.finrank F2 (⊤ : Submodule F2 F2Plane) : ℚ) = 2
    rw [finrank_top_F2Plane]; rfl

private def block2Tag (b : Fin 8) (slot : Fin 4) : PlaneTag :=
  match b with
  | ⟨0, _⟩ => match slot with | 0 => .l10 | 1 => .l01 | 2 => .l11 | 3 => .bot
  | ⟨1, _⟩ => match slot with | 0 => .l10 | 1 => .l01 | 2 => .l11 | 3 => .l10
  | ⟨2, _⟩ => match slot with | 0 => .l10 | 1 => .l01 | 2 => .l11 | 3 => .l01
  | ⟨3, _⟩ => match slot with | 0 => .l10 | 1 => .l01 | 2 => .l11 | 3 => .l11
  | ⟨4, _⟩ => match slot with | 0 => .l10 | 1 => .l01 | 2 => .l11 | 3 => .top
  | ⟨5, _⟩ => match slot with | 0 => .top | 1 => .l01 | 2 => .l10 | 3 => .l11
  | ⟨6, _⟩ => match slot with | 0 => .l01 | 1 => .top | 2 => .l10 | 3 => .l11
  | ⟨7, _⟩ => match slot with | 0 => .l01 | 1 => .l10 | 2 => .top | 3 => .l11

/-- The 8 two-dimensional binary-plane blocks (`b : Fin 8`, corresponding to indices `15..22`)
on `F2Plane`. -/
private def block2Sub (b : Fin 8) (slot : Fin 4) : Submodule F2 F2Plane :=
  sub2Of (block2Tag b slot)

private lemma block1Sub_finrank (b : Fin 15) (slot : Fin 4) :
    (Module.finrank F2 (block1Sub b slot) : ℚ) =
      (blockRay (b.castAdd 8)).toQ ⟨slot.val, by omega⟩ := by
  change (Module.finrank F2 (sub1Of (block1Tag b slot)) : ℚ) = _
  rw [finrank_sub1Of]
  revert b slot
  decide

private lemma block2Sub_finrank (b : Fin 8) (slot : Fin 4) :
    (Module.finrank F2 (block2Sub b slot) : ℚ) =
      (blockRay (b.natAdd 15)).toQ ⟨slot.val, by omega⟩ := by
  change (Module.finrank F2 (sub2Of (block2Tag b slot)) : ℚ) = _
  rw [finrank_sub2Of]
  revert b slot
  decide

private lemma finrank_sub1Of_sup (a b : Bool) :
    (Module.finrank F2 ↥(sub1Of a ⊔ sub1Of b) : ℚ) = if (a || b) then 1 else 0 := by
  have h := sup_sub1Of a b
  rw [show (Module.finrank F2 ↥(sub1Of a ⊔ sub1Of b) : ℚ) =
    (Module.finrank F2 ↥(sub1Of (a || b)) : ℚ) by rw [h]]
  exact finrank_sub1Of (a || b)

private lemma finrank_sub2Of_sup (a b : PlaneTag) :
    (Module.finrank F2 ↥(sub2Of a ⊔ sub2Of b) : ℚ) = (a.join b).dimQ := by
  have h := sup_sub2Of a b
  rw [show (Module.finrank F2 ↥(sub2Of a ⊔ sub2Of b) : ℚ) =
    (Module.finrank F2 ↥(sub2Of (a.join b)) : ℚ) by rw [h]]
  exact finrank_sub2Of (a.join b)

private lemma block1Sub_pair_D (b : Fin 15) :
    (Module.finrank F2 ↥(block1Sub b 0 ⊔ block1Sub b 3) : ℚ) =
      (blockRay (b.castAdd 8)).toQ 0 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 6 ∧
    (Module.finrank F2 ↥(block1Sub b 1 ⊔ block1Sub b 3) : ℚ) =
      (blockRay (b.castAdd 8)).toQ 1 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 8 ∧
    (Module.finrank F2 ↥(block1Sub b 2 ⊔ block1Sub b 3) : ℚ) =
      (blockRay (b.castAdd 8)).toQ 2 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 9 := by
  refine ⟨?_, ?_, ?_⟩
  · change (Module.finrank F2 ↥(sub1Of (block1Tag b 0) ⊔ sub1Of (block1Tag b 3)) : ℚ) = _
    rw [finrank_sub1Of_sup]
    fin_cases b <;> (dsimp [block1Tag, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)
  · change (Module.finrank F2 ↥(sub1Of (block1Tag b 1) ⊔ sub1Of (block1Tag b 3)) : ℚ) = _
    rw [finrank_sub1Of_sup]
    fin_cases b <;> (dsimp [block1Tag, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)
  · change (Module.finrank F2 ↥(sub1Of (block1Tag b 2) ⊔ sub1Of (block1Tag b 3)) : ℚ) = _
    rw [finrank_sub1Of_sup]
    fin_cases b <;> (dsimp [block1Tag, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)

private lemma block2Sub_pair_D (b : Fin 8) :
    (Module.finrank F2 ↥(block2Sub b 0 ⊔ block2Sub b 3) : ℚ) =
      (blockRay (b.natAdd 15)).toQ 0 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 6 ∧
    (Module.finrank F2 ↥(block2Sub b 1 ⊔ block2Sub b 3) : ℚ) =
      (blockRay (b.natAdd 15)).toQ 1 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 8 ∧
    (Module.finrank F2 ↥(block2Sub b 2 ⊔ block2Sub b 3) : ℚ) =
      (blockRay (b.natAdd 15)).toQ 2 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 9 := by
  refine ⟨?_, ?_, ?_⟩
  · change (Module.finrank F2 ↥(sub2Of (block2Tag b 0) ⊔ sub2Of (block2Tag b 3)) : ℚ) = _
    rw [finrank_sub2Of_sup]
    fin_cases b <;> (dsimp [block2Tag, PlaneTag.join, PlaneTag.dimQ, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)
  · change (Module.finrank F2 ↥(sub2Of (block2Tag b 1) ⊔ sub2Of (block2Tag b 3)) : ℚ) = _
    rw [finrank_sub2Of_sup]
    fin_cases b <;> (dsimp [block2Tag, PlaneTag.join, PlaneTag.dimQ, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)
  · change (Module.finrank F2 ↥(sub2Of (block2Tag b 2) ⊔ sub2Of (block2Tag b 3)) : ℚ) = _
    rw [finrank_sub2Of_sup]
    fin_cases b <;> (dsimp [block2Tag, PlaneTag.join, PlaneTag.dimQ, blockRay, rays26, OnePageConeCert.V12.toQ]; norm_num)

/-- Helper: split `Fin m → V` into `(Fin a → V) × (Fin b → V)` when `m = a + b`. -/
private def splitFinFun {V : Type} [AddCommGroup V] [Module F2 V]
    {m a b : Nat} (h : m = a + b) :
    (Fin m → V) ≃ₗ[F2] (Fin a → V) × (Fin b → V) where
  toFun f := (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨a + j.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := if hi : i.val < a then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i => by
    by_cases hi : i.val < a
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hidx : (⟨a + (i.val - a), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  right_inv p := Prod.ext
    (funext fun i => by simp [i.isLt])
    (funext fun j => by
      have hnot : ¬ (a + j.val < a) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨a + j.val - a, by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
      rw [hidx])

/-- Helper: combine `(Fin k → F2) × (Fin k → F2)` into `Fin k → F2Plane`. -/
private def zipFinF2 (k : Nat) :
    ((Fin k → F2) × (Fin k → F2)) ≃ₗ[F2] (Fin k → F2Plane) where
  toFun p i := (p.1 i, p.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma map_splitFinFun_pi {V : Type} [AddCommGroup V] [Module F2 V]
    {m a b : Nat} (h : m = a + b) (W : Submodule F2 V) :
    (Submodule.pi Set.univ (fun _ : Fin m => W)).map (splitFinFun h).toLinearMap =
      (Submodule.pi Set.univ (fun _ : Fin a => W)).prod
        (Submodule.pi Set.univ (fun _ : Fin b => W)) := by
  ext ⟨fa, fb⟩
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨f, hf, hEq⟩
    have h1 : (splitFinFun h f).1 = fa := congrArg Prod.fst hEq
    have h2 : (splitFinFun h f).2 = fb := congrArg Prod.snd hEq
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← h1]; exact hf _
    · rw [← h2]; exact hf _
  · rintro ⟨ha, hb⟩
    refine ⟨(splitFinFun h).symm (fa, fb), fun i => ?_, (splitFinFun h).apply_symm_apply _⟩
    change (if hi : i.val < a then fa ⟨i.val, hi⟩ else fb ⟨i.val - a, by omega⟩) ∈ W
    split_ifs with hi
    · exact ha _
    · exact hb _

private abbrev BookVtri (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat) :=
  (Fin nAll3 → F2) × (Fin nP0 → F2) × (Fin nP1 → F2) × (Fin nP2 → F2) ×
  (Fin nS0 → F2) × (Fin nS1 → F2) × (Fin nS2 → F2) × (Fin nPl → F2Plane)

private abbrev BookVpriv {n : Nat} (k : Fin n → Fin 23 → Nat) :=
  ∀ E : Fin n, Fin (k E 7) → F2

private abbrev BookVbook {n : Nat} (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat)
    (k : Fin n → Fin 23 → Nat) :=
  BookVtri nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl × BookVpriv k

private abbrev BookPageSpace {n : Nat} (k : Fin n → Fin 23 → Nat) (D : Fin n) :=
  (∀ b : Fin 15, Fin (k D (b.castAdd 8)) → F2) ×
  (∀ b : Fin 8, Fin (k D (b.natAdd 15)) → F2Plane) ×
  (∀ E : {E : Fin n // E ≠ D}, Fin (k E.val 7) → F2)

private def bookTriSub0 (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat) :
    Submodule F2 (BookVtri nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl) :=
  (⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nP0 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nS0 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS1 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS2 → F2)).prod <|
  (Submodule.pi Set.univ fun _ : Fin nPl => line10)

private def bookTriSub1 (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat) :
    Submodule F2 (BookVtri nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl) :=
  (⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nP1 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS0 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nS1 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS2 → F2)).prod <|
  (Submodule.pi Set.univ fun _ : Fin nPl => line01)

private def bookTriSub2 (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat) :
    Submodule F2 (BookVtri nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl) :=
  (⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nP2 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS0 → F2)).prod <|
  (⊥ : Submodule F2 (Fin nS1 → F2)).prod <|
  (⊤ : Submodule F2 (Fin nS2 → F2)).prod <|
  (Submodule.pi Set.univ fun _ : Fin nPl => line11)

private def bookTargetSlot {n : Nat} (k : Fin n → Fin 23 → Nat) (D : Fin n) (s : Fin 4) :
    Submodule F2 (BookPageSpace k D) :=
  (Submodule.pi Set.univ fun b : Fin 15 =>
    Submodule.pi Set.univ fun _ : Fin (k D (b.castAdd 8)) => block1Sub b s).prod
  ((Submodule.pi Set.univ fun b : Fin 8 =>
    Submodule.pi Set.univ fun _ : Fin (k D (b.natAdd 15)) => block2Sub b s).prod ⊥)

private def bookPageEquiv {n : Nat} {nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat}
    {k : Fin n → Fin 23 → Nat} (D : Fin n)
    (hc : nAll3 = k D 6 + k D 14 ∧
      nPl = k D 15 + k D 16 + k D 17 + k D 18 + k D 19 ∧
      nP0 = k D 5 + k D 13 + k D 21 + k D 22 ∧
      nP1 = k D 4 + k D 12 + k D 20 + k D 22 ∧
      nP2 = k D 2 + k D 10 + k D 20 + k D 21 ∧
      nS0 = k D 0 + k D 8 ∧ nS1 = k D 1 + k D 9 ∧ nS2 = k D 3 + k D 11) :
    BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k ≃ₗ[F2] BookPageSpace k D :=
  let sAll3 := splitFinFun hc.1
  let sPl1  := splitFinFun (show nPl = k D 15 + (k D 16 + k D 17 + k D 18 + k D 19) by omega)
  let sPl2  := splitFinFun (show k D 16 + k D 17 + k D 18 + k D 19 = k D 16 + (k D 17 + k D 18 + k D 19) by omega)
  let sPl3  := splitFinFun (show k D 17 + k D 18 + k D 19 = k D 17 + (k D 18 + k D 19) by omega)
  let sPl4  := splitFinFun (show k D 18 + k D 19 = k D 18 + k D 19 by rfl)
  let sP0_1 := splitFinFun (show nP0 = k D 5 + (k D 13 + k D 21 + k D 22) by omega)
  let sP0_2 := splitFinFun (show k D 13 + k D 21 + k D 22 = k D 13 + (k D 21 + k D 22) by omega)
  let sP0_3 := splitFinFun (show k D 21 + k D 22 = k D 21 + k D 22 by rfl)
  let sP1_1 := splitFinFun (show nP1 = k D 4 + (k D 12 + k D 20 + k D 22) by omega)
  let sP1_2 := splitFinFun (show k D 12 + k D 20 + k D 22 = k D 12 + (k D 20 + k D 22) by omega)
  let sP1_3 := splitFinFun (show k D 20 + k D 22 = k D 20 + k D 22 by rfl)
  let sP2_1 := splitFinFun (show nP2 = k D 2 + (k D 10 + k D 20 + k D 21) by omega)
  let sP2_2 := splitFinFun (show k D 10 + k D 20 + k D 21 = k D 10 + (k D 20 + k D 21) by omega)
  let sP2_3 := splitFinFun (show k D 20 + k D 21 = k D 20 + k D 21 by rfl)
  let sS0   := splitFinFun hc.2.2.2.2.2.1
  let sS1   := splitFinFun hc.2.2.2.2.2.2.1
  let sS2   := splitFinFun hc.2.2.2.2.2.2.2
  let toF : BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k → BookPageSpace k D := fun v =>
    let fAll3 := v.1.1
    let fP0   := v.1.2.1
    let fP1   := v.1.2.2.1
    let fP2   := v.1.2.2.2.1
    let fS0   := v.1.2.2.2.2.1
    let fS1   := v.1.2.2.2.2.2.1
    let fS2   := v.1.2.2.2.2.2.2.1
    let fPl   := v.1.2.2.2.2.2.2.2
    let fPriv := v.2
    let B1 : ∀ b : Fin 15, Fin (k D (b.castAdd 8)) → F2 := fun b =>
      match b with
      | ⟨0, _⟩  => (sS0 fS0).1
      | ⟨1, _⟩  => (sS1 fS1).1
      | ⟨2, _⟩  => (sP2_1 fP2).1
      | ⟨3, _⟩  => (sS2 fS2).1
      | ⟨4, _⟩  => (sP1_1 fP1).1
      | ⟨5, _⟩  => (sP0_1 fP0).1
      | ⟨6, _⟩  => (sAll3 fAll3).1
      | ⟨7, _⟩  => fPriv D
      | ⟨8, _⟩  => (sS0 fS0).2
      | ⟨9, _⟩  => (sS1 fS1).2
      | ⟨10, _⟩ => (sP2_2 (sP2_1 fP2).2).1
      | ⟨11, _⟩ => (sS2 fS2).2
      | ⟨12, _⟩ => (sP1_2 (sP1_1 fP1).2).1
      | ⟨13, _⟩ => (sP0_2 (sP0_1 fP0).2).1
      | ⟨14, _⟩ => (sAll3 fAll3).2
    let B2 : ∀ b : Fin 8, Fin (k D (b.natAdd 15)) → F2Plane := fun b =>
      match b with
      | ⟨0, _⟩ => (sPl1 fPl).1
      | ⟨1, _⟩ => (sPl2 (sPl1 fPl).2).1
      | ⟨2, _⟩ => (sPl3 (sPl2 (sPl1 fPl).2).2).1
      | ⟨3, _⟩ => (sPl4 (sPl3 (sPl2 (sPl1 fPl).2).2).2).1
      | ⟨4, _⟩ => (sPl4 (sPl3 (sPl2 (sPl1 fPl).2).2).2).2
      | ⟨5, _⟩ => zipFinF2 (k D 20)
          ((sP1_3 (sP1_2 (sP1_1 fP1).2).2).1, (sP2_3 (sP2_2 (sP2_1 fP2).2).2).1)
      | ⟨6, _⟩ => zipFinF2 (k D 21)
          ((sP0_3 (sP0_2 (sP0_1 fP0).2).2).1, (sP2_3 (sP2_2 (sP2_1 fP2).2).2).2)
      | ⟨7, _⟩ => zipFinF2 (k D 22)
          ((sP0_3 (sP0_2 (sP0_1 fP0).2).2).2, (sP1_3 (sP1_2 (sP1_1 fP1).2).2).2)
    (B1, B2, fun E => fPriv E.val)
  let invF : BookPageSpace k D → BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k := fun p =>
    let B1 := p.1
    let B2 := p.2.1
    let R  := p.2.2
    let p20 := (zipFinF2 (k D 20)).symm (B2 5)
    let p21 := (zipFinF2 (k D 21)).symm (B2 6)
    let p22 := (zipFinF2 (k D 22)).symm (B2 7)
    let fAll3 := sAll3.symm (B1 6, B1 14)
    let fPl   := sPl1.symm (B2 0, sPl2.symm (B2 1, sPl3.symm (B2 2, sPl4.symm (B2 3, B2 4))))
    let fP0   := sP0_1.symm (B1 5, sP0_2.symm (B1 13, sP0_3.symm (p21.1, p22.1)))
    let fP1   := sP1_1.symm (B1 4, sP1_2.symm (B1 12, sP1_3.symm (p20.1, p22.2)))
    let fP2   := sP2_1.symm (B1 2, sP2_2.symm (B1 10, sP2_3.symm (p20.2, p21.2)))
    let fS0   := sS0.symm (B1 0, B1 8)
    let fS1   := sS1.symm (B1 1, B1 9)
    let fS2   := sS2.symm (B1 3, B1 11)
    let fPriv : BookVpriv k := fun E => if hE : E = D then hE ▸ B1 7 else R ⟨E, hE⟩
    ((fAll3, fP0, fP1, fP2, fS0, fS1, fS2, fPl), fPriv)
  { toFun := toF
    map_add' := fun x y => by
      refine Prod.ext (funext fun b => ?_) (Prod.ext (funext fun b => ?_) rfl)
      · fin_cases b <;> rfl
      · fin_cases b <;> rfl
    map_smul' := fun c x => by
      refine Prod.ext (funext fun b => ?_) (Prod.ext (funext fun b => ?_) rfl)
      · fin_cases b <;> rfl
      · fin_cases b <;> rfl
    invFun := invF
    left_inv := fun ⟨⟨fAll3, fP0, fP1, fP2, fS0, fS1, fS2, fPl⟩, fPriv⟩ => by
      have hpair : ∀ {V W₁ W₂ : Type} [AddCommGroup V] [AddCommGroup W₁] [AddCommGroup W₂]
          [Module F2 V] [Module F2 W₁] [Module F2 W₂]
          (e : V ≃ₗ[F2] W₁ × W₂) (x : V), e.symm ((e x).1, (e x).2) = x :=
        fun e x => e.symm_apply_apply x
      have hzip1 : ∀ {m : Nat} (a b : Fin m → F2),
          ((zipFinF2 m).symm (zipFinF2 m (a, b))).1 = a := fun _ _ => rfl
      have hzip2 : ∀ {m : Nat} (a b : Fin m → F2),
          ((zipFinF2 m).symm (zipFinF2 m (a, b))).2 = b := fun _ _ => rfl
      refine Prod.ext ?_ ?_
      · refine Prod.ext (sAll3.symm_apply_apply _) ?_
        refine Prod.ext (by
          dsimp only [toF, invF]
          rw [hzip1, hzip1, hpair sP0_3, hpair sP0_2, hpair sP0_1]) ?_
        refine Prod.ext (by
          dsimp only [toF, invF]
          rw [hzip1, hzip2, hpair sP1_3, hpair sP1_2, hpair sP1_1]) ?_
        refine Prod.ext (by
          dsimp only [toF, invF]
          rw [hzip2, hzip2, hpair sP2_3, hpair sP2_2, hpair sP2_1]) ?_
        refine Prod.ext (sS0.symm_apply_apply _) ?_
        refine Prod.ext (sS1.symm_apply_apply _) ?_
        refine Prod.ext (sS2.symm_apply_apply _) ?_
        dsimp only [toF, invF]
        rw [hpair sPl4, hpair sPl3, hpair sPl2, hpair sPl1]
      · funext E
        dsimp only [toF, invF]
        by_cases hE : E = D
        · subst hE; simp
        · simp [hE]
    right_inv := fun ⟨B1, B2, R⟩ => by
      refine Prod.ext (funext fun b => ?_)
        (Prod.ext (funext fun b => ?_) (funext fun ⟨E, hE⟩ => by dsimp only [toF, invF]; simp [hE]))
      · fin_cases b
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sS0.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sS1.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sP2_1.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sS2.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sP1_1.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sP0_1.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sAll3.apply_symm_apply _)
        · dsimp only [toF, invF]; simp
        · dsimp only [toF, invF]; exact congrArg Prod.snd (sS0.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.snd (sS1.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sP2_1.apply_symm_apply]; exact congrArg Prod.fst (sP2_2.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.snd (sS2.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sP1_1.apply_symm_apply]; exact congrArg Prod.fst (sP1_2.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sP0_1.apply_symm_apply]; exact congrArg Prod.fst (sP0_2.apply_symm_apply _)
        · dsimp only [toF, invF]; exact congrArg Prod.snd (sAll3.apply_symm_apply _)
      · fin_cases b
        · dsimp only [toF, invF]; exact congrArg Prod.fst (sPl1.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sPl1.apply_symm_apply]; exact congrArg Prod.fst (sPl2.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sPl1.apply_symm_apply, sPl2.apply_symm_apply]; exact congrArg Prod.fst (sPl3.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sPl1.apply_symm_apply, sPl2.apply_symm_apply, sPl3.apply_symm_apply]; exact congrArg Prod.fst (sPl4.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sPl1.apply_symm_apply, sPl2.apply_symm_apply, sPl3.apply_symm_apply]; exact congrArg Prod.snd (sPl4.apply_symm_apply _)
        · dsimp only [toF, invF]; rw [sP1_1.apply_symm_apply, sP1_2.apply_symm_apply, sP1_3.apply_symm_apply,
            sP2_1.apply_symm_apply, sP2_2.apply_symm_apply, sP2_3.apply_symm_apply]; rfl
        · dsimp only [toF, invF]; rw [sP0_1.apply_symm_apply, sP0_2.apply_symm_apply, sP0_3.apply_symm_apply,
            sP2_1.apply_symm_apply, sP2_2.apply_symm_apply, sP2_3.apply_symm_apply]; rfl
        · dsimp only [toF, invF]; rw [sP0_1.apply_symm_apply, sP0_2.apply_symm_apply, sP0_3.apply_symm_apply,
            sP1_1.apply_symm_apply, sP1_2.apply_symm_apply, sP1_3.apply_symm_apply]; rfl }

private lemma bookPageEquiv_map_tri {n : Nat} {nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat}
    {k : Fin n → Fin 23 → Nat} (D : Fin n)
    (hc : nAll3 = k D 6 + k D 14 ∧
      nPl = k D 15 + k D 16 + k D 17 + k D 18 + k D 19 ∧
      nP0 = k D 5 + k D 13 + k D 21 + k D 22 ∧
      nP1 = k D 4 + k D 12 + k D 20 + k D 22 ∧
      nP2 = k D 2 + k D 10 + k D 20 + k D 21 ∧
      nS0 = k D 0 + k D 8 ∧ nS1 = k D 1 + k D 9 ∧ nS2 = k D 3 + k D 11) :
    ((bookTriSub0 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod (⊥ : Submodule F2 (BookVpriv k))).map
      (bookPageEquiv D hc).toLinearMap = bookTargetSlot k D 0 ∧
    ((bookTriSub1 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod (⊥ : Submodule F2 (BookVpriv k))).map
      (bookPageEquiv D hc).toLinearMap = bookTargetSlot k D 1 ∧
    ((bookTriSub2 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod (⊥ : Submodule F2 (BookVpriv k))).map
      (bookPageEquiv D hc).toLinearMap = bookTargetSlot k D 2 := by
  have hmem_iff : ∀ (S : Submodule F2 (BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k))
      (T : Submodule F2 (BookPageSpace k D)),
      (∀ y, (bookPageEquiv D hc).symm y ∈ S ↔ y ∈ T) →
      S.map (bookPageEquiv D hc).toLinearMap = T := by
    intro S T hiff
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [← hiff]
      change (bookPageEquiv D hc).symm ((bookPageEquiv D hc) x) ∈ S
      rwa [LinearEquiv.symm_apply_apply]
    · intro hy; exact ⟨(bookPageEquiv D hc).symm y, (hiff y).mpr hy, LinearEquiv.apply_symm_apply _ y⟩
  have hsymm_pi : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {m a b : Nat} (heq : m = a + b)
      (W : Submodule F2 V) (u : Fin a → V) (v : Fin b → V),
      (∀ i, (splitFinFun heq).symm (u, v) i ∈ W) ↔
        (∀ i, u i ∈ W) ∧ (∀ j, v j ∈ W) := by
    intro V _ _ m a b heq W u v
    have h1 := congrArg (fun S => (u, v) ∈ S) (map_splitFinFun_pi heq W)
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ,
      forall_const] at h1
    constructor
    · intro h
      exact h1.mp ⟨(splitFinFun heq).symm (u, v), h, (splitFinFun heq).apply_symm_apply _⟩
    · intro h
      rcases h1.mpr h with ⟨x, hx, hxEq⟩
      have : x = (splitFinFun heq).symm (u, v) := by
        rw [← hxEq]; exact ((splitFinFun heq).symm_apply_apply x).symm
      rwa [← this]
  have hsymm_top : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {m a b : Nat} (heq : m = a + b)
      (u : Fin a → V) (v : Fin b → V),
      (splitFinFun heq).symm (u, v) = 0 ↔ u = 0 ∧ v = 0 := by
    intro V _ _ m a b heq u v
    rw [LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  have hmem_l10 : ∀ p : F2Plane, p ∈ line10 ↔ p.2 = 0 := by
    rintro ⟨x, y⟩; simp only [line10, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hy⟩ => hy.symm, fun hy => ⟨x, rfl, hy.symm⟩⟩
  have hmem_l01 : ∀ p : F2Plane, p ∈ line01 ↔ p.1 = 0 := by
    rintro ⟨x, y⟩; simp only [line01, LinearMap.mem_range, LinearMap.inr_apply, Prod.mk.injEq]
    exact ⟨fun ⟨_, hx, _⟩ => hx.symm, fun hx => ⟨y, hx.symm, rfl⟩⟩
  refine ⟨hmem_iff _ _ ?_, hmem_iff _ _ ?_, hmem_iff _ _ ?_⟩
  · rintro ⟨B1, B2, R⟩
    simp only [bookTriSub0, bookTargetSlot, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      Submodule.mem_pi, Set.mem_univ, forall_const, true_and, bookPageEquiv, LinearEquiv.coe_symm_mk]
    simp only [hsymm_top, hsymm_pi, funext_iff, Pi.zero_apply, zipFinF2, LinearEquiv.coe_symm_mk]
    constructor
    · rintro ⟨⟨⟨hP0_0, hP0_1, hP0_2, hP0_3⟩, ⟨hS1_0, hS1_1⟩, ⟨hS2_0, hS2_1⟩,
        hPl0, hPl1, hPl2, hPl3, hPl4⟩, hPriv0⟩
      refine ⟨fun b i => ?_, fun b i => ?_, fun E i => ?_⟩
      · fin_cases b <;> simp [block1Sub, sub1Of, block1Tag]
        · exact hS1_0 i
        · exact hS2_0 i
        · exact hP0_0 i
        · have := hPriv0 D i; simp only [↓reduceDIte] at this; exact this
        · exact hS1_1 i
        · exact hS2_1 i
        · exact hP0_1 i
      · fin_cases b <;> simp [block2Sub, sub2Of, block2Tag]
        · exact hPl0 i
        · exact hPl1 i
        · exact hPl2 i
        · exact hPl3 i
        · exact hPl4 i
        · rw [hmem_l01]; exact hP0_2 i
        · rw [hmem_l01]; exact hP0_3 i
      · have := hPriv0 E.val i; simp only [E.property, ↓reduceDIte] at this; exact this
    · rintro ⟨hB1, hB2, hR⟩
      refine ⟨⟨⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 5 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 13 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l01] using hB2 6 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l01] using hB2 7 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 1 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 9 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 3 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 11 i⟩,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 0 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 1 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 2 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 3 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 4 i⟩, fun E i => ?_⟩
      by_cases hE : E = D
      · subst hE; simp only [↓reduceDIte]; simpa [block1Sub, sub1Of, block1Tag] using hB1 7 i
      · simp only [hE, ↓reduceDIte]; exact hR ⟨E, hE⟩ i
  · rintro ⟨B1, B2, R⟩
    simp only [bookTriSub1, bookTargetSlot, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      Submodule.mem_pi, Set.mem_univ, forall_const, true_and, bookPageEquiv, LinearEquiv.coe_symm_mk]
    simp only [hsymm_top, hsymm_pi, funext_iff, Pi.zero_apply, zipFinF2, LinearEquiv.coe_symm_mk]
    constructor
    · rintro ⟨⟨⟨hP1_0, hP1_1, hP1_2, hP1_3⟩, ⟨hS0_0, hS0_1⟩, ⟨hS2_0, hS2_1⟩,
        hPl0, hPl1, hPl2, hPl3, hPl4⟩, hPriv0⟩
      refine ⟨fun b i => ?_, fun b i => ?_, fun E i => ?_⟩
      · fin_cases b <;> simp [block1Sub, sub1Of, block1Tag]
        · exact hS0_0 i
        · exact hS2_0 i
        · exact hP1_0 i
        · have := hPriv0 D i; simp only [↓reduceDIte] at this; exact this
        · exact hS0_1 i
        · exact hS2_1 i
        · exact hP1_1 i
      · fin_cases b <;> simp [block2Sub, sub2Of, block2Tag]
        · exact hPl0 i
        · exact hPl1 i
        · exact hPl2 i
        · exact hPl3 i
        · exact hPl4 i
        · rw [hmem_l01]; exact hP1_2 i
        · rw [hmem_l10]; exact hP1_3 i
      · have := hPriv0 E.val i; simp only [E.property, ↓reduceDIte] at this; exact this
    · rintro ⟨hB1, hB2, hR⟩
      refine ⟨⟨⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 4 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 12 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l01] using hB2 5 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l10] using hB2 7 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 0 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 8 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 3 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 11 i⟩,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 0 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 1 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 2 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 3 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 4 i⟩, fun E i => ?_⟩
      by_cases hE : E = D
      · subst hE; simp only [↓reduceDIte]; simpa [block1Sub, sub1Of, block1Tag] using hB1 7 i
      · simp only [hE, ↓reduceDIte]; exact hR ⟨E, hE⟩ i
  · rintro ⟨B1, B2, R⟩
    simp only [bookTriSub2, bookTargetSlot, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      Submodule.mem_pi, Set.mem_univ, forall_const, true_and, bookPageEquiv, LinearEquiv.coe_symm_mk]
    simp only [hsymm_top, hsymm_pi, funext_iff, Pi.zero_apply, zipFinF2, LinearEquiv.coe_symm_mk]
    constructor
    · rintro ⟨⟨⟨hP2_0, hP2_1, hP2_2, hP2_3⟩, ⟨hS0_0, hS0_1⟩, ⟨hS1_0, hS1_1⟩,
        hPl0, hPl1, hPl2, hPl3, hPl4⟩, hPriv0⟩
      refine ⟨fun b i => ?_, fun b i => ?_, fun E i => ?_⟩
      · fin_cases b <;> simp [block1Sub, sub1Of, block1Tag]
        · exact hS0_0 i
        · exact hS1_0 i
        · exact hP2_0 i
        · have := hPriv0 D i; simp only [↓reduceDIte] at this; exact this
        · exact hS0_1 i
        · exact hS1_1 i
        · exact hP2_1 i
      · fin_cases b <;> simp [block2Sub, sub2Of, block2Tag]
        · exact hPl0 i
        · exact hPl1 i
        · exact hPl2 i
        · exact hPl3 i
        · exact hPl4 i
        · rw [hmem_l10]; exact hP2_2 i
        · rw [hmem_l10]; exact hP2_3 i
      · have := hPriv0 E.val i; simp only [E.property, ↓reduceDIte] at this; exact this
    · rintro ⟨hB1, hB2, hR⟩
      refine ⟨⟨⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 2 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 10 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l10] using hB2 5 i,
          fun i => by simpa [block2Sub, sub2Of, block2Tag, hmem_l10] using hB2 6 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 0 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 8 i⟩,
        ⟨fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 1 i,
          fun i => by simpa [block1Sub, sub1Of, block1Tag] using hB1 9 i⟩,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 0 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 1 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 2 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 3 i,
        fun i => by simpa [block2Sub, sub2Of, block2Tag] using hB2 4 i⟩, fun E i => ?_⟩
      by_cases hE : E = D
      · subst hE; simp only [↓reduceDIte]; simpa [block1Sub, sub1Of, block1Tag] using hB1 7 i
      · simp only [hE, ↓reduceDIte]; exact hR ⟨E, hE⟩ i

private lemma bookTri_finranks {n : Nat} (nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl : Nat)
    (k : Fin n → Fin 23 → Nat) :
    let L0 : Submodule F2 (BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k) :=
      (bookTriSub0 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod ⊥
    let L1 : Submodule F2 (BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k) :=
      (bookTriSub1 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod ⊥
    let L2 : Submodule F2 (BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k) :=
      (bookTriSub2 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl).prod ⊥
    Module.finrank F2 L0 = nAll3 + nP1 + nP2 + nS0 + nPl ∧
    Module.finrank F2 L1 = nAll3 + nP0 + nP2 + nS1 + nPl ∧
    Module.finrank F2 L2 = nAll3 + nP0 + nP1 + nS2 + nPl ∧
    Module.finrank F2 ↥(L0 ⊔ L1) = nAll3 + nP0 + nP1 + nP2 + nS0 + nS1 + 2 * nPl ∧
    Module.finrank F2 ↥(L0 ⊔ L2) = nAll3 + nP0 + nP1 + nP2 + nS0 + nS2 + 2 * nPl ∧
    Module.finrank F2 ↥(L1 ⊔ L2) = nAll3 + nP0 + nP1 + nP2 + nS1 + nS2 + 2 * nPl := by
  intro L0 L1 L2
  have hfin_pi_line : ∀ (m : Nat) (W : Submodule F2 F2Plane),
      Module.finrank F2 ↥(Submodule.pi Set.univ (fun _ : Fin m => W)) =
        m * Module.finrank F2 W := by
    intro m W
    let e : ↥(Submodule.pi Set.univ (fun _ : Fin m => W)) ≃ₗ[F2] (Fin m → W) :=
      { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsup_pi_line : ∀ (m : Nat) (W₁ W₂ : Submodule F2 F2Plane),
      Submodule.pi Set.univ (fun _ : Fin m => W₁) ⊔ Submodule.pi Set.univ (fun _ : Fin m => W₂) =
        Submodule.pi Set.univ (fun _ : Fin m => W₁ ⊔ W₂) := by
    intro m W₁ W₂
    ext f
    simp only [Submodule.mem_sup, Submodule.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩ i; exact ⟨a i, ha i, b i, hb i, rfl⟩
    · intro hf
      choose a ha b hb hab using fun i => hf i
      exact ⟨a, ha, b, hb, funext hab⟩
  have hprod_sup : ∀ {A B : Type} [AddCommGroup A] [Module F2 A] [AddCommGroup B] [Module F2 B]
      (S1 S2 : Submodule F2 A) (T1 T2 : Submodule F2 B),
      S1.prod T1 ⊔ S2.prod T2 = (S1 ⊔ S2).prod (T1 ⊔ T2) := by
    intro A B _ _ _ _ S1 S2 T1 T2
    ext ⟨a, b⟩
    simp only [Submodule.mem_sup, Submodule.mem_prod]
    constructor
    · rintro ⟨⟨a1, b1⟩, ⟨ha1, hb1⟩, ⟨a2, b2⟩, ⟨ha2, hb2⟩, hEq⟩
      exact ⟨⟨a1, ha1, a2, ha2, congrArg Prod.fst hEq⟩, ⟨b1, hb1, b2, hb2, congrArg Prod.snd hEq⟩⟩
    · rintro ⟨⟨a1, ha1, a2, ha2, rfl⟩, ⟨b1, hb1, b2, hb2, rfl⟩⟩
      exact ⟨(a1, b1), ⟨ha1, hb1⟩, (a2, b2), ⟨ha2, hb2⟩, rfl⟩
  have hfeq : ∀ {S T : Submodule F2 (BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k)}, S = T →
      Module.finrank F2 S = Module.finrank F2 T := fun h => by subst h; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : L0 = ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => line10)).prod (⊥ : Submodule F2 (BookVpriv k)) := rfl
    rw [hfeq h0]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_line10]; omega
  · have h1 : L1 = ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => line01)).prod (⊥ : Submodule F2 (BookVpriv k)) := rfl
    rw [hfeq h1]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_line01]; omega
  · have h2 : L2 = ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => line11)).prod (⊥ : Submodule F2 (BookVpriv k)) := rfl
    rw [hfeq h2]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_line11]; omega
  · have hsup : L0 ⊔ L1 =
        ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => (⊤ : Submodule F2 F2Plane))).prod
        (⊥ : Submodule F2 (BookVpriv k)) := by
      simp only [L0, L1, bookTriSub0, bookTriSub1, hprod_sup, sup_top_eq, sup_bot_eq,
        hsup_pi_line, sup_line10_line01]
    rw [hfeq hsup]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_F2Plane]; omega
  · have hsup : L0 ⊔ L2 =
        ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => (⊤ : Submodule F2 F2Plane))).prod
        (⊥ : Submodule F2 (BookVpriv k)) := by
      simp only [L0, L2, bookTriSub0, bookTriSub2, hprod_sup, sup_top_eq, sup_bot_eq,
        hsup_pi_line, sup_line10_line11]
    rw [hfeq hsup]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_F2Plane]; omega
  · have hsup : L1 ⊔ L2 =
        ((⊤ : Submodule F2 (Fin nAll3 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nP2 → F2)).prod <|
        (⊥ : Submodule F2 (Fin nS0 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS1 → F2)).prod <|
        (⊤ : Submodule F2 (Fin nS2 → F2)).prod <|
        (Submodule.pi Set.univ fun _ : Fin nPl => (⊤ : Submodule F2 F2Plane))).prod
        (⊥ : Submodule F2 (BookVpriv k)) := by
      simp only [L1, L2, bookTriSub1, bookTriSub2, hprod_sup, sup_top_eq, sup_bot_eq,
        hsup_pi_line, sup_line01_line11]
    rw [hfeq hsup]; simp only [finrank_submodule_prod, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hfin_pi_line, finrank_F2Plane]; omega

private lemma bookTargetSlot_finrank {n : Nat} (k : Fin n → Fin 23 → Nat) (D : Fin n) (s : Fin 4) :
    Module.finrank F2 (bookTargetSlot k D s) =
      (∑ b : Fin 15, k D (b.castAdd 8) * Module.finrank F2 (block1Sub b s)) +
      (∑ b : Fin 8, k D (b.natAdd 15) * Module.finrank F2 (block2Sub b s)) := by
  have hfeq : ∀ {S T : Submodule F2 (BookPageSpace k D)}, S = T →
      Module.finrank F2 S = Module.finrank F2 T := fun h => by subst h; rfl
  have hsp : bookTargetSlot k D s =
      (Submodule.pi Set.univ fun b : Fin 15 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.castAdd 8)) => block1Sub b s).prod
      ((Submodule.pi Set.univ fun b : Fin 8 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.natAdd 15)) => block2Sub b s).prod ⊥) := rfl
  rw [hfeq hsp, finrank_submodule_prod, finrank_submodule_prod, finrank_bot, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · let e1 : ↥(Submodule.pi Set.univ fun b : Fin 15 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.castAdd 8)) => block1Sub b s) ≃ₗ[F2]
        (∀ b : Fin 15, Fin (k D (b.castAdd 8)) → block1Sub b s) :=
      { toFun := fun x b i => ⟨x.val b i, x.property b (Set.mem_univ b) i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun b i => (f b i).val, fun b _ i _ => (f b i).property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [e1.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · let e2 : ↥(Submodule.pi Set.univ fun b : Fin 8 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.natAdd 15)) => block2Sub b s) ≃ₗ[F2]
        (∀ b : Fin 8, Fin (k D (b.natAdd 15)) → block2Sub b s) :=
      { toFun := fun x b i => ⟨x.val b i, x.property b (Set.mem_univ b) i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun b i => (f b i).val, fun b _ i _ => (f b i).property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [e2.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma bookTargetSlot_sup_finrank {n : Nat} (k : Fin n → Fin 23 → Nat) (D : Fin n)
    (s₁ s₂ : Fin 4) :
    Module.finrank F2 ↥(bookTargetSlot k D s₁ ⊔ bookTargetSlot k D s₂) =
      (∑ b : Fin 15, k D (b.castAdd 8) * Module.finrank F2 ↥(block1Sub b s₁ ⊔ block1Sub b s₂)) +
      (∑ b : Fin 8, k D (b.natAdd 15) * Module.finrank F2 ↥(block2Sub b s₁ ⊔ block2Sub b s₂)) := by
  have hsp : bookTargetSlot k D s₁ ⊔ bookTargetSlot k D s₂ =
      (Submodule.pi Set.univ fun b : Fin 15 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.castAdd 8)) => block1Sub b s₁ ⊔ block1Sub b s₂).prod
      ((Submodule.pi Set.univ fun b : Fin 8 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.natAdd 15)) => block2Sub b s₁ ⊔ block2Sub b s₂).prod ⊥) := by
    ext ⟨B1, B2, R⟩
    simp only [bookTargetSlot, Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_pi,
      Submodule.mem_bot, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨⟨B1a, B2a, Ra⟩, ⟨h1a, h2a, rfl⟩, ⟨B1b, B2b, Rb⟩, ⟨h1b, h2b, rfl⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact ⟨fun b i => ⟨B1a b i, h1a b i, B1b b i, h1b b i, rfl⟩,
        fun b i => ⟨B2a b i, h2a b i, B2b b i, h2b b i, rfl⟩, add_zero 0⟩
    · rintro ⟨h1, h2, rfl⟩
      choose x1 hx1 y1 hy1 hxy1 using fun b i => h1 b i
      choose x2 hx2 y2 hy2 hxy2 using fun b i => h2 b i
      exact ⟨(x1, x2, 0), ⟨hx1, hx2, rfl⟩, (y1, y2, 0), ⟨hy1, hy2, rfl⟩,
        Prod.ext (funext fun b => funext (hxy1 b))
          (Prod.ext (funext fun b => funext (hxy2 b)) (by simp))⟩
  have hfeq : ∀ {S T : Submodule F2 (BookPageSpace k D)}, S = T →
      Module.finrank F2 S = Module.finrank F2 T := fun h => by subst h; rfl
  rw [hfeq hsp, finrank_submodule_prod, finrank_submodule_prod, finrank_bot, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · let e1 : ↥(Submodule.pi Set.univ fun b : Fin 15 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.castAdd 8)) => block1Sub b s₁ ⊔ block1Sub b s₂) ≃ₗ[F2]
        (∀ b : Fin 15, Fin (k D (b.castAdd 8)) → ↥(block1Sub b s₁ ⊔ block1Sub b s₂)) :=
      { toFun := fun x b i => ⟨x.val b i, x.property b (Set.mem_univ b) i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun b i => (f b i).val, fun b _ i _ => (f b i).property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [e1.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · let e2 : ↥(Submodule.pi Set.univ fun b : Fin 8 =>
        Submodule.pi Set.univ fun _ : Fin (k D (b.natAdd 15)) => block2Sub b s₁ ⊔ block2Sub b s₂) ≃ₗ[F2]
        (∀ b : Fin 8, Fin (k D (b.natAdd 15)) → ↥(block2Sub b s₁ ⊔ block2Sub b s₂)) :=
      { toFun := fun x b i => ⟨x.val b i, x.property b (Set.mem_univ b) i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun b i => (f b i).val, fun b _ i _ => (f b i).property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [e2.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

set_option maxHeartbeats 400000 in
/-- Exact realization of a book `{v0, v1, v2} ∪ P` (pairwise distinct `v0, v1, v2`, `P` disjoint
from `{v0, v1, v2}`, and no edges between distinct pages `D, E ∈ P`). -/
theorem realize_book {n : Nat} (G : SimpleGraph (Fin n))
    (v0 v1 v2 : Fin n) (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (P : Finset (Fin n)) (hP0 : v0 ∉ P) (hP1 : v1 ∉ P) (hP2 : v2 ∉ P)
    (hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y)
    {h : Finset (Fin n) → ℚ} (hh : IsRatPolymatroid h) :
    Nonempty (BinRealization G ({v0, v1, v2} ∪ P) h) := by
  classical
  let r : ℚ := bookCommonR h v0 v1 v2 P
  let T : ℚ := h {v0, v1, v2}
  let p0 : ℚ := h {v1} + h {v2} - h {v1, v2}
  let p1 : ℚ := h {v0} + h {v2} - h {v0, v2}
  let p2 : ℚ := h {v0} + h {v1} - h {v0, v1}
  let σ : ℚ := triSigma h v0 v1 v2
  have hdecomp : ∀ D ∈ P,
      ∃ c : Fin 23 → ℚ, (∀ b, 0 ≤ c b) ∧
        ∀ coord : Fin 12, pageVec h v0 v1 v2 r D coord =
          ∑ b : Fin 23, c b * (blockRay b).toQ coord := by
    intro D hD
    have hsl := page_slacks_nonneg hh v0 v1 v2 hD
    rcases one_page_decomp hsl with ⟨c, hc, hEq⟩
    refine ⟨fun b => c ⟨b.val, by rw [rays26_len]; exact b.isLt⟩,
      fun b => hc ⟨b.val, by rw [rays26_len]; exact b.isLt⟩, fun coord => ?_⟩
    rw [hEq coord]
    change (∑ i : Fin 23, c i * (rays26.get i).toQ coord) = _
    rfl
  let c : Fin n → Fin 23 → ℚ := fun D =>
    if hD : D ∈ P then Classical.choose (hdecomp D hD) else fun _ => 0
  have hc_nonneg : ∀ D b, 0 ≤ c D b := by
    intro D b
    by_cases hD : D ∈ P
    · simp only [c, hD, ↓reduceDIte]; exact (Classical.choose_spec (hdecomp D hD)).1 b
    · simp [c, hD]
  have hc_eq : ∀ D ∈ P, ∀ coord : Fin 12,
      pageVec h v0 v1 v2 r D coord =
        ∑ b : Fin 23, c D b * (blockRay b).toQ coord := by
    intro D hD coord
    simp only [c, hD, ↓reduceDIte]
    exact (Classical.choose_spec (hdecomp D hD)).2 coord
  let triVals : Fin 8 → ℚ :=
    ![r, r - σ, p0 - r, p1 - r, p2 - r, T - h {v1, v2}, T - h {v0, v2}, T - h {v0, v1}]
  have htri_nonneg : ∀ i : Fin 8, 0 ≤ triVals i := by
    have h0 := zero_le_bookCommonR h v0 v1 v2 P
    have h1 := triSigma_le_bookCommonR h v0 v1 v2 P
    have hrle : r ≤ bookCommonR h v0 v1 v2 (insert v0 P) :=
      bookCommonR_le (zero_le_bookCommonR _ _ _ _ _) (triSigma_le_bookCommonR _ _ _ _ _)
        fun E hE => pageReq_le_bookCommonR _ _ _ _ (Finset.mem_insert_of_mem hE)
    have h2 : r ≤ p0 := by
      have hsub := page_slacks_nonneg hh v0 v1 v2 (P := insert v0 P)
        (Finset.mem_insert_self v0 P) 2 (by decide)
      simp only [slackQ, pageVec] at hsub; linarith
    have h3 : r ≤ p1 := by
      have hsub := page_slacks_nonneg hh v0 v1 v2 (P := insert v0 P)
        (Finset.mem_insert_self v0 P) 4 (by decide)
      simp only [slackQ, pageVec] at hsub; linarith
    have h4 : r ≤ p2 := by
      have hsub := page_slacks_nonneg hh v0 v1 v2 (P := insert v0 P)
        (Finset.mem_insert_self v0 P) 6 (by decide)
      simp only [slackQ, pageVec] at hsub; linarith
    have h5 : h {v1, v2} ≤ T := hh.2.1 {v1, v2} {v0, v1, v2} (by intro w hw; simp at hw ⊢; tauto)
    have h6 : h {v0, v2} ≤ T := hh.2.1 {v0, v2} {v0, v1, v2} (by intro w hw; simp at hw ⊢; tauto)
    have h7 : h {v0, v1} ≤ T := hh.2.1 {v0, v1} {v0, v1, v2} (by intro w hw; simp at hw ⊢; tauto)
    intro i
    fin_cases i <;> simp [triVals] <;> linarith
  let allIdx : Finset (Fin 8 ⊕ (Fin n × Fin 23)) := Finset.univ
  let allRat : Fin 8 ⊕ (Fin n × Fin 23) → ℚ
    | Sum.inl i => triVals i
    | Sum.inr (D, b) => c D b
  rcases clear_denoms allIdx allRat (fun x _ => by
    rcases x with i | ⟨D, b⟩
    · exact htri_nonneg i
    · exact hc_nonneg D b) with ⟨N, hN, hclear⟩
  have hnat_tri : ∀ i : Fin 8, ∃ m : Nat, (m : ℚ) = (N : ℚ) * triVals i := fun i =>
    hclear (Sum.inl i) (Finset.mem_univ _)
  have hnat_c : ∀ D : Fin n, ∀ b : Fin 23, ∃ m : Nat, (m : ℚ) = (N : ℚ) * c D b := fun D b =>
    hclear (Sum.inr (D, b)) (Finset.mem_univ _)
  choose nTri hnTri using hnat_tri
  choose k hk using hnat_c
  let nAll3 := nTri 0; let nPl := nTri 1; let nP0 := nTri 2; let nP1 := nTri 3
  let nP2 := nTri 4; let nS0 := nTri 5; let nS1 := nTri 6; let nS2 := nTri 7
  have hcounts : ∀ D ∈ P,
      nAll3 = k D 6 + k D 14 ∧
      nPl   = k D 15 + k D 16 + k D 17 + k D 18 + k D 19 ∧
      nP0   = k D 5 + k D 13 + k D 21 + k D 22 ∧
      nP1   = k D 4 + k D 12 + k D 20 + k D 22 ∧
      nP2   = k D 2 + k D 10 + k D 20 + k D 21 ∧
      nS0   = k D 0 + k D 8 ∧
      nS1   = k D 1 + k D 9 ∧
      nS2   = k D 3 + k D 11 := by
    intro D hD
    have hvec : ∀ coord : Fin 12,
        (N : ℚ) * pageVec h v0 v1 v2 r D coord =
          ∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ coord := by
      intro coord
      rw [hc_eq D hD coord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, ← hk D b]
    have e0  := hvec 0;  have e1  := hvec 1;  have e2  := hvec 2;  have e4  := hvec 4
    have e5  := hvec 5;  have e7  := hvec 7;  have e10 := hvec 10; have e11 := hvec 11
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht3 := hnTri 3
    have ht4 := hnTri 4; have ht5 := hnTri 5; have ht6 := hnTri 6; have ht7 := hnTri 7
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7
    simp [pageVec, Fin.sum_univ_succ, blockRay, rays26, OnePageConeCert.V12.toQ] at e0 e1 e2 e4 e5 e7 e10 e11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (nAll3 : ℚ) = (k D 6 : ℚ) + (k D 14 : ℚ) := by dsimp only [nAll3]; linarith
      exact_mod_cast this
    · have : (nPl : ℚ) = (k D 15 : ℚ) + (k D 16 : ℚ) + (k D 17 : ℚ) + (k D 18 : ℚ) + (k D 19 : ℚ) := by
        dsimp only [nPl]; linarith
      exact_mod_cast this
    · have : (nP0 : ℚ) = (k D 5 : ℚ) + (k D 13 : ℚ) + (k D 21 : ℚ) + (k D 22 : ℚ) := by
        dsimp only [nP0]; linarith
      exact_mod_cast this
    · have : (nP1 : ℚ) = (k D 4 : ℚ) + (k D 12 : ℚ) + (k D 20 : ℚ) + (k D 22 : ℚ) := by
        dsimp only [nP1]; linarith
      exact_mod_cast this
    · have : (nP2 : ℚ) = (k D 2 : ℚ) + (k D 10 : ℚ) + (k D 20 : ℚ) + (k D 21 : ℚ) := by
        dsimp only [nP2]; linarith
      exact_mod_cast this
    · have : (nS0 : ℚ) = (k D 0 : ℚ) + (k D 8 : ℚ) := by dsimp only [nS0]; linarith
      exact_mod_cast this
    · have : (nS1 : ℚ) = (k D 1 : ℚ) + (k D 9 : ℚ) := by dsimp only [nS1]; linarith
      exact_mod_cast this
    · have : (nS2 : ℚ) = (k D 3 : ℚ) + (k D 11 : ℚ) := by dsimp only [nS2]; linarith
      exact_mod_cast this
  -- Canonical triangle space `Vtri` and book space `Vbook`
  let Vtri := BookVtri nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl
  let Vpriv := BookVpriv k
  let Vbook := BookVbook nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k
  let triSub0 : Submodule F2 Vtri := bookTriSub0 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl
  let triSub1 : Submodule F2 Vtri := bookTriSub1 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl
  let triSub2 : Submodule F2 Vtri := bookTriSub2 nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl
  let L0 : Submodule F2 Vbook := triSub0.prod ⊥
  let L1 : Submodule F2 Vbook := triSub1.prod ⊥
  let L2 : Submodule F2 Vbook := triSub2.prod ⊥
  let PageSpace (D : Fin n) := BookPageSpace k D
  let pageEquiv (D : Fin n) (hD : D ∈ P) : Vbook ≃ₗ[F2] PageSpace D :=
    bookPageEquiv D (hcounts D hD)
  let targetSlot (D : Fin n) (s : Fin 4) : Submodule F2 (PageSpace D) :=
    bookTargetSlot k D s
  let L : Fin n → Submodule F2 Vbook := fun v =>
    if v = v0 then L0
    else if v = v1 then L1
    else if v = v2 then L2
    else if hv : v ∈ P then (targetSlot v 3).comap (pageEquiv v hv).toLinearMap
    else ⊥
  have hmap_tri : ∀ D (hD : D ∈ P),
      L0.map (pageEquiv D hD).toLinearMap = targetSlot D 0 ∧
      L1.map (pageEquiv D hD).toLinearMap = targetSlot D 1 ∧
      L2.map (pageEquiv D hD).toLinearMap = targetSlot D 2 :=
    fun D hD => bookPageEquiv_map_tri D (hcounts D hD)
  -- Triangle dimensions on `Vtri`
  have htri_fr := bookTri_finranks nAll3 nP0 nP1 nP2 nS0 nS1 nS2 nPl k
  have finrank_eq_of_eq : ∀ {S T : Submodule F2 Vbook}, S = T →
      Module.finrank F2 S = Module.finrank F2 T := fun h => by subst h; rfl
  have hdim_L0 : (Module.finrank F2 L0 : ℚ) = (N : ℚ) * h {v0} := by
    rw [htri_fr.1]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht3 := hnTri 3; have ht4 := hnTri 4; have ht5 := hnTri 5
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht3 ht4 ht5
    dsimp only [nAll3, nP1, nP2, nS0, nPl]; push_cast; linarith
  have hdim_L1 : (Module.finrank F2 L1 : ℚ) = (N : ℚ) * h {v1} := by
    rw [htri_fr.2.1]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht4 := hnTri 4; have ht6 := hnTri 6
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht4 ht6
    dsimp only [nAll3, nP0, nP2, nS1, nPl]; push_cast; linarith
  have hdim_L2 : (Module.finrank F2 L2 : ℚ) = (N : ℚ) * h {v2} := by
    rw [htri_fr.2.2.1]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht3 := hnTri 3; have ht7 := hnTri 7
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht3 ht7
    dsimp only [nAll3, nP0, nP1, nS2, nPl]; push_cast; linarith
  have hdim_L01 : (Module.finrank F2 ↥(L0 ⊔ L1) : ℚ) = (N : ℚ) * h {v0, v1} := by
    rw [htri_fr.2.2.2.1]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht3 := hnTri 3
    have ht4 := hnTri 4; have ht5 := hnTri 5; have ht6 := hnTri 6
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht3 ht4 ht5 ht6
    dsimp only [nAll3, nP0, nP1, nP2, nS0, nS1, nPl]; push_cast; linarith
  have hdim_L02 : (Module.finrank F2 ↥(L0 ⊔ L2) : ℚ) = (N : ℚ) * h {v0, v2} := by
    rw [htri_fr.2.2.2.2.1]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht3 := hnTri 3
    have ht4 := hnTri 4; have ht5 := hnTri 5; have ht7 := hnTri 7
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht3 ht4 ht5 ht7
    dsimp only [nAll3, nP0, nP1, nP2, nS0, nS2, nPl]; push_cast; linarith
  have hdim_L12 : (Module.finrank F2 ↥(L1 ⊔ L2) : ℚ) = (N : ℚ) * h {v1, v2} := by
    rw [htri_fr.2.2.2.2.2]
    have ht0 := hnTri 0; have ht1 := hnTri 1; have ht2 := hnTri 2; have ht3 := hnTri 3
    have ht4 := hnTri 4; have ht6 := hnTri 6; have ht7 := hnTri 7
    simp only [triVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p0, p1, p2, σ, T, triSigma] at ht0 ht1 ht2 ht3 ht4 ht6 ht7
    dsimp only [nAll3, nP0, nP1, nP2, nS1, nS2, nPl]; push_cast; linarith
  -- Sum split over `Fin 23 = Fin 15 + Fin 8`
  have hsum_split : ∀ (f : Fin 23 → ℚ),
      (∑ b : Fin 15, f (b.castAdd 8)) + (∑ b : Fin 8, f (b.natAdd 15)) = ∑ b : Fin 23, f b :=
    fun f => (Fin.sum_univ_add (a := 15) (b := 8) f).symm
  have hpage_L : ∀ D (hD : D ∈ P),
      L D = (targetSlot D 3).comap (pageEquiv D hD).toLinearMap := by
    intro D hD
    have hD0 : D ≠ v0 := fun hEq => hP0 (hEq ▸ hD)
    have hD1 : D ≠ v1 := fun hEq => hP1 (hEq ▸ hD)
    have hD2 : D ≠ v2 := fun hEq => hP2 (hEq ▸ hD)
    simp [L, hD0, hD1, hD2, hD]
  have hdim_D : ∀ D (hD : D ∈ P), (Module.finrank F2 (L D) : ℚ) = (N : ℚ) * h {D} := by
    intro D hD
    have hmap : (L D).map (pageEquiv D hD).toLinearMap = targetSlot D 3 := by
      rw [hpage_L D hD]
      exact Submodule.map_comap_eq_self
        (by rw [LinearMap.range_eq_top.mpr (pageEquiv D hD).surjective]; exact le_top)
    have hfr_eq : Module.finrank F2 (L D) = Module.finrank F2 (targetSlot D 3) := by
      rw [(Submodule.equivMapOfInjective (pageEquiv D hD).toLinearMap (pageEquiv D hD).injective _).finrank_eq, hmap]
    rw [hfr_eq, bookTargetSlot_finrank]
    push_cast
    simp_rw [block1Sub_finrank, block2Sub_finrank]
    have h3 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 12) = 3 := rfl
    simp_rw [h3]
    rw [hsum_split (fun b => (k D b : ℚ) * (blockRay b).toQ 3)]
    have hvec := hc_eq D hD 3
    simp only [pageVec] at hvec
    rw [hvec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, ← hk D b]
  have hdim_tri_D : ∀ D (hD : D ∈ P),
      (Module.finrank F2 ↥(L0 ⊔ L D) : ℚ) = (N : ℚ) * h {v0, D} ∧
      (Module.finrank F2 ↥(L1 ⊔ L D) : ℚ) = (N : ℚ) * h {v1, D} ∧
      (Module.finrank F2 ↥(L2 ⊔ L D) : ℚ) = (N : ℚ) * h {v2, D} := by
    intro D hD
    have hmapD : (L D).map (pageEquiv D hD).toLinearMap = targetSlot D 3 := by
      rw [hpage_L D hD]
      exact Submodule.map_comap_eq_self
        (by rw [LinearMap.range_eq_top.mpr (pageEquiv D hD).surjective]; exact le_top)
    have hmt := hmap_tri D hD
    have hvec : ∀ coord : Fin 12,
        (N : ℚ) * pageVec h v0 v1 v2 r D coord =
          ∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ coord := by
      intro coord
      rw [hc_eq D hD coord, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, ← hk D b]
    refine ⟨?_, ?_, ?_⟩
    · have hfr_eq : Module.finrank F2 ↥(L0 ⊔ L D) =
          Module.finrank F2 ↥(targetSlot D 0 ⊔ targetSlot D 3) := by
        rw [(Submodule.equivMapOfInjective (pageEquiv D hD).toLinearMap (pageEquiv D hD).injective _).finrank_eq,
          Submodule.map_sup, hmt.1, hmapD]
      rw [hfr_eq, bookTargetSlot_sup_finrank]
      push_cast
      have s1 : ∀ b : Fin 15, (Module.finrank F2 ↥(block1Sub b 0 ⊔ block1Sub b 3) : ℚ) =
          (blockRay (b.castAdd 8)).toQ 0 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 6 :=
        fun b => (block1Sub_pair_D b).1
      have s2 : ∀ b : Fin 8, (Module.finrank F2 ↥(block2Sub b 0 ⊔ block2Sub b 3) : ℚ) =
          (blockRay (b.natAdd 15)).toQ 0 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 6 :=
        fun b => (block2Sub_pair_D b).1
      simp_rw [s1, s2]
      rw [hsum_split (fun b => (k D b : ℚ) * ((blockRay b).toQ 0 + (blockRay b).toQ 3 - (blockRay b).toQ 6))]
      have hsum : ∑ b : Fin 23, (k D b : ℚ) * ((blockRay b).toQ 0 + (blockRay b).toQ 3 - (blockRay b).toQ 6) =
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 0) +
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 3) -
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 6) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum, ← hvec 0, ← hvec 3, ← hvec 6]; simp only [pageVec]; ring
    · have hfr_eq : Module.finrank F2 ↥(L1 ⊔ L D) =
          Module.finrank F2 ↥(targetSlot D 1 ⊔ targetSlot D 3) := by
        rw [(Submodule.equivMapOfInjective (pageEquiv D hD).toLinearMap (pageEquiv D hD).injective _).finrank_eq,
          Submodule.map_sup, hmt.2.1, hmapD]
      rw [hfr_eq, bookTargetSlot_sup_finrank]
      push_cast
      have s1 : ∀ b : Fin 15, (Module.finrank F2 ↥(block1Sub b 1 ⊔ block1Sub b 3) : ℚ) =
          (blockRay (b.castAdd 8)).toQ 1 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 8 :=
        fun b => (block1Sub_pair_D b).2.1
      have s2 : ∀ b : Fin 8, (Module.finrank F2 ↥(block2Sub b 1 ⊔ block2Sub b 3) : ℚ) =
          (blockRay (b.natAdd 15)).toQ 1 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 8 :=
        fun b => (block2Sub_pair_D b).2.1
      simp_rw [s1, s2]
      rw [hsum_split (fun b => (k D b : ℚ) * ((blockRay b).toQ 1 + (blockRay b).toQ 3 - (blockRay b).toQ 8))]
      have hsum : ∑ b : Fin 23, (k D b : ℚ) * ((blockRay b).toQ 1 + (blockRay b).toQ 3 - (blockRay b).toQ 8) =
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 1) +
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 3) -
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 8) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum, ← hvec 1, ← hvec 3, ← hvec 8]; simp only [pageVec]; ring
    · have hfr_eq : Module.finrank F2 ↥(L2 ⊔ L D) =
          Module.finrank F2 ↥(targetSlot D 2 ⊔ targetSlot D 3) := by
        rw [(Submodule.equivMapOfInjective (pageEquiv D hD).toLinearMap (pageEquiv D hD).injective _).finrank_eq,
          Submodule.map_sup, hmt.2.2, hmapD]
      rw [hfr_eq, bookTargetSlot_sup_finrank]
      push_cast
      have s1 : ∀ b : Fin 15, (Module.finrank F2 ↥(block1Sub b 2 ⊔ block1Sub b 3) : ℚ) =
          (blockRay (b.castAdd 8)).toQ 2 + (blockRay (b.castAdd 8)).toQ 3 - (blockRay (b.castAdd 8)).toQ 9 :=
        fun b => (block1Sub_pair_D b).2.2
      have s2 : ∀ b : Fin 8, (Module.finrank F2 ↥(block2Sub b 2 ⊔ block2Sub b 3) : ℚ) =
          (blockRay (b.natAdd 15)).toQ 2 + (blockRay (b.natAdd 15)).toQ 3 - (blockRay (b.natAdd 15)).toQ 9 :=
        fun b => (block2Sub_pair_D b).2.2
      simp_rw [s1, s2]
      rw [hsum_split (fun b => (k D b : ℚ) * ((blockRay b).toQ 2 + (blockRay b).toQ 3 - (blockRay b).toQ 9))]
      have hsum : ∑ b : Fin 23, (k D b : ℚ) * ((blockRay b).toQ 2 + (blockRay b).toQ 3 - (blockRay b).toQ 9) =
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 2) +
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 3) -
          (∑ b : Fin 23, (k D b : ℚ) * (blockRay b).toQ 9) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum, ← hvec 2, ← hvec 3, ← hvec 9]; simp only [pageVec]; ring
  have hLv0 : L v0 = L0 := by simp [L]
  have hLv1 : L v1 = L1 := by simp [L, h01.symm]
  have hLv2 : L v2 = L2 := by simp [L, h02.symm, h12.symm]
  refine ⟨BinRealization.ofSpace N hN L ?_ ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hvT | hvP
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with hv0 | hv1 | hv2
      · rw [finrank_eq_of_eq (show L v = L0 by rw [hv0, hLv0]), hv0]; exact hdim_L0
      · rw [finrank_eq_of_eq (show L v = L1 by rw [hv1, hLv1]), hv1]; exact hdim_L1
      · rw [finrank_eq_of_eq (show L v = L2 by rw [hv2, hLv2]), hv2]; exact hdim_L2
    · exact hdim_D v hvP
  · intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huT | huP
    · rcases Finset.mem_union.mp hv with hvT | hvP
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT
        rcases huT with hu0 | hu1 | hu2 <;> rcases hvT with hv0 | hv1 | hv2
        · exact absurd (hu0.trans hv0.symm) (G.ne_of_adj hadj)
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L1 by rw [hu0, hv1, hLv0, hLv1]), hu0, hv1]; exact hdim_L01
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L2 by rw [hu0, hv2, hLv0, hLv2]), hu0, hv2]; exact hdim_L02
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L1 by rw [hu1, hv0, hLv1, hLv0, sup_comm]), hu1, hv0, Finset.pair_comm v1 v0]; exact hdim_L01
        · exact absurd (hu1.trans hv1.symm) (G.ne_of_adj hadj)
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L1 ⊔ L2 by rw [hu1, hv2, hLv1, hLv2]), hu1, hv2]; exact hdim_L12
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L2 by rw [hu2, hv0, hLv2, hLv0, sup_comm]), hu2, hv0, Finset.pair_comm v2 v0]; exact hdim_L02
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L1 ⊔ L2 by rw [hu2, hv1, hLv2, hLv1, sup_comm]), hu2, hv1, Finset.pair_comm v2 v1]; exact hdim_L12
        · exact absurd (hu2.trans hv2.symm) (G.ne_of_adj hadj)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with hu0 | hu1 | hu2
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L v by rw [hu0, hLv0]), hu0]; exact (hdim_tri_D v hvP).1
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L1 ⊔ L v by rw [hu1, hLv1]), hu1]; exact (hdim_tri_D v hvP).2.1
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L2 ⊔ L v by rw [hu2, hLv2]), hu2]; exact (hdim_tri_D v hvP).2.2
    · rcases Finset.mem_union.mp hv with hvT | hvP
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with hv0 | hv1 | hv2
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L0 ⊔ L u by rw [hv0, hLv0, sup_comm]), hv0, Finset.pair_comm u v0]; exact (hdim_tri_D u huP).1
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L1 ⊔ L u by rw [hv1, hLv1, sup_comm]), hv1, Finset.pair_comm u v1]; exact (hdim_tri_D u huP).2.1
        · rw [finrank_eq_of_eq (show L u ⊔ L v = L2 ⊔ L u by rw [hv2, hLv2, sup_comm]), hv2, Finset.pair_comm u v2]; exact (hdim_tri_D u huP).2.2
      · exact absurd hadj (hPindep u huP v hvP)

/-! ### Section 7: Uniform binary linear functional + dilution ⇒ `InPairEntropyClosure` -/

/-- Uniform random linear functional on `Fin D → ZMod 2` gives exact Shannon entropy equal to
`finrank (⨆ v ∈ S, L v)` (in bits) for every subset `S`. -/
lemma uniform_functional_entropy {n D : Nat} (L : Fin n → Submodule F2 (Fin D → F2)) :
    ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧
      ∀ S : Finset (Fin n),
        subsetEntropy p X S = (Module.finrank F2 ↥(⨆ v ∈ S, L v) : ℝ) := by
  classical
  let Ω := Fin D → F2
  let m := Fintype.card Ω
  have hm_card : m = 2 ^ D := by
    dsimp only [m, Ω]; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hm_pos : 0 < m := by rw [hm_card]; positivity
  let eΩ : Ω ≃ Fin m := Fintype.equivFin Ω
  let p : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hp : IsProbDist p := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
    field_simp [hm_ne]
  let dot (φ x : Ω) : F2 := ∑ i : Fin D, φ i * x i
  let evalV (v : Fin n) (φ : Ω) : L v → F2 := fun x => dot φ x.val
  let X : Fin n → Fin m → Nat := fun v idx => (Fintype.equivFin (L v → F2) (evalV v (eΩ.symm idx))).val
  refine ⟨m, p, X, hp, fun S => ?_⟩
  let W : Submodule F2 Ω := ⨆ v ∈ S, L v
  let res : Ω →ₗ[F2] Module.Dual F2 W :=
    { toFun := fun φ =>
        { toFun := fun x => dot φ x.val
          map_add' := fun x y => by
            change ∑ i, φ i * (x.val i + y.val i) = (∑ i, φ i * x.val i) + ∑ i, φ i * y.val i
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
          map_smul' := fun c x => by
            change ∑ i, φ i * (c * x.val i) = c * ∑ i, φ i * x.val i
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun φ₁ φ₂ => by
        ext x
        change ∑ i, (φ₁ i + φ₂ i) * x.val i = (∑ i, φ₁ i * x.val i) + ∑ i, φ₂ i * x.val i
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
      map_smul' := fun c φ => by
        ext x
        change ∑ i, (c * φ i) * x.val i = c * ∑ i, φ i * x.val i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hres_surj : Function.Surjective res := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let projW : Ω →ₗ[F2] W := W.projectionOnto C hC
    let ψExt : Ω →ₗ[F2] F2 := ψ.comp projW
    let φ : Ω := fun i => ψExt (Pi.single i 1)
    refine ⟨φ, ?_⟩
    ext ⟨x, hx⟩
    have hx_sum : x = ∑ i : Fin D, x i • Pi.single i (1 : F2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hψ_eval : dot φ x = ψExt x := by
      conv_rhs => rw [hx_sum, map_sum]
      simp only [dot, map_smul, smul_eq_mul, φ]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    change dot φ x = ψ ⟨x, hx⟩
    rw [hψ_eval]
    change ψ (W.projectionOnto C hC (⟨x, hx⟩ : W).val) = ψ ⟨x, hx⟩
    rw [Submodule.projectionOnto_apply_left]
  have hsame : ∀ idx₁ idx₂ : Fin m,
      restrictObs X S idx₁ = restrictObs X S idx₂ ↔
      res (eΩ.symm idx₁) = res (eΩ.symm idx₂) := by
    intro idx₁ idx₂
    constructor
    · intro h
      rw [← sub_eq_zero, ← map_sub]
      ext ⟨x, hx⟩
      change dot (eΩ.symm idx₁ - eΩ.symm idx₂) x = 0
      let K : Submodule F2 Ω := LinearMap.ker
        ({ toFun := fun y => dot (eΩ.symm idx₁ - eΩ.symm idx₂) y
           map_add' := fun a b => by
             change ∑ i, (eΩ.symm idx₁ - eΩ.symm idx₂) i * (a i + b i) = _
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
           map_smul' := fun c a => by
             change ∑ i, (eΩ.symm idx₁ - eΩ.symm idx₂) i * (c * a i) =
               c * ∑ i, (eΩ.symm idx₁ - eΩ.symm idx₂) i * a i
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => by ring } : Ω →ₗ[F2] F2)
      have hWK : W ≤ K := by
        refine iSup₂_le fun v hv y hy => ?_
        have hXv : X v idx₁ = X v idx₂ := by
          have := congrFun h v; simpa [restrictObs, hv] using this
        have heval : evalV v (eΩ.symm idx₁) = evalV v (eΩ.symm idx₂) := by
          apply (Fintype.equivFin (L v → F2)).injective
          exact Fin.ext hXv
        have hdot : dot (eΩ.symm idx₁) y = dot (eΩ.symm idx₂) y := congrFun heval ⟨y, hy⟩
        change dot (eΩ.symm idx₁ - eΩ.symm idx₂) y = 0
        have hsub : dot (eΩ.symm idx₁ - eΩ.symm idx₂) y =
            dot (eΩ.symm idx₁) y - dot (eΩ.symm idx₂) y := by
          change ∑ i, (eΩ.symm idx₁ i - eΩ.symm idx₂ i) * y i = _
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => sub_mul _ _ _
        rw [hsub, hdot, sub_self]
      exact hWK hx
    · intro h
      funext v
      simp only [restrictObs]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, X]
        congr 2
        funext ⟨y, hy⟩
        have hle : L v ≤ W := le_iSup₂ (f := fun v (_ : v ∈ S) => L v) v hv
        exact congrArg (fun f : Module.Dual F2 W => f ⟨y, hle hy⟩) h
      · simp [hv]
  let d := Module.finrank F2 W
  have : Finite (Module.Dual F2 W) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual F2 W) := Fintype.ofFinite (Module.Dual F2 W)
  have hcard_dual : Fintype.card (Module.Dual F2 W) = 2 ^ d := by
    have hfr : Module.finrank F2 (Module.Dual F2 W) = d := Subspace.dual_finrank_eq
    have hcard := Module.card_eq_pow_finrank (K := F2) (V := Module.Dual F2 W)
    rw [ZMod.card, hfr] at hcard
    exact hcard
  have hker_card : Fintype.card (LinearMap.ker res) * 2 ^ d = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at h1
    have hck := Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker res)
    rw [ZMod.card] at hck
    rw [hck, ← pow_add, add_comm, h1, hm_card]
  have hfiber_card : ∀ ψ : Module.Dual F2 W,
      (Finset.univ.filter (fun idx : Fin m => res (eΩ.symm idx) = ψ)).card =
        Fintype.card (LinearMap.ker res) := by
    intro ψ
    rcases hres_surj ψ with ⟨φ₀, rfl⟩
    let shift : LinearMap.ker res ≃ {idx : Fin m // res (eΩ.symm idx) = res φ₀} :=
      { toFun := fun k => ⟨eΩ (φ₀ + k.val), by
          rw [Equiv.symm_apply_apply, map_add, LinearMap.mem_ker.mp k.property, add_zero]⟩
        invFun := fun idx => ⟨eΩ.symm idx.val - φ₀, by
          rw [LinearMap.mem_ker, map_sub, idx.property, sub_self]⟩
        left_inv := fun k => Subtype.ext (by
          change eΩ.symm (eΩ (φ₀ + k.val)) - φ₀ = k.val
          rw [Equiv.symm_apply_apply, add_sub_cancel_left])
        right_inv := fun idx => Subtype.ext (by
          change eΩ (φ₀ + (eΩ.symm idx.val - φ₀)) = idx.val
          rw [add_sub_cancel, Equiv.apply_symm_apply]) }
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr shift).symm
  have hmass_const : ∀ y ∈ Finset.univ.image (restrictObs X S),
      fiberMass p X S y = 1 / (2 ^ d : ℝ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨idx₀, _, rfl⟩
    unfold fiberMass
    have hfilt : Finset.univ.filter (fun idx : Fin m => restrictObs X S idx = restrictObs X S idx₀) =
        Finset.univ.filter (fun idx : Fin m => res (eΩ.symm idx) = res (eΩ.symm idx₀)) := by
      ext idx; simp [hsame]
    rw [hfilt, Finset.sum_const, hfiber_card, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
    have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
    have hker_r : (Fintype.card (LinearMap.ker res) : ℝ) * (2 ^ d : ℝ) = (m : ℝ) := by
      exact_mod_cast hker_card
    field_simp [hm_ne, h2d_ne]
    linarith
  have himg_card : (Finset.univ.image (restrictObs X S)).card = 2 ^ d := by
    rw [← hcard_dual]
    have hbij : (Finset.univ.image (restrictObs X S)).card =
        (Finset.univ.image (fun idx : Fin m => res (eΩ.symm idx))).card := by
      refine Finset.card_bij (fun y hy =>
        res (eΩ.symm (Classical.choose (Finset.mem_image.mp hy)))) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro y₁ hy₁ y₂ hy₂ hEq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp hy₁)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp hy₂)).2
        rw [← h1, ← h2]
        exact (hsame _ _).mpr hEq
      · intro ψ hψ
        rcases Finset.mem_image.mp hψ with ⟨idx, _, rfl⟩
        refine ⟨restrictObs X S idx, Finset.mem_image_of_mem _ (Finset.mem_univ idx), ?_⟩
        have h1 := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (restrictObs X S) (Finset.mem_univ idx)))).2
        exact (hsame _ _).mp h1
    rw [hbij]
    have htop : Finset.univ.image (fun idx : Fin m => res (eΩ.symm idx)) = Finset.univ := by
      ext ψ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      rcases hres_surj ψ with ⟨φ, rfl⟩
      exact ⟨eΩ φ, by simp⟩
    rw [htop, Finset.card_univ]
  rw [subsetEntropy_eq_div]
  have hsum : ∑ y ∈ Finset.univ.image (restrictObs X S), Real.negMulLog (fiberMass p X S y) =
      (2 ^ d : ℝ) * Real.negMulLog (1 / (2 ^ d : ℝ)) := by
    calc ∑ y ∈ Finset.univ.image (restrictObs X S), Real.negMulLog (fiberMass p X S y)
        = ∑ _y ∈ Finset.univ.image (restrictObs X S), Real.negMulLog (1 / (2 ^ d : ℝ)) :=
          Finset.sum_congr rfl fun y hy => by rw [hmass_const y hy]
      _ = (Finset.univ.image (restrictObs X S)).card • Real.negMulLog (1 / (2 ^ d : ℝ)) :=
          Finset.sum_const _
      _ = (2 ^ d : ℝ) * Real.negMulLog (1 / (2 ^ d : ℝ)) := by
          rw [himg_card, nsmul_eq_mul]; push_cast; rfl
  rw [hsum, Real.negMulLog]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
  rw [one_div, Real.log_inv, Real.log_pow]
  field_simp [h2d_ne, hlog2_ne]
  rfl

/-- Dilution lemma: given `(m, p, X)` and `α ∈ (0, 1]`, reveal `X` (shifted by `+1`) with
probability `α` and output dummy symbol `0` with probability `1 - α`. Every nonempty subset `S`
gets exact entropy `H₂(α) + α * subsetEntropy p X S`. -/
lemma dilution_entropy {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (m' : Nat) (p' : Fin m' → ℝ) (X' : Fin n → Fin m' → Nat),
      IsProbDist p' ∧
      ∀ S : Finset (Fin n), S.Nonempty →
        subsetEntropy p' X' S =
          (Real.negMulLog (1 - α) + Real.negMulLog α) / Real.log 2 +
            α * subsetEntropy p X S := by
  classical
  let p' : Fin (m + 1) → ℝ := Fin.cases (1 - α) (fun i => α * p i)
  let X' : Fin n → Fin (m + 1) → Nat := fun v => Fin.cases 0 (fun i => X v i + 1)
  have hp' : IsProbDist p' := by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => mul_nonneg (le_of_lt hα0) (hp.1 j)) i
      simp only [p', Fin.cases_zero]; linarith
    · rw [Fin.sum_univ_succ]
      simp only [p', Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, hp.2]
      ring
  refine ⟨m + 1, p', X', hp', fun S hSne => ?_⟩
  rcases hSne with ⟨v₀, hv₀⟩
  let shiftY : (Fin n → Nat) → (Fin n → Nat) := fun y v => if v ∈ S then y v + 1 else 0
  have hobs0 : restrictObs X' S 0 = fun _ => 0 := by
    funext v; simp [restrictObs, X']
  have hobsS : ∀ i : Fin m, restrictObs X' S i.succ = shiftY (restrictObs X S i) := by
    intro i; funext v; simp only [restrictObs, X', shiftY, Fin.cases_succ]
    by_cases hv : v ∈ S <;> simp [hv]
  have hne0 : ∀ y : Fin n → Nat, shiftY y ≠ fun _ => 0 := by
    intro y hc
    have := congrFun hc v₀
    simp [shiftY, hv₀] at this
  have hshift_inj : Set.InjOn shiftY (Finset.univ.image (restrictObs X S) : Set (Fin n → Nat)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases Finset.mem_image.mp hy₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨i₂, _, rfl⟩
    funext v
    by_cases hv : v ∈ S
    · have := congrFun hEq v
      simp only [shiftY, hv, ↓reduceIte] at this
      omega
    · simp [restrictObs, hv]
  have himg' : Finset.univ.image (restrictObs X' S) =
      insert (fun _ => 0) ((Finset.univ.image (restrictObs X S)).image shiftY) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨idx, rfl⟩
      refine Fin.cases (Or.inl hobs0)
        (fun i => Or.inr ⟨restrictObs X S i, ⟨i, rfl⟩, (hobsS i).symm⟩) idx
    · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨0, hobs0⟩
      · exact ⟨i.succ, hobsS i⟩
  have h0not : (fun _ : Fin n => 0) ∉ (Finset.univ.image (restrictObs X S)).image shiftY := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro y _ hEq
    exact hne0 y hEq
  have hmass0 : fiberMass p' X' S (fun _ => 0) = 1 - α := by
    unfold fiberMass
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [hobs0, ↓reduceIte, p', Fin.cases_zero, Fin.cases_succ]
    have hrest : ∑ i : Fin m, (if restrictObs X' S i.succ = fun _ => 0 then α * p i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hobsS i]; simp [hne0]
    rw [hrest, add_zero]
  have hmassS : ∀ y ∈ Finset.univ.image (restrictObs X S),
      fiberMass p' X' S (shiftY y) = α * fiberMass p X S y := by
    intro y hy
    unfold fiberMass
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter, Finset.mul_sum]
    have h0ne : restrictObs X' S 0 ≠ shiftY y := by rw [hobs0]; exact (hne0 y).symm
    simp only [h0ne, ↓reduceIte, zero_add, p', Fin.cases_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hobsS i]
    have hiff : shiftY (restrictObs X S i) = shiftY y ↔ restrictObs X S i = y := by
      constructor
      · exact fun h => hshift_inj (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hy h
      · exact fun h => by rw [h]
    by_cases h1 : restrictObs X S i = y
    · simp [h1]
    · have h2 : shiftY (restrictObs X S i) ≠ shiftY y := mt hiff.mp h1
      simp [h1, h2]
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div, himg', Finset.sum_insert h0not, hmass0,
    Finset.sum_image hshift_inj]
  have hterm : ∀ y ∈ Finset.univ.image (restrictObs X S),
      Real.negMulLog (fiberMass p' X' S (shiftY y)) =
        fiberMass p X S y * Real.negMulLog α + α * Real.negMulLog (fiberMass p X S y) := by
    intro y hy
    rw [hmassS y hy]
    set q := fiberMass p X S y
    by_cases hq : q = 0
    · simp [hq]
    · have hq_pos : 0 < q := lt_of_le_of_ne (fiberMass_nonneg hp X S y) (Ne.symm hq)
      simp only [Real.negMulLog]
      rw [Real.log_mul (ne_of_gt hα0) (ne_of_gt hq_pos)]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_fiberMass_eq_one hp X S, one_mul]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]
  ring

/-- Every full-graph binary realization of a rational polymatroid `q` places `(q · : ℝ)` in
`InPairEntropyClosure G`. -/
theorem realization_to_entropy_closure {n : Nat} {G : SimpleGraph (Fin n)}
    {q : Finset (Fin n) → ℚ} (hR : Nonempty (BinRealization G Finset.univ q)) :
    InPairEntropyClosure G (fun S => (q S : ℝ)) := by
  rcases hR with ⟨R⟩
  intro ε hε
  have hcont : Filter.Tendsto (fun t : ℝ => (Real.negMulLog (1 - t) + Real.negMulLog t) / Real.log 2)
      (nhds 0) (nhds 0) := by
    have h1 : Continuous (fun t : ℝ => (Real.negMulLog (1 - t) + Real.negMulLog t) / Real.log 2) := by
      have hc : Continuous Real.negMulLog := Real.continuous_negMulLog
      exact ((hc.comp (continuous_const.sub continuous_id)).add hc).div_const _
    have hct : Filter.Tendsto (fun t : ℝ => (Real.negMulLog (1 - t) + Real.negMulLog t) / Real.log 2)
        (nhds 0) (nhds ((Real.negMulLog (1 - (0 : ℝ)) + Real.negMulLog (0 : ℝ)) / Real.log 2)) :=
      h1.continuousAt (x := (0 : ℝ))
    simpa using hct
  rw [Metric.tendsto_nhds_nhds] at hcont
  obtain ⟨δ, hδ, hδball⟩ := hcont ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk_pos : 0 < k + 1 := Nat.succ_pos k
  let Rk := R.scale (k + 1) hk_pos
  rcases uniform_functional_entropy Rk.L with ⟨m, p, X, hp, hent⟩
  let α : ℝ := 1 / ((Rk.N : ℕ) : ℝ)
  have hRkN_pos : 0 < Rk.N := Rk.hN
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (by positivity)]
    exact_mod_cast hRkN_pos
  have hα_lt_δ : α < δ := by
    dsimp only [α]
    have h1 : (1 : ℝ) < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    have h2 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : (1 : ℝ) ≤ (R.N : ℝ) := by exact_mod_cast R.hN
    have hRkN : ((Rk.N : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (R.N : ℝ) := by
      simp only [Rk, BinRealization.scale, BinRealization.ofSpace]; push_cast; rfl
    rw [div_lt_iff₀ (by positivity), hRkN]
    nlinarith
  have hH2_small : |(Real.negMulLog (1 - α) + Real.negMulLog α) / Real.log 2| < ε := by
    have hd := hδball (show dist α 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hα_lt_δ)
    rwa [Real.dist_eq, sub_zero] at hd
  rcases dilution_entropy hp X hα0 hα1 with ⟨m', p', X', hp', hdil⟩
  refine ⟨m', p', X', hp', fun S hobs => ?_⟩
  have hSne : S.Nonempty := by
    rcases hobs with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩
    · exact ⟨v, Finset.mem_singleton_self v⟩
    · exact ⟨u, Finset.mem_insert_self u {v}⟩
  rw [hdil S hSne, hent S]
  have hterm_eq : α * (Module.finrank F2 ↥(⨆ v ∈ S, Rk.L v) : ℝ) = (q S : ℝ) := by
    have hRkN_ne : ((Rk.N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hRkN_pos)
    rcases hobs with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
    · have hsup : (⨆ w ∈ ({v} : Finset (Fin n)), Rk.L w) = Rk.L v := by simp
      rw [hsup]
      have hq := Rk.dim_single v (Finset.mem_univ v)
      have hr : (Module.finrank F2 (Rk.L v) : ℝ) = ((Rk.N : ℕ) : ℝ) * (q {v} : ℝ) := by
        exact_mod_cast hq
      rw [hr]; dsimp only [α]; field_simp [hRkN_ne]
    · have hsup : (⨆ w ∈ ({u, v} : Finset (Fin n)), Rk.L w) = Rk.L u ⊔ Rk.L v := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup]
      have hq := Rk.dim_edge u (Finset.mem_univ u) v (Finset.mem_univ v) hadj
      have hr : (Module.finrank F2 ↥(Rk.L u ⊔ Rk.L v) : ℝ) = ((Rk.N : ℕ) : ℝ) * (q {u, v} : ℝ) := by
        exact_mod_cast hq
      rw [hr]; dsimp only [α]; field_simp [hRkN_ne]
  rw [hterm_eq, add_sub_cancel_right]
  exact hH2_small

end ChordalPairEntropy
