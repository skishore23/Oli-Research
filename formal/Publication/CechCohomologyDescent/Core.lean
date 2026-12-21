import Publication.CechCohomologyDescent.Spec

namespace CechCohomologyDescent

open scoped BigOperators

/-!
# Core Infrastructure for Iterated Čech Cohomology Descent

This module establishes:
1. Functoriality of `resMap` and exactness of the relative Čech connecting homomorphism:
   `gammaObs R sc em C₀ r₀ = 0 ↔ ∃ F ∈ LinearMap.ker (delta0 R sc em), F C₀ = r₀`
   (Abramsky–Mansfield–Barbosa 2012; Carù `arXiv:1807.04203`, Proposition 2.1).
2. Compatibility lifting/descent across `iterJoint` and soundness `IsCLCk → IsLC`, `IsCSC → IsSC`.
3. The 3-line functoriality replacement for Carù's `No-Z` lemma (`one_partial_standard`) over
   every nontrivial commutative ring `R`.
4. 0-cocycle projection `Z⁰(M^(1), F_R S^(1)) → Z⁰(M, F_R S)`.
5. Categorical 0-cocycle lifting (`part2_cocycle_lift`) preserving pure basis elements over
   every commutative ring `R`, and its all-depth triangle-survival corollary.
-/

/-! ### Section 1: Basic lemmas on `restrictSec`, `basis`, and `resMap` -/

lemma restrictSec_comp {sc : MeasScenario} {U V W : Finset sc.X}
    (hUV : U ⊆ V) (hVW : V ⊆ W) (s : Section sc W) :
    restrictSec hUV (restrictSec hVW s) = restrictSec (hUV.trans hVW) s := rfl

lemma restrictSec_id {sc : MeasScenario} {U : Finset sc.X} (s : Section sc U) :
    restrictSec (Finset.Subset.refl U) s = s := rfl

lemma resMap_apply' (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {U V : Finset sc.X} (h : U ⊆ V) (f : FreeMod R sc em V)
    (u : {u : Section sc U // u ∈ em.S U}) :
    resMap R sc em h f u = ∑ v : {v : Section sc V // v ∈ em.S V},
      if restrictSec h v.1 = u.1 then f v else 0 := rfl

lemma resMap_comp' (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {U V W : Finset sc.X} (hUV : U ⊆ V) (hVW : V ⊆ W) (f : FreeMod R sc em W) :
    resMap R sc em hUV (resMap R sc em hVW f) = resMap R sc em (hUV.trans hVW) f := by
  funext u
  rw [resMap_apply', resMap_apply']
  trans ∑ v : {v : Section sc V // v ∈ em.S V},
        ∑ w : {w : Section sc W // w ∈ em.S W},
          if restrictSec hUV v.1 = u.1 then
            (if restrictSec hVW w.1 = v.1 then f w else 0)
          else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [resMap_apply']
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwV : restrictSec hVW w.1 ∈ em.S V := em.presheaf hVW w.1 w.2
    rw [Finset.sum_eq_single ⟨restrictSec hVW w.1, hwV⟩]
    · simp only [↓reduceIte]; rfl
    · intro v _ hv
      have hne : restrictSec hVW w.1 ≠ v.1 := fun h => hv (Subtype.ext h.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma resMap_id (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {U : Finset sc.X} (f : FreeMod R sc em U) :
    resMap R sc em (Finset.Subset.refl U) f = f := by
  funext u
  rw [resMap_apply', Finset.sum_eq_single u]
  · simp [restrictSec_id]
  · intro v _ hv
    have hne : v.1 ≠ u.1 := fun h => hv (Subtype.ext h)
    simp [restrictSec_id, hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma resMap_basis (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {U V : Finset sc.X} (h : U ⊆ V) (v : {v : Section sc V // v ∈ em.S V}) :
    resMap R sc em h (basis R v) = basis R ⟨restrictSec h v.1, em.presheaf h v.1 v.2⟩ := by
  funext u
  rw [resMap_apply', Finset.sum_eq_single v]
  · dsimp only [basis]
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h3 (Subtype.ext h1.symm))
    · exact False.elim (h2 rfl)
    · exact False.elim (h2 rfl)
    · rename_i h4; exact False.elim (h1 (congrArg Subtype.val h4).symm)
    · rfl
  · intro w _ hw
    have hb : basis R v w = 0 := by simp [basis, hw]
    rw [hb]; split_ifs <;> rfl
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma basis_injective (R : Type) [CommRing R] [Nontrivial R]
    {sc : MeasScenario} {em : EmpiricalModel sc} {U : Finset sc.X}
    {u v : {s : Section sc U // s ∈ em.S U}}
    (h : basis R u = basis R v) : u = v := by
  have h1 := congrFun h u
  simp only [basis, ↓reduceIte] at h1
  by_contra hne
  simp only [hne, ↓reduceIte] at h1
  exact one_ne_zero h1

lemma mem_ker_delta0_iff (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    (F : CechC0 R sc em) :
    F ∈ LinearMap.ker (delta0 R sc em) ↔
      ∀ (C₁ C₂ : Ctx sc), (C₁.1 ∩ C₂.1).Nonempty →
        resMap R sc em Finset.inter_subset_left (F C₁) =
        resMap R sc em Finset.inter_subset_right (F C₂) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h C₁ C₂ hinter
    have he := congrFun h ⟨(C₁, C₂), hinter⟩
    dsimp [delta0] at he
    exact (sub_eq_zero.mp he).symm
  · intro h
    funext e
    dsimp [delta0]
    exact sub_eq_zero.mpr (h e.1.1 e.1.2 e.2).symm

lemma ker_delta0_empty_eq (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {F : CechC0 R sc em} (hF : F ∈ LinearMap.ker (delta0 R sc em)) (C₁ C₂ : Ctx sc) :
    resMap R sc em (Finset.empty_subset C₁.1) (F C₁) =
    resMap R sc em (Finset.empty_subset C₂.1) (F C₂) := by
  have hrel := sc.connected C₁.1 C₁.2 C₂.1 C₂.2
  suffices ∀ (A B : Finset sc.X) (hA : A ∈ sc.M) (hB : B ∈ sc.M),
      Relation.ReflTransGen (fun U V => U ∈ sc.M ∧ V ∈ sc.M ∧ (U ∩ V).Nonempty) A B →
      resMap R sc em (Finset.empty_subset A) (F ⟨A, hA⟩) =
      resMap R sc em (Finset.empty_subset B) (F ⟨B, hB⟩) by
    exact this C₁.1 C₂.1 C₁.2 C₂.2 hrel
  intro A B hA hB hwalk
  induction hwalk with
  | refl => rfl
  | @tail U V _ hUV ih =>
    obtain ⟨hUM, hVM, hinter⟩ := hUV
    rw [ih hUM]
    have hcomp := (mem_ker_delta0_iff R F).mp hF ⟨U, hUM⟩ ⟨V, hVM⟩ hinter
    have h1 : resMap R sc em (Finset.empty_subset U) (F ⟨U, hUM⟩) =
        resMap R sc em (Finset.empty_subset (U ∩ V))
          (resMap R sc em Finset.inter_subset_left (F ⟨U, hUM⟩)) :=
      (resMap_comp' R (Finset.empty_subset (U ∩ V)) Finset.inter_subset_left (F ⟨U, hUM⟩)).symm
    have h2 : resMap R sc em (Finset.empty_subset V) (F ⟨V, hVM⟩) =
        resMap R sc em (Finset.empty_subset (U ∩ V))
          (resMap R sc em Finset.inter_subset_right (F ⟨V, hVM⟩)) :=
      (resMap_comp' R (Finset.empty_subset (U ∩ V)) Finset.inter_subset_right (F ⟨V, hVM⟩)).symm
    rw [h1, h2, hcomp]

lemma ker_delta0_inter_eq (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {F : CechC0 R sc em} (hF : F ∈ LinearMap.ker (delta0 R sc em)) (C₁ C₂ : Ctx sc) :
    resMap R sc em Finset.inter_subset_left (F C₁) =
    resMap R sc em Finset.inter_subset_right (F C₂) := by
  by_cases hinter : (C₁.1 ∩ C₂.1).Nonempty
  · exact (mem_ker_delta0_iff R F).mp hF C₁ C₂ hinter
  · have hempty : C₁.1 ∩ C₂.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinter
    have h0 := ker_delta0_empty_eq R hF C₁ C₂
    have hcast : ∀ (U : Finset sc.X) (hU : U = ∅) (h1 : U ⊆ C₁.1) (h2 : U ⊆ C₂.1),
        resMap R sc em h1 (F C₁) = resMap R sc em h2 (F C₂) := by
      intro U hU h1 h2; subst hU; exact h0
    exact hcast (C₁.1 ∩ C₂.1) hempty Finset.inter_subset_left Finset.inter_subset_right

/-! ### Section 2: Abramsky–Mansfield–Barbosa / Carù Proposition 2.1 -/

private lemma exists_lift_to_C0' (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (r₀ : FreeMod R sc em C₀.1) :
    ∃ ω : CechC0 R sc em, ∀ C : Ctx sc,
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C.1) Finset.inter_subset_left (ω C) =
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C₀.1) Finset.inter_subset_right r₀ := by
  have hsurj : ∀ (C : Ctx sc) (u : {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)}),
      ∃ v : {v : Section sc C.1 // v ∈ em.S C.1},
        restrictSec Finset.inter_subset_left v.1 = u.1 := by
    intro C u
    obtain ⟨v, hv, hres⟩ := em.flasque C.1 C.2 Finset.inter_subset_left (Finset.Subset.refl _) u.1 u.2
    exact ⟨⟨v, hv⟩, hres⟩
  let σ : (C : Ctx sc) → {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)} →
      {v : Section sc C.1 // v ∈ em.S C.1} := fun C u => Classical.choose (hsurj C u)
  have hσ : ∀ C u, restrictSec Finset.inter_subset_left (σ C u).1 = u.1 :=
    fun C u => Classical.choose_spec (hsurj C u)
  refine ⟨fun C => ∑ u : {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)},
      (resMap R sc em Finset.inter_subset_right r₀ u) • basis R (σ C u), fun C => ?_⟩
  rw [map_sum]
  funext w
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, resMap_basis]
  rw [Finset.sum_eq_single w]
  · have heq : (⟨restrictSec Finset.inter_subset_left (σ C w).1,
        em.presheaf Finset.inter_subset_left (σ C w).1 (σ C w).2⟩ :
        {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)}) = w := Subtype.ext (hσ C w)
    simp [basis, heq]
  · intro u _ hu
    have hne : w ≠ ⟨restrictSec Finset.inter_subset_left (σ C u).1,
        em.presheaf Finset.inter_subset_left (σ C u).1 (σ C u).2⟩ :=
      fun h => hu (Subtype.ext ((congrArg Subtype.val h).trans (hσ C u))).symm
    simp [basis, hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Exactness of the relative Čech connecting homomorphism (Carù `arXiv:1807.04203`, Prop. 2.1):
`γ_{C₀}(r₀) = 0` in `Ȟ¹(M, (F_R 𝒮)_{C̃₀})` iff there exists a global 0-cocycle
`F ∈ Z⁰(M, F_R 𝒮)` with `F(C₀) = r₀`. -/
theorem gammaObs_eq_zero_iff (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (r₀ : FreeMod R sc em C₀.1) :
    gammaObs R sc em C₀ r₀ = 0 ↔
      ∃ F : CechC0 R sc em, F ∈ LinearMap.ker (delta0 R sc em) ∧ F C₀ = r₀ := by
  let ω := Classical.choose (exists_lift_to_C0' R sc em C₀ r₀)
  have hω : ∀ C : Ctx sc,
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C.1) Finset.inter_subset_left (ω C) =
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C₀.1) Finset.inter_subset_right r₀ :=
    Classical.choose_spec (exists_lift_to_C0' R sc em C₀ r₀)
  have hωC₀ : ω C₀ = r₀ := by
    have h := hω C₀
    have hself : C₀.1 ∩ C₀.1 = C₀.1 := Finset.inter_self C₀.1
    have hcast : ∀ (U : Finset sc.X) (hU : U = C₀.1) (h1 h2 : U ⊆ C₀.1),
        resMap R sc em h1 (ω C₀) = resMap R sc em h2 r₀ → ω C₀ = r₀ := by
      intro U hU h1 h2 heq
      subst hU
      simpa [resMap_id] using heq
    exact hcast (C₀.1 ∩ C₀.1) hself Finset.inter_subset_left Finset.inter_subset_right h
  have hmk : gammaObs R sc em C₀ r₀ = 0 ↔
      ∃ η ∈ RelC0 R sc em C₀, delta0 R sc em η = delta0 R sc em ω := by
    unfold gammaObs
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  rw [hmk]
  constructor
  · rintro ⟨η, hηrel, hδη⟩
    refine ⟨ω - η, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hδη, sub_self]
    · have hηC₀ : η C₀ = 0 := by
        have h := hηrel C₀
        have hself : C₀.1 ∩ C₀.1 = C₀.1 := Finset.inter_self C₀.1
        have hcast : ∀ (U : Finset sc.X) (hU : U = C₀.1) (h1 : U ⊆ C₀.1),
            resMap R sc em h1 (η C₀) = 0 → η C₀ = 0 := by
          intro U hU h1 heq
          subst hU
          simpa [resMap_id] using heq
        exact hcast (C₀.1 ∩ C₀.1) hself Finset.inter_subset_left h
      simp [hωC₀, hηC₀]
  · rintro ⟨F, hFker, hFC₀⟩
    refine ⟨ω - F, ?_, ?_⟩
    · intro C
      simp only [Pi.sub_apply, map_sub, hω C]
      have hagree := ker_delta0_inter_eq R hFker C C₀
      rw [hagree, hFC₀, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp hFker, sub_zero]

/-- Concrete characterization of `¬ IsCLC`: existence of a 0-cocycle taking value `[s₀]` at `C₀`. -/
lemma not_isCLC_iff (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) :
    ¬ IsCLC R sc em C₀ s₀ hs₀ ↔
      ∃ F : CechC0 R sc em, F ∈ LinearMap.ker (delta0 R sc em) ∧ F C₀ = basis R ⟨s₀, hs₀⟩ := by
  simp only [IsCLC, not_not, gammaObs_eq_zero_iff]

/-! ### Section 3: Ergonomic `jointScenario` / `jointModel` bridge lemmas and soundness -/

/-- Membership in `(jointModel sc em).S U` stated directly for `U : Finset (jointScenario sc).X`
to avoid `Ctx sc` vs `(jointScenario sc).X` reducibility mismatches. -/
lemma mem_jointModel_S_X {sc : MeasScenario} {em : EmpiricalModel sc}
    {U : Finset (jointScenario sc).X} {t : Section (jointScenario sc) U} :
    t ∈ (jointModel sc em).S U ↔
      (∀ C : {C : (jointScenario sc).X // C ∈ U}, t C ∈ em.S C.1.1) ∧
      (∀ C C' : {C : (jointScenario sc).X // C ∈ U},
        restrictSec Finset.inter_subset_left (t C) =
        restrictSec Finset.inter_subset_right (t C')) :=
  mem_jointModel_S sc em U t

/-- Evaluate a section `t` of `jointScenario sc` at `C ∈ U` with explicit target type `Section sc C.1`. -/
def evalJoint {sc : MeasScenario} {U : Finset (jointScenario sc).X}
    (t : Section (jointScenario sc) U) (C : Ctx sc) (hC : C ∈ U) : Section sc C.1 :=
  t ⟨C, hC⟩

/-- Construct a section of `(jointModel sc em).S {A, B}` from two compatible sections `sA, sB`. -/
lemma mk_pair_joint_mem {sc : MeasScenario} {em : EmpiricalModel sc}
    {A B : Ctx sc} (hAB : A ≠ B)
    (sA : Section sc A.1) (hsA : sA ∈ em.S A.1)
    (sB : Section sc B.1) (hsB : sB ∈ em.S B.1)
    (hagree : restrictSec Finset.inter_subset_right sB = restrictSec Finset.inter_subset_left sA) :
    ∃ (t : Section (jointScenario sc) ({(A : (jointScenario sc).X), B} : Finset (jointScenario sc).X)),
      t ∈ (jointModel sc em).S ({(A : (jointScenario sc).X), B} : Finset (jointScenario sc).X) ∧
      evalJoint t A (Finset.mem_insert_self _ _) = sA ∧
      evalJoint t B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) = sB := by
  classical
  let P : Finset (jointScenario sc).X := {(A : (jointScenario sc).X), B}
  let t : (z : {z : Ctx sc // z ∈ (P : Finset (Ctx sc))}) → Section sc z.1.1 := fun z =>
    if h : z.1 = A then h.symm ▸ sA
    else
      have h' : z.1 = B := Finset.mem_singleton.mp ((Finset.mem_insert.mp z.2).resolve_left h)
      h'.symm ▸ sB
  have htA : t ⟨A, Finset.mem_insert_self _ _⟩ = sA := by simp [t]
  have htB : t ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ = sB := by
    simp [t, hAB.symm]
  have ht_mem : (t : Section (jointScenario sc) P) ∈ (jointModel sc em).S P :=
    mem_jointModel_S_X.mpr ⟨by
      intro z; rcases z with ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with hvA | hvB
      · subst hvA; exact htA.symm ▸ hsA
      · have hvB' : v = B := Finset.mem_singleton.mp hvB
        subst hvB'; exact htB.symm ▸ hsB,
      by
      intro z₁ z₂; rcases z₁ with ⟨v₁, hv₁⟩; rcases z₂ with ⟨v₂, hv₂⟩
      rcases Finset.mem_insert.mp hv₁ with hv₁A | hv₁B <;>
      rcases Finset.mem_insert.mp hv₂ with hv₂A | hv₂B
      · subst hv₁A; subst hv₂A; rfl
      · have hv₂B' : v₂ = B := Finset.mem_singleton.mp hv₂B
        subst hv₁A; subst hv₂B'
        change restrictSec _ (t ⟨v₁, _⟩) = restrictSec _ (t ⟨v₂, _⟩)
        rw [htA, htB, hagree]
      · have hv₁B' : v₁ = B := Finset.mem_singleton.mp hv₁B
        subst hv₁B'; subst hv₂A
        change restrictSec _ (t ⟨v₁, _⟩) = restrictSec _ (t ⟨v₂, _⟩)
        rw [htB, htA]
        funext w
        have hw' : w.1 ∈ v₂.1 ∩ v₁.1 := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp w.2).2, (Finset.mem_inter.mp w.2).1⟩
        exact congrFun hagree ⟨w.1, hw'⟩
      · have hv₁B' : v₁ = B := Finset.mem_singleton.mp hv₁B
        have hv₂B' : v₂ = B := Finset.mem_singleton.mp hv₂B
        subst hv₁B'; subst hv₂B'; rfl⟩
  exact ⟨t, ht_mem, htA, htB⟩

/-- Lift a compatible family `f` on `sc` to a compatible family `f₁` on `jointScenario sc`. -/
lemma compatible_lift_one {sc : MeasScenario} {em : EmpiricalModel sc}
    {f : (C : Ctx sc) → Section sc C.1} (hf : IsCompatibleFamily sc em f) :
    ∃ f₁ : (P : Ctx (jointScenario sc)) → Section (jointScenario sc) P.1,
      IsCompatibleFamily (jointScenario sc) (jointModel sc em) f₁ ∧
      ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
        evalJoint (f₁ P) C hC = f C := by
  let f₁ : (P : Ctx (jointScenario sc)) → Section (jointScenario sc) P.1 :=
    fun _ C => f C.1
  refine ⟨f₁, ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro P
    rw [mem_jointModel_S_X]
    exact ⟨fun C => hf.1 C.1, fun C C' => hf.2 C.1 C'.1⟩
  · intro P P'
    funext x
    rfl

/-- Descend a compatible family `f₁` on `jointScenario sc` to a compatible family `f` on `sc`. -/
lemma compatible_descend_one {sc : MeasScenario} {em : EmpiricalModel sc}
    {f₁ : (P : Ctx (jointScenario sc)) → Section (jointScenario sc) P.1}
    (hf₁ : IsCompatibleFamily (jointScenario sc) (jointModel sc em) f₁) :
    ∃ f : (C : Ctx sc) → Section sc C.1,
      IsCompatibleFamily sc em f ∧
      ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
        evalJoint (f₁ P) C hC = f C := by
  have hagree : ∀ (P Q : Ctx (jointScenario sc)) (C : Ctx sc) (hCP : C ∈ P.1) (hCQ : C ∈ Q.1),
      evalJoint (f₁ P) C hCP = evalJoint (f₁ Q) C hCQ := by
    intro P Q C hCP hCQ
    exact congrFun (hf₁.2 P Q) ⟨C, Finset.mem_inter.mpr ⟨hCP, hCQ⟩⟩
  let coverOf : Ctx sc → Ctx (jointScenario sc) := fun C =>
    ⟨Classical.choose ((jointScenario sc).covers C),
     (Classical.choose_spec ((jointScenario sc).covers C)).1⟩
  have hmemCover : ∀ C : Ctx sc, (C : (jointScenario sc).X) ∈ (coverOf C).1 := fun C =>
    (Classical.choose_spec ((jointScenario sc).covers C)).2
  let f : (C : Ctx sc) → Section sc C.1 := fun C => evalJoint (f₁ (coverOf C)) C (hmemCover C)
  have hmatch : ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
      evalJoint (f₁ P) C hC = f C := fun P C hC => hagree P (coverOf C) C hC (hmemCover C)
  refine ⟨f, ⟨?_, ?_⟩, hmatch⟩
  · intro C
    exact (mem_jointModel_S_X.mp (hf₁.1 (coverOf C))).1 ⟨C, hmemCover C⟩
  · intro C C'
    by_cases hEq : C = C'
    · subst hEq; rfl
    · by_cases hinter : (C.1 ∩ C'.1).Nonempty
      · have hne1 : sc.M.card ≠ 1 := by
          intro h1
          obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
          have hC1 : C.1 = A := Finset.mem_singleton.mp (hA ▸ C.2)
          have hC2 : C'.1 = A := Finset.mem_singleton.mp (hA ▸ C'.2)
          exact hEq (Subtype.ext (hC1.trans hC2.symm))
        let pairCC' : Finset (jointScenario sc).X := {(C : (jointScenario sc).X), C'}
        have hPM : pairCC' ∈ (jointScenario sc).M :=
          (mem_jointScenario_M_of_card_ne_one hne1).mpr ⟨C, C', hEq, hinter, rfl⟩
        let P : Ctx (jointScenario sc) := ⟨pairCC', hPM⟩
        have hC : (C : (jointScenario sc).X) ∈ P.1 := Finset.mem_insert_self _ _
        have hC' : (C' : (jointScenario sc).X) ∈ P.1 :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hcomp : restrictSec Finset.inter_subset_left (evalJoint (f₁ P) C hC) =
            restrictSec Finset.inter_subset_right (evalJoint (f₁ P) C' hC') :=
          (mem_jointModel_S_X.mp (hf₁.1 P)).2 ⟨C, hC⟩ ⟨C', hC'⟩
        rw [hmatch P C hC, hmatch P C' hC'] at hcomp
        exact hcomp
      · funext x
        exact False.elim (hinter ⟨x.1, x.2⟩)

/-- Compatible families lift to every depth `k` while hitting `flatten k` on every base context. -/
lemma compatible_lift_iter (k : ℕ) {sc : MeasScenario} {em : EmpiricalModel sc}
    {f : (C : Ctx sc) → Section sc C.1} (hf : IsCompatibleFamily sc em f) :
    ∃ fk : (P : Ctx (iterJoint k ⟨sc, em⟩).1) → Section (iterJoint k ⟨sc, em⟩).1 P.1,
      IsCompatibleFamily (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 fk ∧
      ∀ C : Ctx sc, ∃ P : Ctx (iterJoint k ⟨sc, em⟩).1,
        (⟨C, f C⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ P (fk P) := by
  induction k with
  | zero =>
    refine ⟨f, hf, fun C => ⟨C, Finset.mem_singleton_self _⟩⟩
  | succ k ih =>
    obtain ⟨fk, hfk, hhit⟩ := ih
    obtain ⟨fk1, hfk1, hmatch⟩ := compatible_lift_one hfk
    refine ⟨fk1, hfk1, fun C => ?_⟩
    obtain ⟨P, hP⟩ := hhit C
    obtain ⟨Q, hQM, hPQ⟩ := (jointScenario (iterJoint k ⟨sc, em⟩).1).covers P
    refine ⟨⟨Q, hQM⟩, ?_⟩
    change (⟨C, f C⟩ : LocalSec sc) ∈ Q.attach.biUnion
      (fun D => flatten k ⟨sc, em⟩ D.1 (fk1 ⟨Q, hQM⟩ D))
    rw [Finset.mem_biUnion]
    refine ⟨⟨P, hPQ⟩, Finset.mem_attach _ _, ?_⟩
    have hm : evalJoint (fk1 ⟨Q, hQM⟩) P hPQ = fk P := hmatch ⟨Q, hQM⟩ P hPQ
    change (⟨C, f C⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ P (evalJoint (fk1 ⟨Q, hQM⟩) P hPQ)
    rw [hm]
    exact hP

/-- Any compatible family at depth `k` descends to a compatible family on `sc` capturing every
element of `flatten k P (fk P)`. -/
lemma compatible_descend_iter (k : ℕ) {sc : MeasScenario} {em : EmpiricalModel sc}
    {fk : (P : Ctx (iterJoint k ⟨sc, em⟩).1) → Section (iterJoint k ⟨sc, em⟩).1 P.1}
    (hfk : IsCompatibleFamily (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 fk) :
    ∃ f : (C : Ctx sc) → Section sc C.1,
      IsCompatibleFamily sc em f ∧
      ∀ (P : Ctx (iterJoint k ⟨sc, em⟩).1) (x : LocalSec sc),
        x ∈ flatten k ⟨sc, em⟩ P (fk P) → f x.1 = x.2 := by
  induction k with
  | zero =>
    refine ⟨fk, hfk, fun P x hx => ?_⟩
    simp only [flatten, Finset.mem_singleton] at hx
    rcases x with ⟨C, s⟩
    cases hx
    rfl
  | succ k ih =>
    obtain ⟨fk', hfk', hmatch⟩ := compatible_descend_one hfk
    obtain ⟨f, hf, hflat⟩ := ih hfk'
    refine ⟨f, hf, fun P x hx => ?_⟩
    change x ∈ P.1.attach.biUnion (fun D => flatten k ⟨sc, em⟩ D.1 (fk P D)) at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨D, _, hDx⟩ := hx
    have hm : evalJoint (fk P) D.1 D.2 = fk' D.1 := hmatch P D.1 D.2
    exact hflat D.1 x (hm ▸ hDx)

/-- Soundness of Čech cohomology at depth 0 (Carù Theorem 2.1): `CLC_R(𝒮, s₀) → LC(𝒮, s₀)`. -/
theorem isCLC_implies_isLC (R : Type) [CommRing R] {sc : MeasScenario} {em : EmpiricalModel sc}
    {C₀ : Ctx sc} {s₀ : Section sc C₀.1} {hs₀ : s₀ ∈ em.S C₀.1}
    (h : IsCLC R sc em C₀ s₀ hs₀) : IsLC sc em C₀ s₀ := by
  intro ⟨f, hf, hfC₀⟩
  apply h
  rw [gammaObs_eq_zero_iff]
  refine ⟨fun C => basis R ⟨f C, hf.1 C⟩, ?_, ?_⟩
  · rw [mem_ker_delta0_iff]
    intro C₁ C₂ _
    rw [resMap_basis, resMap_basis]
    congr 1
    exact Subtype.ext (hf.2 C₁ C₂)
  · dsimp only
    have hEq : (⟨f C₀, hf.1 C₀⟩ : {s : Section sc C₀.1 // s ∈ em.S C₀.1}) = ⟨s₀, hs₀⟩ :=
      Subtype.ext hfC₀
    rw [hEq]

/-- Soundness of iterated Čech cohomology (Carù Theorem 7.0): `CLC_R^{(k)}(𝒮, s₀) → LC(𝒮, s₀)`. -/
theorem isCLCk_implies_isLC (R : Type) [CommRing R] (k : ℕ) {sc : MeasScenario}
    {em : EmpiricalModel sc} {C₀ : Ctx sc} {s₀ : Section sc C₀.1}
    (h : IsCLCk R k sc em C₀ s₀) : IsLC sc em C₀ s₀ := by
  intro ⟨f, hf, hfC₀⟩
  obtain ⟨fk, hfk, hhit⟩ := compatible_lift_iter k hf
  obtain ⟨P, hP⟩ := hhit C₀
  rw [hfC₀] at hP
  have hclc := h P (fk P) (hfk.1 P) hP
  exact isCLC_implies_isLC R hclc ⟨fk, hfk, rfl⟩

/-- Soundness for strong contextuality: `CSC_R(𝒮^{(k)}) → SC(𝒮)`. -/
theorem isCSC_iterJoint_implies_isSC (R : Type) [CommRing R] (k : ℕ) {sc : MeasScenario}
    {em : EmpiricalModel sc}
    (h : IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) :
    IsSC sc em := by
  intro C₀ s₀ _
  exact isCLCk_implies_isLC R k (fun P t ht _ => h P t ht)

/-- Helper: every section `t ∈ S^{(k)}(P)` has a nonempty `flatten k P t` consisting of valid
sections of `em`. -/
lemma flatten_nonempty_and_mem (k : ℕ) {sc : MeasScenario} {em : EmpiricalModel sc}
    (P : Ctx (iterJoint k ⟨sc, em⟩).1) (t : Section (iterJoint k ⟨sc, em⟩).1 P.1)
    (ht : t ∈ (iterJoint k ⟨sc, em⟩).2.S P.1) :
    (flatten k ⟨sc, em⟩ P t).Nonempty ∧
    ∀ x ∈ flatten k ⟨sc, em⟩ P t, x.2 ∈ em.S x.1.1 := by
  induction k with
  | zero =>
    refine ⟨⟨⟨P, t⟩, Finset.mem_singleton_self _⟩, fun x hx => ?_⟩
    simp only [flatten, Finset.mem_singleton] at hx
    rcases x with ⟨C, s⟩
    cases hx
    exact ht
  | succ k ih =>
    obtain ⟨C, hCP⟩ := (iterJoint (k + 1) ⟨sc, em⟩).1.nonempty_ctx P.1 P.2
    have hmem := mem_jointModel_S_X.mp ht
    have hC := ih C (t ⟨C, hCP⟩) (hmem.1 ⟨C, hCP⟩)
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hC.1
      refine ⟨x, ?_⟩
      change x ∈ P.1.attach.biUnion (fun D => flatten k ⟨sc, em⟩ D.1 (t D))
      rw [Finset.mem_biUnion]
      exact ⟨⟨C, hCP⟩, Finset.mem_attach _ _, hx⟩
    · intro x hx
      change x ∈ P.1.attach.biUnion (fun D => flatten k ⟨sc, em⟩ D.1 (t D)) at hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨D, _, hDx⟩ := hx
      exact (ih D.1 (t D) (hmem.1 D)).2 x hDx

/-! ### Section 4: The 3-line functoriality lemma replacing Carù's `No-Z` algorithm -/

/-- Projection `F_R(𝒮^{(1)}(P)) →ₗ[R] F_R(𝒮(C))` along a context `C ∈ P`. -/
noncomputable def projJointFreeMod (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} (C : Ctx sc) (hC : C ∈ P) :
    FreeMod R (jointScenario sc) (jointModel sc em) P →ₗ[R] FreeMod R sc em C.1 where
  toFun f s := ∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
    if evalJoint t.1 C hC = s.1 then f t else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  map_smul' r f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp

lemma projJointFreeMod_apply (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} (C : Ctx sc) (hC : C ∈ P)
    (f : FreeMod R (jointScenario sc) (jointModel sc em) P)
    (s : {s : Section sc C.1 // s ∈ em.S C.1}) :
    projJointFreeMod R sc em C hC f s =
      ∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
        if evalJoint t.1 C hC = s.1 then f t else 0 := rfl

/-- `singletonEquivFreeMod` composes with `projJointFreeMod` to equal `resMap` onto `{C}`. -/
lemma singletonEquivFreeMod_projJointFreeMod (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} (C : Ctx sc) (hC : C ∈ P)
    (f : FreeMod R (jointScenario sc) (jointModel sc em) P) :
    singletonEquivFreeMod R sc em C (projJointFreeMod R sc em C hC f) =
    resMap R (jointScenario sc) (jointModel sc em)
      (Finset.singleton_subset_iff.mpr hC) f := by
  funext u
  dsimp [singletonEquivFreeMod]
  rw [projJointFreeMod_apply, resMap_apply']
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff : evalJoint t.1 C hC = u.1 ⟨C, Finset.mem_singleton_self C⟩ ↔
      restrictSec (Finset.singleton_subset_iff.mpr hC) t.1 = u.1 := by
    constructor
    · intro h
      funext x
      rcases x with ⟨v, hv⟩
      obtain rfl := Finset.mem_singleton.mp hv
      exact h
    · intro h
      exact congrFun h ⟨C, Finset.mem_singleton_self C⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · rfl

/-- `singletonEquivFreeMod` is injective. -/
lemma singletonEquivFreeMod_injective (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc) (C : Ctx sc) :
    Function.Injective (singletonEquivFreeMod R sc em C) := by
  intro f g hfg
  funext s
  let ts : Section (jointScenario sc) ({C} : Finset (Ctx sc)) :=
    fun x => (Finset.mem_singleton.mp x.2).symm ▸ s.1
  have hts : ts ∈ (jointModel sc em).S ({C} : Finset (Ctx sc)) := by
    rw [mem_jointModel_S]
    refine ⟨?_, ?_⟩
    · intro x; rcases x with ⟨v, hv⟩; obtain rfl := Finset.mem_singleton.mp hv; exact s.2
    · intro x y; rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
      obtain rfl := Finset.mem_singleton.mp hx; obtain rfl := Finset.mem_singleton.mp hy; rfl
  exact congrFun hfg ⟨ts, hts⟩

/-- Projection of a pure basis element `basis t` yields `basis (evalJoint t C hC)`. -/
lemma projJointFreeMod_basis (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} (C : Ctx sc) (hC : C ∈ P)
    (t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P}) :
    projJointFreeMod R sc em C hC (basis R t) =
      basis R ⟨evalJoint t.1 C hC, (mem_jointModel_S_X.mp t.2).1 ⟨C, hC⟩⟩ := by
  funext s
  rw [projJointFreeMod_apply, Finset.sum_eq_single t]
  · dsimp only [basis]
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h3 (Subtype.ext h1.symm))
    · exact False.elim (h2 rfl)
    · exact False.elim (h2 rfl)
    · rename_i h4; exact False.elim (h1 (congrArg Subtype.val h4).symm)
    · rfl
  · intro w _ hw
    have hb : basis R t w = 0 := by simp [basis, hw]
    rw [hb]; split_ifs <;> rfl
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- **Functoriality on a fiber product (universal replacement for Carù's No-Z algorithm):**
for ANY commutative ring `R`, any `f ∈ F_R(𝒮^{(1)}(P))` with `C₁, C₂ ∈ P`, projecting `f` to `C₁`
and restricting to `C₁ ∩ C₂` equals projecting `f` to `C₂` and restricting to `C₁ ∩ C₂`. -/
theorem resMap_joint_inter_eq (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} {C₁ C₂ : Ctx sc} (hC₁ : C₁ ∈ P) (hC₂ : C₂ ∈ P)
    (f : FreeMod R (jointScenario sc) (jointModel sc em) P) :
    resMap R sc em Finset.inter_subset_left (projJointFreeMod R sc em C₁ hC₁ f) =
    resMap R sc em Finset.inter_subset_right (projJointFreeMod R sc em C₂ hC₂ f) := by
  funext u
  rw [resMap_apply', resMap_apply']
  have hsum : ∀ (C : Ctx sc) (hC : C ∈ P) (hsub : C₁.1 ∩ C₂.1 ⊆ C.1),
      (∑ s : {s : Section sc C.1 // s ∈ em.S C.1},
        if restrictSec hsub s.1 = u.1 then projJointFreeMod R sc em C hC f s else 0) =
      ∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
        if restrictSec hsub (evalJoint t.1 C hC) = u.1 then f t else 0 := by
    intro C hC hsub
    trans ∑ s : {s : Section sc C.1 // s ∈ em.S C.1},
          ∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
            if restrictSec hsub s.1 = u.1 then
              (if evalJoint t.1 C hC = s.1 then f t else 0)
            else 0
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [projJointFreeMod_apply]
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have htC : evalJoint t.1 C hC ∈ em.S C.1 := (mem_jointModel_S_X.mp t.2).1 ⟨C, hC⟩
      rw [Finset.sum_eq_single ⟨evalJoint t.1 C hC, htC⟩]
      · simp only [↓reduceIte]
      · intro s _ hs
        have hne : evalJoint t.1 C hC ≠ s.1 := fun h => hs (Subtype.ext h.symm)
        simp only [hne, ↓reduceIte, ite_self]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum C₁ hC₁ Finset.inter_subset_left, hsum C₂ hC₂ Finset.inter_subset_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hagree : restrictSec Finset.inter_subset_left (evalJoint t.1 C₁ hC₁) =
      restrictSec Finset.inter_subset_right (evalJoint t.1 C₂ hC₂) :=
    (mem_jointModel_S_X.mp t.2).2 ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  rw [hagree]

/-- **3-line arbitrary-ring No-Z / 1-partial standardness lemma:**
if `R` is ANY nontrivial commutative ring and `f ∈ F_R(𝒮^{(1)}(P))` (with `C₁, C₂ ∈ P`) projects
to pure basis elements `[s₁]` at `C₁` and `[s₂]` at `C₂`, then `s₁` and `s₂` agree on `C₁ ∩ C₂`. -/
theorem one_partial_standard (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    {P : Finset (jointScenario sc).X} {C₁ C₂ : Ctx sc} (hC₁ : C₁ ∈ P) (hC₂ : C₂ ∈ P)
    (f : FreeMod R (jointScenario sc) (jointModel sc em) P)
    (s₁ : {s : Section sc C₁.1 // s ∈ em.S C₁.1})
    (s₂ : {s : Section sc C₂.1 // s ∈ em.S C₂.1})
    (h₁ : projJointFreeMod R sc em C₁ hC₁ f = basis R s₁)
    (h₂ : projJointFreeMod R sc em C₂ hC₂ f = basis R s₂) :
    restrictSec Finset.inter_subset_left s₁.1 = restrictSec Finset.inter_subset_right s₂.1 := by
  have heq := resMap_joint_inter_eq R sc em hC₁ hC₂ f
  rw [h₁, h₂, resMap_basis, resMap_basis] at heq
  exact congrArg Subtype.val (basis_injective R heq)

/-! ### Section 5: 0-cocycle projection `Z⁰(M^(1), F_R S^(1)) → Z⁰(M, F_R S)` -/

/-- Project a 0-cocycle `F₁` on `jointScenario sc` down to a 0-cocycle `F` on `sc`. -/
lemma project_cocycle (R : Type) [CommRing R] (sc : MeasScenario) (em : EmpiricalModel sc)
    {F₁ : CechC0 R (jointScenario sc) (jointModel sc em)}
    (hF₁ : F₁ ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em))) :
    ∃ F : CechC0 R sc em,
      F ∈ LinearMap.ker (delta0 R sc em) ∧
      ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
        projJointFreeMod R sc em C hC (F₁ P) = F C := by
  have hagree : ∀ (P Q : Ctx (jointScenario sc)) (C : Ctx sc) (hCP : C ∈ P.1) (hCQ : C ∈ Q.1),
      projJointFreeMod R sc em C hCP (F₁ P) = projJointFreeMod R sc em C hCQ (F₁ Q) := by
    intro P Q C hCP hCQ
    apply singletonEquivFreeMod_injective R sc em C
    rw [singletonEquivFreeMod_projJointFreeMod, singletonEquivFreeMod_projJointFreeMod]
    have hPQ := ker_delta0_inter_eq R hF₁ P Q
    have hsub : ({(C : (jointScenario sc).X)} : Finset (jointScenario sc).X) ⊆ P.1 ∩ Q.1 :=
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hCP, hCQ⟩)
    have h1 := resMap_comp' R hsub Finset.inter_subset_left (F₁ P)
    have h2 := resMap_comp' R hsub Finset.inter_subset_right (F₁ Q)
    have h1' : resMap R (jointScenario sc) (jointModel sc em)
        (Finset.singleton_subset_iff.mpr hCP) (F₁ P) =
        resMap R (jointScenario sc) (jointModel sc em) hsub
          (resMap R (jointScenario sc) (jointModel sc em) Finset.inter_subset_left (F₁ P)) := h1.symm
    have h2' : resMap R (jointScenario sc) (jointModel sc em)
        (Finset.singleton_subset_iff.mpr hCQ) (F₁ Q) =
        resMap R (jointScenario sc) (jointModel sc em) hsub
          (resMap R (jointScenario sc) (jointModel sc em) Finset.inter_subset_right (F₁ Q)) := h2.symm
    rw [h1', h2', hPQ]
  let coverOf : Ctx sc → Ctx (jointScenario sc) := fun C =>
    ⟨Classical.choose ((jointScenario sc).covers C),
     (Classical.choose_spec ((jointScenario sc).covers C)).1⟩
  have hmemCover : ∀ C : Ctx sc, (C : (jointScenario sc).X) ∈ (coverOf C).1 := fun C =>
    (Classical.choose_spec ((jointScenario sc).covers C)).2
  let F : CechC0 R sc em := fun C => projJointFreeMod R sc em C (hmemCover C) (F₁ (coverOf C))
  have hmatch : ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
      projJointFreeMod R sc em C hC (F₁ P) = F C :=
    fun P C hC => hagree P (coverOf C) C hC (hmemCover C)
  refine ⟨F, ?_, hmatch⟩
  rw [mem_ker_delta0_iff]
  intro C₁ C₂ hinter
  by_cases hEq : C₁ = C₂
  · subst hEq; rfl
  · have hne1 : sc.M.card ≠ 1 := by
      intro h1
      obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
      have h1' : C₁.1 = A := Finset.mem_singleton.mp (hA ▸ C₁.2)
      have h2' : C₂.1 = A := Finset.mem_singleton.mp (hA ▸ C₂.2)
      exact hEq (Subtype.ext (h1'.trans h2'.symm))
    let pair12 : Finset (jointScenario sc).X := {(C₁ : (jointScenario sc).X), C₂}
    have hPM : pair12 ∈ (jointScenario sc).M :=
      (mem_jointScenario_M_of_card_ne_one hne1).mpr ⟨C₁, C₂, hEq, hinter, rfl⟩
    let P : Ctx (jointScenario sc) := ⟨pair12, hPM⟩
    have hC₁ : (C₁ : (jointScenario sc).X) ∈ P.1 := Finset.mem_insert_self _ _
    have hC₂ : (C₂ : (jointScenario sc).X) ∈ P.1 :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [← hmatch P C₁ hC₁, ← hmatch P C₂ hC₂]
    exact resMap_joint_inter_eq R sc em hC₁ hC₂ (F₁ P)

/-! ### Section 6: Categorical 0-cocycle lifting preserving pure basis elements (Part 2) -/

/-- Division-free pivot (rank-≤ 2) matrix coupling over any commutative ring `R`:
given nonempty finite types `α, β` and weights `r : α → R`, `c : β → R` with equal totals
`∑ a, r a = ∑ b, c b`, there exists `W : α → β → R` supported on row `a₀` and column `b₀`
with exact row sums `r` and column sums `c`. -/
private lemma exists_ring_coupling {R : Type} [CommRing R]
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (r : α → R) (c : β → R)
    (htot : (∑ a : α, r a) = ∑ b : β, c b) :
    ∃ W : α → β → R,
      (∀ a, (∑ b : β, W a b) = r a) ∧
      (∀ b, (∑ a : α, W a b) = c b) := by
  let S : R := ∑ a : α, r a
  let W : α → β → R := fun a b =>
    if a = a₀ then
      if b = b₀ then r a₀ + c b₀ - S else c b
    else
      if b = b₀ then r a else 0
  refine ⟨W, ?_, ?_⟩
  · intro a
    by_cases ha : a = a₀
    · rw [ha]
      dsimp [W]
      simp only [↓reduceIte]
      have hsplit : (∑ b : β, if b = b₀ then r a₀ + c b₀ - S else c b) =
          (r a₀ + c b₀ - S) + ∑ b ∈ Finset.univ.erase b₀, c b := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun b hb => ?_
          simp [(Finset.mem_erase.mp hb).1]
      have htot' : c b₀ + ∑ b ∈ Finset.univ.erase b₀, c b = S := by
        rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ b₀)]
        exact htot.symm
      rw [hsplit]
      calc (r a₀ + c b₀ - S) + ∑ b ∈ Finset.univ.erase b₀, c b
          = r a₀ + (c b₀ + ∑ b ∈ Finset.univ.erase b₀, c b) - S := by abel
        _ = r a₀ + S - S := by rw [htot']
        _ = r a₀ := by abel
    · dsimp [W]
      simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro b
    by_cases hb : b = b₀
    · rw [hb]
      dsimp [W]
      simp only [↓reduceIte]
      have hsplit : (∑ a : α, if a = a₀ then r a₀ + c b₀ - S else r a) =
          (r a₀ + c b₀ - S) + ∑ a ∈ Finset.univ.erase a₀, r a := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun a ha => ?_
          simp [(Finset.mem_erase.mp ha).1]
      have htot' : r a₀ + ∑ a ∈ Finset.univ.erase a₀, r a = S :=
        Finset.add_sum_erase Finset.univ r (Finset.mem_univ a₀)
      rw [hsplit]
      calc (r a₀ + c b₀ - S) + ∑ a ∈ Finset.univ.erase a₀, r a
          = c b₀ + (r a₀ + ∑ a ∈ Finset.univ.erase a₀, r a) - S := by abel
        _ = c b₀ + S - S := by rw [htot']
        _ = c b₀ := by abel
    · dsimp [W]
      simp only [hb, ↓reduceIte]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Fiberwise lifting of a compatible pair `(fA, fB)` on `{A, B}` to `FreeMod R (jointModel) {A, B}`. -/
private lemma exists_pair_lift (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    {A B : Ctx sc} (hAB : A ≠ B)
    (fA : FreeMod R sc em A.1) (fB : FreeMod R sc em B.1)
    (hagree : resMap R sc em Finset.inter_subset_left fA =
              resMap R sc em Finset.inter_subset_right fB) :
    let P : Finset (jointScenario sc).X := {(A : (jointScenario sc).X), B}
    ∃ g : FreeMod R (jointScenario sc) (jointModel sc em) P,
      projJointFreeMod R sc em A (Finset.mem_insert_self _ _) g = fA ∧
      projJointFreeMod R sc em B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) g = fB := by
  classical
  intro P
  let I : Finset sc.X := A.1 ∩ B.1
  let Xr (r : {u : Section sc I // u ∈ em.S I}) :=
    {s : {s : Section sc A.1 // s ∈ em.S A.1} // restrictSec Finset.inter_subset_left s.1 = r.1}
  let Yr (r : {u : Section sc I // u ∈ em.S I}) :=
    {t : {t : Section sc B.1 // t ∈ em.S B.1} // restrictSec Finset.inter_subset_right t.1 = r.1}
  have hW : ∀ r : {u : Section sc I // u ∈ em.S I},
      ∃ W : Xr r → Yr r → R,
        (∀ x : Xr r, (∑ y : Yr r, W x y) = fA x.1) ∧
        (∀ y : Yr r, (∑ x : Xr r, W x y) = fB y.1) := by
    intro r
    obtain ⟨s₀, hs₀, hs₀r⟩ := em.flasque A.1 A.2 Finset.inter_subset_left (Finset.Subset.refl _) r.1 r.2
    obtain ⟨t₀, ht₀, ht₀r⟩ := em.flasque B.1 B.2 Finset.inter_subset_right (Finset.Subset.refl _) r.1 r.2
    have htot : (∑ x : Xr r, fA x.1) = ∑ y : Yr r, fB y.1 := by
      have hA : (∑ x : Xr r, fA x.1) = resMap R sc em Finset.inter_subset_left fA r := by
        rw [resMap_apply', ← Finset.sum_filter]
        refine Finset.sum_bij (fun (x : Xr r) _ => x.1)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun s hs => ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hB : (∑ y : Yr r, fB y.1) = resMap R sc em Finset.inter_subset_right fB r := by
        rw [resMap_apply', ← Finset.sum_filter]
        refine Finset.sum_bij (fun (y : Yr r) _ => y.1)
          (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun t ht => ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hA, hB, hagree]
    exact exists_ring_coupling
      (⟨⟨s₀, hs₀⟩, hs₀r⟩ : Xr r) (⟨⟨t₀, ht₀⟩, ht₀r⟩ : Yr r)
      (fun (x : Xr r) => fA x.1) (fun (y : Yr r) => fB y.1) htot
  let W : (r : {u : Section sc I // u ∈ em.S I}) → Xr r → Yr r → R :=
    fun r => Classical.choose (hW r)
  have hW_row : ∀ r x, (∑ y : Yr r, W r x y) = fA x.1 :=
    fun r => (Classical.choose_spec (hW r)).1
  have hW_col : ∀ r y, (∑ x : Xr r, W r x y) = fB y.1 :=
    fun r => (Classical.choose_spec (hW r)).2
  have hA_in : (A : (jointScenario sc).X) ∈ P := Finset.mem_insert_self _ _
  have hB_in : (B : (jointScenario sc).X) ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let g : FreeMod R (jointScenario sc) (jointModel sc em) P := fun t =>
    let sA : {s : Section sc A.1 // s ∈ em.S A.1} :=
      ⟨evalJoint t.1 A hA_in, (mem_jointModel_S_X.mp t.2).1 ⟨A, hA_in⟩⟩
    let sB : {s : Section sc B.1 // s ∈ em.S B.1} :=
      ⟨evalJoint t.1 B hB_in, (mem_jointModel_S_X.mp t.2).1 ⟨B, hB_in⟩⟩
    let r : {u : Section sc I // u ∈ em.S I} :=
      ⟨restrictSec Finset.inter_subset_left sA.1, em.presheaf Finset.inter_subset_left sA.1 sA.2⟩
    have hmatchB : restrictSec Finset.inter_subset_right sB.1 = r.1 :=
      ((mem_jointModel_S_X.mp t.2).2 ⟨A, hA_in⟩ ⟨B, hB_in⟩).symm
    W r ⟨sA, rfl⟩ ⟨sB, hmatchB⟩
  have hmk : ∀ (r : {u : Section sc I // u ∈ em.S I}) (x : Xr r) (y : Yr r),
      ∃ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
        evalJoint t.1 A hA_in = x.1.1 ∧ evalJoint t.1 B hB_in = y.1.1 := by
    intro r x y
    obtain ⟨t, ht_mem, htA, htB⟩ := mk_pair_joint_mem hAB x.1.1 x.1.2 y.1.1 y.1.2 (y.2.trans x.2.symm)
    exact ⟨⟨t, ht_mem⟩, htA, htB⟩
  have ht_ext : ∀ (t₁ t₂ : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P}),
      evalJoint t₁.1 A hA_in = evalJoint t₂.1 A hA_in →
      evalJoint t₁.1 B hB_in = evalJoint t₂.1 B hB_in → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂
    apply Subtype.ext; funext z; rcases z with ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact h₁
    · obtain rfl := Finset.mem_singleton.mp hvB; exact h₂
  have hW_congr : ∀ {r₁ r₂ : {u : Section sc I // u ∈ em.S I}} (_ : r₁ = r₂)
      (x₁ : Xr r₁) (x₂ : Xr r₂) (y₁ : Yr r₁) (y₂ : Yr r₂),
      x₁.1 = x₂.1 → y₁.1 = y₂.1 → W r₁ x₁ y₁ = W r₂ x₂ y₂ := by
    rintro r _ rfl x₁ x₂ y₁ y₂ hx hy
    cases Subtype.ext hx; cases Subtype.ext hy; rfl
  refine ⟨g, ?_, ?_⟩
  · funext s
    change (∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
      if evalJoint t.1 A hA_in = s.1 then g t else 0) = fA s
    rw [← Finset.sum_filter]
    let r : {u : Section sc I // u ∈ em.S I} :=
      ⟨restrictSec Finset.inter_subset_left s.1, em.presheaf Finset.inter_subset_left s.1 s.2⟩
    rw [← hW_row r ⟨s, rfl⟩]
    refine Finset.sum_bij
      (fun t ht =>
        let sB : {s : Section sc B.1 // s ∈ em.S B.1} :=
          ⟨evalJoint t.1 B hB_in, (mem_jointModel_S_X.mp t.2).1 ⟨B, hB_in⟩⟩
        ⟨sB, by
          have hcomp : restrictSec Finset.inter_subset_right (evalJoint t.1 B hB_in) =
              restrictSec Finset.inter_subset_left (evalJoint t.1 A hA_in) :=
            ((mem_jointModel_S_X.mp t.2).2 ⟨A, hA_in⟩ ⟨B, hB_in⟩).symm
          have hts : evalJoint t.1 A hA_in = s.1 := (Finset.mem_filter.mp ht).2
          simpa [r, sB, hts] using hcomp⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have hA₁ : evalJoint t₁.1 A hA_in = s.1 := (Finset.mem_filter.mp ht₁).2
        have hA₂ : evalJoint t₂.1 A hA_in = s.1 := (Finset.mem_filter.mp ht₂).2
        have hB₁₂ : evalJoint t₁.1 B hB_in = evalJoint t₂.1 B hB_in :=
          congrArg (fun z : Yr r => z.1.1) heq
        exact ht_ext t₁ t₂ (hA₁.trans hA₂.symm) hB₁₂)
      (fun y _ => by
        obtain ⟨t, htA, htB⟩ := hmk r ⟨s, rfl⟩ y
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA⟩, ?_⟩
        exact Subtype.ext (Subtype.ext htB))
      (fun t ht => by
        have hts : evalJoint t.1 A hA_in = s.1 := (Finset.mem_filter.mp ht).2
        dsimp only [g]
        exact hW_congr (Subtype.ext (congrArg (restrictSec Finset.inter_subset_left) hts))
          _ _ _ _ (Subtype.ext hts) rfl)
  · funext s
    change (∑ t : {t : Section (jointScenario sc) P // t ∈ (jointModel sc em).S P},
      if evalJoint t.1 B hB_in = s.1 then g t else 0) = fB s
    rw [← Finset.sum_filter]
    let r : {u : Section sc I // u ∈ em.S I} :=
      ⟨restrictSec Finset.inter_subset_right s.1, em.presheaf Finset.inter_subset_right s.1 s.2⟩
    rw [← hW_col r ⟨s, rfl⟩]
    refine Finset.sum_bij
      (fun t ht =>
        let sA : {s : Section sc A.1 // s ∈ em.S A.1} :=
          ⟨evalJoint t.1 A hA_in, (mem_jointModel_S_X.mp t.2).1 ⟨A, hA_in⟩⟩
        ⟨sA, by
          have hcomp : restrictSec Finset.inter_subset_left (evalJoint t.1 A hA_in) =
              restrictSec Finset.inter_subset_right (evalJoint t.1 B hB_in) :=
            (mem_jointModel_S_X.mp t.2).2 ⟨A, hA_in⟩ ⟨B, hB_in⟩
          have hts : evalJoint t.1 B hB_in = s.1 := (Finset.mem_filter.mp ht).2
          simpa [r, sA, hts] using hcomp⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have hB₁ : evalJoint t₁.1 B hB_in = s.1 := (Finset.mem_filter.mp ht₁).2
        have hB₂ : evalJoint t₂.1 B hB_in = s.1 := (Finset.mem_filter.mp ht₂).2
        have hA₁₂ : evalJoint t₁.1 A hA_in = evalJoint t₂.1 A hA_in :=
          congrArg (fun z : Xr r => z.1.1) heq
        exact ht_ext t₁ t₂ hA₁₂ (hB₁.trans hB₂.symm))
      (fun x _ => by
        obtain ⟨t, htA, htB⟩ := hmk r x ⟨s, rfl⟩
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htB⟩, ?_⟩
        exact Subtype.ext (Subtype.ext htA))
      (fun t ht => by
        have hts : evalJoint t.1 B hB_in = s.1 := (Finset.mem_filter.mp ht).2
        have hcomp : restrictSec Finset.inter_subset_left (evalJoint t.1 A hA_in) =
            restrictSec Finset.inter_subset_right (evalJoint t.1 B hB_in) :=
          (mem_jointModel_S_X.mp t.2).2 ⟨A, hA_in⟩ ⟨B, hB_in⟩
        dsimp only [g]
        exact hW_congr (Subtype.ext (hcomp.trans (by rw [hts]))) _ _ _ _ rfl (Subtype.ext hts))

/-- **Part 2 — Categorical 0-cocycle lifting theorem:**
For every commutative ring `R`, every `F ∈ Z⁰(M, F_R 𝒮)` lifts to `F₁ ∈ Z⁰(M^(1), F_R 𝒮^(1))`
projecting back to `F` on every context `C ∈ P` and preserving pure basis elements whenever
every `C ∈ P` carries a pure basis element. -/
theorem part2_cocycle_lift (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (F : CechC0 R sc em) (hF : F ∈ LinearMap.ker (delta0 R sc em)) :
    ∃ (F₁ : CechC0 R (jointScenario sc) (jointModel sc em)),
      F₁ ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em)) ∧
      (∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
        resMap R (jointScenario sc) (jointModel sc em)
          (Finset.singleton_subset_iff.mpr hC) (F₁ P) =
        singletonEquivFreeMod R sc em C (F C)) ∧
      (∀ (P : Ctx (jointScenario sc))
         (s : Section (jointScenario sc) P.1) (hs : s ∈ (jointModel sc em).S P.1),
        (∀ (C : {C : Ctx sc // C ∈ P.1}),
          F C.1 = basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩) →
        F₁ P = basis R ⟨s, hs⟩) := by
  classical
  have hctx : ∀ P : Ctx (jointScenario sc),
      ∃ g : FreeMod R (jointScenario sc) (jointModel sc em) P.1,
        (∀ (C : Ctx sc) (hC : C ∈ P.1),
          projJointFreeMod R sc em C hC g = F C) ∧
        (∀ (s : Section (jointScenario sc) P.1) (hs : s ∈ (jointModel sc em).S P.1),
          (∀ (C : {C : Ctx sc // C ∈ P.1}),
            F C.1 = basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩) →
          g = basis R ⟨s, hs⟩) := by
    intro P
    by_cases hpure : ∃ (s : Section (jointScenario sc) P.1) (hs : s ∈ (jointModel sc em).S P.1),
        ∀ (C : {C : Ctx sc // C ∈ P.1}),
          F C.1 = basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩
    · obtain ⟨s, hs, hFs⟩ := hpure
      refine ⟨basis R ⟨s, hs⟩, ?_, ?_⟩
      · intro C hC
        rw [projJointFreeMod_basis R sc em C hC ⟨s, hs⟩]
        exact (hFs ⟨C, hC⟩).symm
      · intro s' hs' hFs'
        by_cases hnt : Nontrivial R
        · congr 1
          apply Subtype.ext
          funext C
          have heq : basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩ =
              basis R ⟨s' C, ((mem_jointModel_S sc em P.1 s').mp hs').1 C⟩ :=
            (hFs C).symm.trans (hFs' C)
          exact congrArg Subtype.val (@basis_injective R _ hnt _ _ _ _ _ heq)
        · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
          funext _; exact Subsingleton.elim _ _
    · have hlift : ∃ g : FreeMod R (jointScenario sc) (jointModel sc em) P.1,
          ∀ (C : Ctx sc) (hC : C ∈ P.1), projJointFreeMod R sc em C hC g = F C := by
        by_cases h1 : sc.M.card = 1
        · obtain ⟨A, hPeq⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp P.2
          have hPeq' : P.1 = ({(A : (jointScenario sc).X)} : Finset (jointScenario sc).X) := hPeq
          rcases P with ⟨Pval, hPM⟩
          dsimp only at hPeq'
          subst hPeq'
          refine ⟨singletonEquivFreeMod R sc em A (F A), fun C hC => ?_⟩
          have hCA : C = A := Finset.mem_singleton.mp hC
          subst hCA
          apply singletonEquivFreeMod_injective R sc em C
          rw [singletonEquivFreeMod_projJointFreeMod]
          exact resMap_id R (singletonEquivFreeMod R sc em C (F C))
        · obtain ⟨A, B, hAB, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp P.2
          have hPeq' : P.1 = ({(A : (jointScenario sc).X), B} : Finset (jointScenario sc).X) := hPeq
          rcases P with ⟨Pval, hPM⟩
          dsimp only at hPeq'
          subst hPeq'
          have hagree := ker_delta0_inter_eq R hF A B
          obtain ⟨g, hgA, hgB⟩ := exists_pair_lift R sc em hAB (F A) (F B) hagree
          refine ⟨g, fun C hC => ?_⟩
          rcases Finset.mem_insert.mp hC with hCA | hCB
          · subst hCA; exact hgA
          · have hCB' : C = B := Finset.mem_singleton.mp hCB
            subst hCB'; exact hgB
      obtain ⟨g, hg⟩ := hlift
      exact ⟨g, hg, fun s hs hFs => False.elim (hpure ⟨s, hs, hFs⟩)⟩
  let F₁ : CechC0 R (jointScenario sc) (jointModel sc em) := fun P => Classical.choose (hctx P)
  have hF₁_proj : ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
      projJointFreeMod R sc em C hC (F₁ P) = F C :=
    fun P => (Classical.choose_spec (hctx P)).1
  have hF₁_res : ∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
      resMap R (jointScenario sc) (jointModel sc em)
        (Finset.singleton_subset_iff.mpr hC) (F₁ P) =
      singletonEquivFreeMod R sc em C (F C) := by
    intro P C hC
    rw [← singletonEquivFreeMod_projJointFreeMod R sc em C hC, hF₁_proj P C hC]
  have hF₁_pure : ∀ (P : Ctx (jointScenario sc))
      (s : Section (jointScenario sc) P.1) (hs : s ∈ (jointModel sc em).S P.1),
      (∀ (C : {C : Ctx sc // C ∈ P.1}),
        F C.1 = basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩) →
      F₁ P = basis R ⟨s, hs⟩ :=
    fun P => (Classical.choose_spec (hctx P)).2
  refine ⟨F₁, ?_, hF₁_res, hF₁_pure⟩
  rw [mem_ker_delta0_iff]
  intro P₁ P₂ hinter
  by_cases hEq : P₁ = P₂
  · subst hEq; rfl
  · have hne1 : sc.M.card ≠ 1 := by
      intro h1
      obtain ⟨C₁, hP₁⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp P₁.2
      obtain ⟨C₂, hP₂⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp P₂.2
      obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
      have hC₁A : C₁.1 = A := Finset.mem_singleton.mp (hA ▸ C₁.2)
      have hC₂A : C₂.1 = A := Finset.mem_singleton.mp (hA ▸ C₂.2)
      have hCeq : C₁ = C₂ := Subtype.ext (hC₁A.trans hC₂A.symm)
      exact hEq (Subtype.ext (hP₁.trans (by rw [hCeq, ← hP₂])))
    obtain ⟨A₁, B₁, hAB₁, _, hP₁⟩ := (mem_jointScenario_M_of_card_ne_one hne1).mp P₁.2
    obtain ⟨A₂, B₂, hAB₂, _, hP₂⟩ := (mem_jointScenario_M_of_card_ne_one hne1).mp P₂.2
    have hcard1 : P₁.1.card = 2 := by
      have h : P₁.1 = ({(A₁ : (jointScenario sc).X), B₁} : Finset (jointScenario sc).X) := hP₁
      rw [h]; exact Finset.card_pair (show (A₁ : (jointScenario sc).X) ≠ B₁ from hAB₁)
    have hcard2 : P₂.1.card = 2 := by
      have h : P₂.1 = ({(A₂ : (jointScenario sc).X), B₂} : Finset (jointScenario sc).X) := hP₂
      rw [h]; exact Finset.card_pair (show (A₂ : (jointScenario sc).X) ≠ B₂ from hAB₂)
    have hle : (P₁.1 ∩ P₂.1).card ≤ 2 := hcard1 ▸ Finset.card_le_card Finset.inter_subset_left
    have hne2 : (P₁.1 ∩ P₂.1).card ≠ 2 := by
      intro h2
      have hsub1 : P₁.1 ∩ P₂.1 = P₁.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : P₁.1 ∩ P₂.1 = P₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hEq (Subtype.ext (hsub1.symm.trans hsub2))
    have hpos : 1 ≤ (P₁.1 ∩ P₂.1).card := Finset.card_pos.mpr hinter
    have hcard_inter : (P₁.1 ∩ P₂.1).card = 1 := by omega
    obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hcard_inter
    have hCP₁ : C ∈ P₁.1 := (Finset.mem_inter.mp (hCeq ▸ Finset.mem_singleton_self C)).1
    have hCP₂ : C ∈ P₂.1 := (Finset.mem_inter.mp (hCeq ▸ Finset.mem_singleton_self C)).2
    have hcast : ∀ (U : Finset (jointScenario sc).X) (hU : U = {C}) (h1 : U ⊆ P₁.1) (h2 : U ⊆ P₂.1),
        resMap R (jointScenario sc) (jointModel sc em) h1 (F₁ P₁) =
        resMap R (jointScenario sc) (jointModel sc em) h2 (F₁ P₂) := by
      intro U hU h1 h2
      subst hU
      have h1' : resMap R (jointScenario sc) (jointModel sc em) h1 (F₁ P₁) =
          singletonEquivFreeMod R sc em C (F C) := hF₁_res P₁ C hCP₁
      have h2' : resMap R (jointScenario sc) (jointModel sc em) h2 (F₁ P₂) =
          singletonEquivFreeMod R sc em C (F C) := hF₁_res P₂ C hCP₂
      exact h1'.trans h2'.symm
    exact hcast (P₁.1 ∩ P₂.1) hCeq Finset.inter_subset_left Finset.inter_subset_right

/-! ### Section 7: All-depth pure-basis triangle survival -/

/-- One-step lifting of a pure-basis triangle `A₀, A₁, A₂` from `(sc, em)` to `(jointScenario sc, jointModel sc em)`. -/
private lemma triangle_step (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (A₀ A₁ A₂ : Ctx sc)
    (ha01 : A₀ ≠ A₁) (ha12 : A₁ ≠ A₂) (ha02 : A₀ ≠ A₂)
    (hai01 : (A₀.1 ∩ A₁.1).Nonempty)
    (hai12 : (A₁.1 ∩ A₂.1).Nonempty)
    (hai02 : (A₀.1 ∩ A₂.1).Nonempty)
    (t₀ : Section sc A₀.1) (ht₀ : t₀ ∈ em.S A₀.1)
    (t₁ : Section sc A₁.1) (ht₁ : t₁ ∈ em.S A₁.1)
    (t₂ : Section sc A₂.1) (ht₂ : t₂ ∈ em.S A₂.1)
    (F : CechC0 R sc em) (hF : F ∈ LinearMap.ker (delta0 R sc em))
    (hF0 : F A₀ = basis R ⟨t₀, ht₀⟩)
    (hF1 : F A₁ = basis R ⟨t₁, ht₁⟩)
    (hF2 : F A₂ = basis R ⟨t₂, ht₂⟩) :
    ∃ (B₀ B₁ B₂ : Ctx (jointScenario sc))
      (_ : B₀ ≠ B₁) (_ : B₁ ≠ B₂) (_ : B₀ ≠ B₂)
      (_ : (B₀.1 ∩ B₁.1).Nonempty)
      (_ : (B₁.1 ∩ B₂.1).Nonempty)
      (_ : (B₀.1 ∩ B₂.1).Nonempty)
      (u₀ : Section (jointScenario sc) B₀.1) (hu₀ : u₀ ∈ (jointModel sc em).S B₀.1)
      (u₁ : Section (jointScenario sc) B₁.1) (hu₁ : u₁ ∈ (jointModel sc em).S B₁.1)
      (u₂ : Section (jointScenario sc) B₂.1) (hu₂ : u₂ ∈ (jointModel sc em).S B₂.1)
      (F₁ : CechC0 R (jointScenario sc) (jointModel sc em)),
      F₁ ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em)) ∧
      F₁ B₀ = basis R ⟨u₀, hu₀⟩ ∧
      F₁ B₁ = basis R ⟨u₁, hu₁⟩ ∧
      F₁ B₂ = basis R ⟨u₂, hu₂⟩ ∧
      ∃ hA0 : (A₀ : (jointScenario sc).X) ∈ B₀.1, evalJoint u₀ A₀ hA0 = t₀ := by
  have hcard_ne1 : sc.M.card ≠ 1 := by
    intro h1
    obtain ⟨X, hX⟩ := Finset.card_eq_one.mp h1
    have h0 : A₀.1 = X := Finset.mem_singleton.mp (hX ▸ A₀.2)
    have h1' : A₁.1 = X := Finset.mem_singleton.mp (hX ▸ A₁.2)
    exact ha01 (Subtype.ext (h0.trans h1'.symm))
  let P₀ : Finset (jointScenario sc).X := {(A₀ : (jointScenario sc).X), A₁}
  let P₁ : Finset (jointScenario sc).X := {(A₁ : (jointScenario sc).X), A₂}
  let P₂ : Finset (jointScenario sc).X := {(A₀ : (jointScenario sc).X), A₂}
  have hB0M : P₀ ∈ (jointScenario sc).M :=
    (mem_jointScenario_M_of_card_ne_one hcard_ne1).mpr ⟨A₀, A₁, ha01, hai01, rfl⟩
  have hB1M : P₁ ∈ (jointScenario sc).M :=
    (mem_jointScenario_M_of_card_ne_one hcard_ne1).mpr ⟨A₁, A₂, ha12, hai12, rfl⟩
  have hB2M : P₂ ∈ (jointScenario sc).M :=
    (mem_jointScenario_M_of_card_ne_one hcard_ne1).mpr ⟨A₀, A₂, ha02, hai02, rfl⟩
  let B₀ : Ctx (jointScenario sc) := ⟨P₀, hB0M⟩
  let B₁ : Ctx (jointScenario sc) := ⟨P₁, hB1M⟩
  let B₂ : Ctx (jointScenario sc) := ⟨P₂, hB2M⟩
  have hb01 : B₀ ≠ B₁ := by
    intro h
    have hPeq : P₀ = P₁ := congrArg Subtype.val h
    have hmem : (A₀ : (jointScenario sc).X) ∈ P₁ := hPeq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact ha01 h'
    · exact ha02 (Finset.mem_singleton.mp h')
  have hb12 : B₁ ≠ B₂ := by
    intro h
    have hPeq : P₁ = P₂ := congrArg Subtype.val h
    have hmem : (A₁ : (jointScenario sc).X) ∈ P₂ := hPeq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact ha01 h'.symm
    · exact ha12 (Finset.mem_singleton.mp h')
  have hb02 : B₀ ≠ B₂ := by
    intro h
    have hPeq : P₀ = P₂ := congrArg Subtype.val h
    have hmem : (A₁ : (jointScenario sc).X) ∈ P₂ :=
      hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact ha01 h'.symm
    · exact ha12 (Finset.mem_singleton.mp h')
  have hbi01 : (B₀.1 ∩ B₁.1).Nonempty :=
    ⟨A₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_insert_self _ _⟩⟩
  have hbi12 : (B₁.1 ∩ B₂.1).Nonempty :=
    ⟨A₂, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
  have hbi02 : (B₀.1 ∩ B₂.1).Nonempty :=
    ⟨A₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  have hmk : ∀ (X Y : Ctx sc) (hXY : X ≠ Y)
      (tx : Section sc X.1) (htx : tx ∈ em.S X.1)
      (ty : Section sc Y.1) (hty : ty ∈ em.S Y.1),
      F X = basis R ⟨tx, htx⟩ → F Y = basis R ⟨ty, hty⟩ →
      ∃ (u : Section (jointScenario sc) ({(X : (jointScenario sc).X), Y} : Finset (jointScenario sc).X))
        (hu : u ∈ (jointModel sc em).S ({(X : (jointScenario sc).X), Y} : Finset (jointScenario sc).X)),
        evalJoint u X (Finset.mem_insert_self _ _) = tx ∧
        (∀ C : {C : Ctx sc // C ∈ ({(X : (jointScenario sc).X), Y} : Finset (jointScenario sc).X)},
          F C.1 = basis R ⟨u C, ((mem_jointModel_S sc em _ u).mp hu).1 C⟩) := by
    intro X Y hXY tx htx ty hty hFX hFY
    have hag : restrictSec Finset.inter_subset_right ty = restrictSec Finset.inter_subset_left tx := by
      have h := ker_delta0_inter_eq R hF X Y
      rw [hFX, hFY, resMap_basis, resMap_basis] at h
      exact (congrArg Subtype.val (basis_injective R h)).symm
    obtain ⟨u, hu, huX, huY⟩ := mk_pair_joint_mem hXY tx htx ty hty hag
    refine ⟨u, hu, huX, fun z => ?_⟩
    rcases z with ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with hvX | hvY
    · subst hvX
      rw [hFX]; congr 1; exact Subtype.ext huX.symm
    · have hvY' : v = Y := Finset.mem_singleton.mp hvY
      subst hvY'
      rw [hFY]; congr 1; exact Subtype.ext huY.symm
  obtain ⟨u₀, hu₀, hu0A0, hpu₀⟩ := hmk A₀ A₁ ha01 t₀ ht₀ t₁ ht₁ hF0 hF1
  obtain ⟨u₁, hu₁, _, hpu₁⟩ := hmk A₁ A₂ ha12 t₁ ht₁ t₂ ht₂ hF1 hF2
  obtain ⟨u₂, hu₂, _, hpu₂⟩ := hmk A₀ A₂ ha02 t₀ ht₀ t₂ ht₂ hF0 hF2
  obtain ⟨F₁, hF₁_ker, _, hF₁_pure⟩ := part2_cocycle_lift R sc em F hF
  exact ⟨B₀, B₁, B₂, hb01, hb12, hb02, hbi01, hbi12, hbi02,
    u₀, hu₀, u₁, hu₁, u₂, hu₂, F₁, hF₁_ker,
    hF₁_pure B₀ u₀ hu₀ hpu₀,
    hF₁_pure B₁ u₁ hu₁ hpu₁,
    hF₁_pure B₂ u₂ hu₂ hpu₂,
    Finset.mem_insert_self _ _, hu0A0⟩

/-- **All-depth triangle-survival theorem:**
If `F₀ ∈ Z⁰(M, F_R 𝒮)` takes pure basis values `[s₀], [s₁], [s₂]` on 3 distinct pairwise-intersecting
contexts `C₀, C₁, C₂ ∈ M`, then for EVERY depth `k : ℕ`, `¬ IsCLCk R k sc em C₀ s₀` and
`¬ IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2`! -/
theorem triangle_all_depth_survival (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ C₁ C₂ : Ctx sc)
    (h01 : C₀ ≠ C₁) (h12 : C₁ ≠ C₂) (h02 : C₀ ≠ C₂)
    (hi01 : (C₀.1 ∩ C₁.1).Nonempty)
    (hi12 : (C₁.1 ∩ C₂.1).Nonempty)
    (hi02 : (C₀.1 ∩ C₂.1).Nonempty)
    (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1)
    (s₁ : Section sc C₁.1) (hs₁ : s₁ ∈ em.S C₁.1)
    (s₂ : Section sc C₂.1) (hs₂ : s₂ ∈ em.S C₂.1)
    (F₀ : CechC0 R sc em) (hF₀ : F₀ ∈ LinearMap.ker (delta0 R sc em))
    (hF0 : F₀ C₀ = basis R ⟨s₀, hs₀⟩)
    (hF1 : F₀ C₁ = basis R ⟨s₁, hs₁⟩)
    (hF2 : F₀ C₂ = basis R ⟨s₂, hs₂⟩) :
    ∀ k : ℕ,
      ¬ IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 ∧
      ¬ IsCLCk R k sc em C₀ s₀ := by
  have hrec : ∀ k : ℕ,
      ∃ (A₀ A₁ A₂ : Ctx (iterJoint k ⟨sc, em⟩).1)
        (_ : A₀ ≠ A₁) (_ : A₁ ≠ A₂) (_ : A₀ ≠ A₂)
        (_ : (A₀.1 ∩ A₁.1).Nonempty)
        (_ : (A₁.1 ∩ A₂.1).Nonempty)
        (_ : (A₀.1 ∩ A₂.1).Nonempty)
        (t₀ : Section (iterJoint k ⟨sc, em⟩).1 A₀.1) (ht₀ : t₀ ∈ (iterJoint k ⟨sc, em⟩).2.S A₀.1)
        (t₁ : Section (iterJoint k ⟨sc, em⟩).1 A₁.1) (ht₁ : t₁ ∈ (iterJoint k ⟨sc, em⟩).2.S A₁.1)
        (t₂ : Section (iterJoint k ⟨sc, em⟩).1 A₂.1) (ht₂ : t₂ ∈ (iterJoint k ⟨sc, em⟩).2.S A₂.1)
        (Fk : CechC0 R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2),
        Fk ∈ LinearMap.ker (delta0 R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) ∧
        Fk A₀ = basis R ⟨t₀, ht₀⟩ ∧
        Fk A₁ = basis R ⟨t₁, ht₁⟩ ∧
        Fk A₂ = basis R ⟨t₂, ht₂⟩ ∧
        (⟨C₀, s₀⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ A₀ t₀ := by
    intro k
    induction k with
    | zero =>
      exact ⟨C₀, C₁, C₂, h01, h12, h02, hi01, hi12, hi02,
        s₀, hs₀, s₁, hs₁, s₂, hs₂, F₀, hF₀, hF0, hF1, hF2, Finset.mem_singleton_self _⟩
    | succ k ih =>
      obtain ⟨A₀, A₁, A₂, ha01, ha12, ha02, hai01, hai12, hai02,
              t₀, ht₀, t₁, ht₁, t₂, ht₂, Fk, hFk, hFk0, hFk1, hFk2, hflat0⟩ := ih
      obtain ⟨B₀, B₁, B₂, hb01, hb12, hb02, hbi01, hbi12, hbi02,
              u₀, hu₀, u₁, hu₁, u₂, hu₂, Fk1, hFk1_ker, hFk1_0, hFk1_1, hFk1_2, hA0B0, hu0A0⟩ :=
        triangle_step R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2
          A₀ A₁ A₂ ha01 ha12 ha02 hai01 hai12 hai02 t₀ ht₀ t₁ ht₁ t₂ ht₂ Fk hFk hFk0 hFk1 hFk2
      refine ⟨B₀, B₁, B₂, hb01, hb12, hb02, hbi01, hbi12, hbi02,
        u₀, hu₀, u₁, hu₁, u₂, hu₂, Fk1, hFk1_ker, hFk1_0, hFk1_1, hFk1_2, ?_⟩
      change (⟨C₀, s₀⟩ : LocalSec sc) ∈ B₀.1.attach.biUnion
        (fun D => flatten k ⟨sc, em⟩ D.1 (u₀ D))
      rw [Finset.mem_biUnion]
      refine ⟨⟨A₀, hA0B0⟩, Finset.mem_attach _ _, ?_⟩
      change (⟨C₀, s₀⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ A₀ (evalJoint u₀ A₀ hA0B0)
      rw [hu0A0]
      exact hflat0
  intro k
  obtain ⟨A₀, _, _, _, _, _, _, _, _, t₀, ht₀, _, _, _, _, Fk, hFk, hFk0, _, _, hflat0⟩ := hrec k
  have hnotCLC : ¬ IsCLC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 A₀ t₀ ht₀ :=
    (not_isCLC_iff R _ _ A₀ t₀ ht₀).mpr ⟨Fk, hFk, hFk0⟩
  exact ⟨fun hCSC => hnotCLC (hCSC A₀ t₀ ht₀), fun hCLCk => hnotCLC (hCLCk A₀ t₀ ht₀ hflat0)⟩

end CechCohomologyDescent
