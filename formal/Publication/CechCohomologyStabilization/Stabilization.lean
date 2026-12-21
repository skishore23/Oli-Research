import Publication.CechCohomologyStabilization.Core

namespace CechCohomologyStabilization

open scoped BigOperators

/-!
# Universal Monotonicity, Depth-0 Pure-Locus Characterization, and `|M| - 1` Stabilization

Proves Parts 1 and 2 of `CechCohomologyStabilization.statement`:
- Unconditional monotonicity of `IsCLCk` and `IsCSC` across depths (generalizing Carù
  `arXiv:1807.04203`, Proposition 8.3 to every nontrivial commutative ring `R`).
- Exact depth-0 pure-locus characterization (`HasDepth0PureNonPathWitness`) and universal
  stabilization at depth `k = |M| - 1` for both logical (`IsCLCk`) and strong (`IsCSC`)
  cohomological contextuality on every finite connected measurement scenario.
-/

/-! ### Section 1: Monotonicity of `IsCLCk` and `IsCSC` -/

lemma isCLCk_step (R : Type) [CommRing R] (k : ℕ)
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1)
    (h : IsCLCk R k sc em C₀ s₀) :
    IsCLCk R (k + 1) sc em C₀ s₀ := by
  intro P t ht hmem hgamma
  have hnotCLC : ¬ IsCLC R (iterJoint (k + 1) ⟨sc, em⟩).1 (iterJoint (k + 1) ⟨sc, em⟩).2 P t ht :=
    not_not.mpr hgamma
  obtain ⟨F₁, hF₁ker, hF₁P⟩ := (not_isCLC_iff R _ _ P t ht).mp hnotCLC
  simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hmem
  obtain ⟨C, hCP, hCmem⟩ := hmem
  dsimp only [iterJoint, stepJoint] at P t ht hF₁ker hF₁P hCP ⊢
  obtain ⟨F, hFker, hFproj⟩ :=
    project_cocycle R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 hF₁ker
  have htC : t ⟨C, hCP⟩ ∈ (iterJoint k ⟨sc, em⟩).2.S C.1 :=
    ((mem_jointModel_S (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 P.1 t).mp ht).1 ⟨C, hCP⟩
  have hFC : F C = basis R ⟨t ⟨C, hCP⟩, htC⟩ := by
    have hp := hFproj P C hCP
    rw [hF₁P] at hp
    exact hp.symm.trans (projJointFreeMod_basis R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 C hCP ⟨t, ht⟩)
  have hnotk : ¬ IsCLC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 C (t ⟨C, hCP⟩) htC :=
    (not_isCLC_iff R _ _ C (t ⟨C, hCP⟩) htC).mpr ⟨F, hFker, hFC⟩
  exact hnotk (h C (t ⟨C, hCP⟩) htC hCmem)

theorem isCLCk_mono (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : IsCLCk R k₁ sc em C₀ s₀) :
    IsCLCk R k₂ sc em C₀ s₀ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isCLCk_step R _ sc em C₀ s₀ ih

lemma isCSC_step (R : Type) [CommRing R] (k : ℕ)
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (h : IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) :
    IsCSC R (iterJoint (k + 1) ⟨sc, em⟩).1 (iterJoint (k + 1) ⟨sc, em⟩).2 := by
  intro P t ht hgamma
  have hnotCLC : ¬ IsCLC R (iterJoint (k + 1) ⟨sc, em⟩).1 (iterJoint (k + 1) ⟨sc, em⟩).2 P t ht :=
    not_not.mpr hgamma
  obtain ⟨F₁, hF₁ker, hF₁P⟩ := (not_isCLC_iff R _ _ P t ht).mp hnotCLC
  obtain ⟨C, hCP⟩ := (iterJoint (k + 1) ⟨sc, em⟩).1.nonempty_ctx P.1 P.2
  dsimp only [iterJoint, stepJoint] at P t ht hF₁ker hF₁P hCP ⊢
  obtain ⟨F, hFker, hFproj⟩ :=
    project_cocycle R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 hF₁ker
  have htC : t ⟨C, hCP⟩ ∈ (iterJoint k ⟨sc, em⟩).2.S C.1 :=
    ((mem_jointModel_S (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 P.1 t).mp ht).1 ⟨C, hCP⟩
  have hFC : F C = basis R ⟨t ⟨C, hCP⟩, htC⟩ := by
    have hp := hFproj P C hCP
    rw [hF₁P] at hp
    exact hp.symm.trans (projJointFreeMod_basis R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 C hCP ⟨t, ht⟩)
  have hnotk : ¬ IsCLC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 C (t ⟨C, hCP⟩) htC :=
    (not_isCLC_iff R _ _ C (t ⟨C, hCP⟩) htC).mpr ⟨F, hFker, hFC⟩
  exact hnotk (h C (t ⟨C, hCP⟩) htC)

theorem isCSC_mono (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : IsCSC R (iterJoint k₁ ⟨sc, em⟩).1 (iterJoint k₁ ⟨sc, em⟩).2) :
    IsCSC R (iterJoint k₂ ⟨sc, em⟩).1 (iterJoint k₂ ⟨sc, em⟩).2 := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isCSC_step R _ sc em ih

/-! ### Section 2: Context support, iterated subset lifting, and iterated cocycle projection -/

/-- Base-level context support `ctxSupport k p P ⊆ Ctx p.1` of a depth-`k` context `P`. -/
noncomputable def ctxSupport : (k : ℕ) → (p : ModelPair) → Ctx (iterJoint k p).1 → Finset (Ctx p.1)
  | 0, _, P => {P}
  | k + 1, p, P => P.1.attach.biUnion (fun C => ctxSupport k p C.1)

lemma ctxSupport_nonempty (k : ℕ) (p : ModelPair) (P : Ctx (iterJoint k p).1) :
    (ctxSupport k p P).Nonempty := by
  induction k with
  | zero => exact Finset.singleton_nonempty P
  | succ k ih =>
    obtain ⟨C, hCP⟩ := (iterJoint (k + 1) p).1.nonempty_ctx P.1 P.2
    obtain ⟨D, hD⟩ := ih C
    exact ⟨D, Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, hD⟩⟩

lemma mem_ctxSupport_of_mem_flatten (k : ℕ) (p : ModelPair)
    (P : Ctx (iterJoint k p).1) (t : Section (iterJoint k p).1 P.1)
    {x : LocalSec p.1} (hx : x ∈ flatten k p P t) :
    x.1 ∈ ctxSupport k p P := by
  induction k with
  | zero =>
    simp only [flatten, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_singleton_self P
  | succ k ih =>
    simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨C, hCP, hC⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, ih C (t ⟨C, hCP⟩) hC⟩

/-- Lifting a subset `U ⊆ Ctx sc` one step to `jointScenario sc`. -/
noncomputable def liftSubset (sc : MeasScenario) (U : Finset (Ctx sc)) :
    Finset (Ctx (jointScenario sc)) := by
  classical
  exact Finset.univ.filter (fun P : Ctx (jointScenario sc) => ∀ C ∈ P.1, C ∈ U)

lemma mem_liftSubset {sc : MeasScenario} {U : Finset (Ctx sc)} {P : Ctx (jointScenario sc)} :
    P ∈ liftSubset sc U ↔ ∀ C ∈ P.1, C ∈ U := by
  classical
  simp only [liftSubset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Iterated subset lift `iterLiftSubset k p U ⊆ Ctx (iterJoint k p).1`. -/
noncomputable def iterLiftSubset :
    (k : ℕ) → (p : ModelPair) → Finset (Ctx p.1) → Finset (Ctx (iterJoint k p).1)
  | 0, _, U => U
  | k + 1, p, U => liftSubset (iterJoint k p).1 (iterLiftSubset k p U)

lemma mem_iterLiftSubset_iff (k : ℕ) (p : ModelPair) (U : Finset (Ctx p.1))
    (P : Ctx (iterJoint k p).1) :
    P ∈ iterLiftSubset k p U ↔ ctxSupport k p P ⊆ U := by
  induction k with
  | zero =>
    dsimp only [iterLiftSubset, ctxSupport]
    exact Finset.singleton_subset_iff.symm
  | succ k ih =>
    refine (mem_liftSubset (sc := (iterJoint k p).1) (U := iterLiftSubset k p U) (P := P)).trans ?_
    constructor
    · intro h D hD
      simp only [ctxSupport, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hD
      obtain ⟨C, hCP, hDC⟩ := hD
      exact (ih C).mp (h C hCP) hDC
    · intro h C hCP
      apply (ih C).mpr
      intro D hDC
      exact h (Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, hDC⟩)

private lemma mem_pair_or {α : Type*} [DecidableEq α] {x a b : α} (h : x ∈ ({a, b} : Finset α)) :
    x = a ∨ x = b := by
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  exact h

/-- Connectedness of `ctxSupport k p P` inside `intersectionGraph p.1`. -/
lemma ctxSupport_connected (k : ℕ) (p : ModelPair) (P : Ctx (iterJoint k p).1) :
    (inducedIntersectionGraph p.1 (ctxSupport k p P)).Connected := by
  induction k with
  | zero =>
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨P, Finset.mem_singleton_self P⟩⟩ }
    have ha' : a = P := Finset.mem_singleton.mp ha
    have hb' : b = P := Finset.mem_singleton.mp hb
    subst ha'; subst hb'
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hnon : Nonempty {C : Ctx p.1 // C ∈ ctxSupport (k + 1) p P} := by
      obtain ⟨D, hD⟩ := ctxSupport_nonempty (k + 1) p P
      exact ⟨⟨D, hD⟩⟩
    have reach_mono : ∀ {A B : Finset (Ctx p.1)} (hAB : A ⊆ B)
        {u v : {C : Ctx p.1 // C ∈ A}},
        (inducedIntersectionGraph p.1 A).Reachable u v →
        (inducedIntersectionGraph p.1 B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
      intro A B hAB u v hr
      obtain ⟨w⟩ := hr
      refine ⟨?_⟩
      induction w with
      | nil => exact SimpleGraph.Walk.nil
      | @cons x y z hxy _ ihw =>
        exact SimpleGraph.Walk.cons
          (show (inducedIntersectionGraph p.1 B).Adj ⟨x.1, hAB x.2⟩ ⟨y.1, hAB y.2⟩ from hxy) ihw
    have hsub : ∀ C : Ctx (iterJoint k p).1, C ∈ P.1 →
        ctxSupport k p C ⊆ ctxSupport (k + 1) p P := by
      intro C hCP D hD
      exact Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, hD⟩
    by_cases h1 : (iterJoint k p).1.M.card = 1
    · obtain ⟨C, hPeq⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp P.2
      refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := hnon }
      simp only [ctxSupport, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at ha hb
      obtain ⟨Ca, hCaP, haC⟩ := ha
      obtain ⟨Cb, hCbP, hbC⟩ := hb
      have hCa : Ca = C := Finset.mem_singleton.mp (hPeq ▸ hCaP)
      have hCb : Cb = C := Finset.mem_singleton.mp (hPeq ▸ hCbP)
      subst hCa; subst hCb
      exact reach_mono (hsub _ hCaP) ((ih _).preconnected ⟨a, haC⟩ ⟨b, hbC⟩)
    · obtain ⟨C₁, C₂, hne, hinter, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp P.2
      have hC₁P : C₁ ∈ P.1 := hPeq ▸ Finset.mem_insert_self C₁ {C₂}
      have hC₂P : C₂ ∈ P.1 := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
      have hbridge : ∃ (a : {C : Ctx p.1 // C ∈ ctxSupport k p C₁})
          (b : {C : Ctx p.1 // C ∈ ctxSupport k p C₂}),
          (inducedIntersectionGraph p.1 (ctxSupport (k + 1) p P)).Reachable
            ⟨a.1, hsub C₁ hC₁P a.2⟩ ⟨b.1, hsub C₂ hC₂P b.2⟩ := by
        cases k with
        | zero =>
          refine ⟨⟨C₁, Finset.mem_singleton_self C₁⟩, ⟨C₂, Finset.mem_singleton_self C₂⟩, ?_⟩
          exact SimpleGraph.Adj.reachable ⟨hne, hinter⟩
        | succ k' =>
          obtain ⟨Q, hQ⟩ := hinter
          rw [Finset.mem_inter] at hQ
          obtain ⟨D, hDQ⟩ := ctxSupport_nonempty k' p Q
          have hD₁ : D ∈ ctxSupport (k' + 1) p C₁ :=
            Finset.mem_biUnion.mpr ⟨⟨Q, hQ.1⟩, Finset.mem_attach _ _, hDQ⟩
          have hD₂ : D ∈ ctxSupport (k' + 1) p C₂ :=
            Finset.mem_biUnion.mpr ⟨⟨Q, hQ.2⟩, Finset.mem_attach _ _, hDQ⟩
          exact ⟨⟨D, hD₁⟩, ⟨D, hD₂⟩, SimpleGraph.Reachable.refl _⟩
      obtain ⟨a₀, b₀, hreach₀⟩ := hbridge
      refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := hnon }
      simp only [ctxSupport, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at ha hb
      obtain ⟨Ca, hCaP, haC⟩ := ha
      obtain ⟨Cb, hCbP, hbC⟩ := hb
      have hCa_or : Ca = C₁ ∨ Ca = C₂ := mem_pair_or (hPeq ▸ hCaP)
      have hCb_or : Cb = C₁ ∨ Cb = C₂ := mem_pair_or (hPeq ▸ hCbP)
      rcases hCa_or with hCa1 | hCa2 <;> rcases hCb_or with hCb1 | hCb2
      · subst hCa1; subst hCb1
        exact reach_mono (hsub _ hCaP) ((ih _).preconnected ⟨a, haC⟩ ⟨b, hbC⟩)
      · subst hCa1; subst hCb2
        exact (reach_mono (hsub _ hCaP) ((ih _).preconnected ⟨a, haC⟩ a₀)).trans
          (hreach₀.trans (reach_mono (hsub _ hCbP) ((ih _).preconnected b₀ ⟨b, hbC⟩)))
      · subst hCa2; subst hCb1
        exact (reach_mono (hsub _ hCaP) ((ih _).preconnected ⟨a, haC⟩ b₀)).trans
          (hreach₀.symm.trans (reach_mono (hsub _ hCbP) ((ih _).preconnected a₀ ⟨b, hbC⟩)))
      · subst hCa2; subst hCb2
        exact reach_mono (hsub _ hCaP) ((ih _).preconnected ⟨a, haC⟩ ⟨b, hbC⟩)

/-- Simultaneous iterated cocycle projection from depth `k` down to depth `0`. -/
lemma iter_project_cocycle_all (R : Type) [CommRing R] (k : ℕ) (p : ModelPair)
    (F : CechC0 R (iterJoint k p).1 (iterJoint k p).2)
    (hFker : F ∈ LinearMap.ker (delta0 R (iterJoint k p).1 (iterJoint k p).2)) :
    ∃ F₀ : CechC0 R p.1 p.2,
      F₀ ∈ LinearMap.ker (delta0 R p.1 p.2) ∧
      ∀ (P : Ctx (iterJoint k p).1) (t : Section (iterJoint k p).1 P.1)
        (ht : t ∈ (iterJoint k p).2.S P.1),
        F P = basis R ⟨t, ht⟩ →
        (∀ (C : Ctx p.1) (s : Section p.1 C.1),
          (⟨C, s⟩ : LocalSec p.1) ∈ flatten k p P t →
          ∃ hs : s ∈ p.2.S C.1, F₀ C = basis R ⟨s, hs⟩) ∧
        (∀ C ∈ ctxSupport k p P,
          ∃ (s : Section p.1 C.1) (hs : s ∈ p.2.S C.1), F₀ C = basis R ⟨s, hs⟩) := by
  induction k with
  | zero =>
    refine ⟨F, hFker, ?_⟩
    intro P t ht hFP
    constructor
    · intro C s hmem
      simp only [flatten, Finset.mem_singleton] at hmem
      cases hmem
      exact ⟨ht, hFP⟩
    · intro C hC
      have hCP : C = P := Finset.mem_singleton.mp hC
      subst hCP
      exact ⟨t, ht, hFP⟩
  | succ k ih =>
    dsimp only [iterJoint, stepJoint] at F hFker ⊢
    obtain ⟨F', hF'ker, hF'proj⟩ :=
      project_cocycle R (iterJoint k p).1 (iterJoint k p).2 hFker
    obtain ⟨F₀, hF₀ker, hF₀all⟩ := ih F' hF'ker
    refine ⟨F₀, hF₀ker, ?_⟩
    intro P t ht hFP
    have hchild : ∀ (C : Ctx (iterJoint k p).1) (hCP : C ∈ P.1),
        ∃ htC : t ⟨C, hCP⟩ ∈ (iterJoint k p).2.S C.1,
          F' C = basis R ⟨t ⟨C, hCP⟩, htC⟩ := by
      intro C hCP
      have htC : t ⟨C, hCP⟩ ∈ (iterJoint k p).2.S C.1 :=
        ((mem_jointModel_S (iterJoint k p).1 (iterJoint k p).2 P.1 t).mp ht).1 ⟨C, hCP⟩
      refine ⟨htC, ?_⟩
      have hp := hF'proj P C hCP
      rw [hFP] at hp
      exact hp.symm.trans (projJointFreeMod_basis R (iterJoint k p).1 (iterJoint k p).2 C hCP ⟨t, ht⟩)
    constructor
    · intro D s hmem
      simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨C, hCP, hCmem⟩ := hmem
      obtain ⟨htC, hFC⟩ := hchild C hCP
      exact (hF₀all C (t ⟨C, hCP⟩) htC hFC).1 D s hCmem
    · intro D hD
      simp only [ctxSupport, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hD
      obtain ⟨C, hCP, hDC⟩ := hD
      obtain ⟨htC, hFC⟩ := hchild C hCP
      exact (hF₀all C (t ⟨C, hCP⟩) htC hFC).2 D hDC

/-! ### Section 3: Pure graph-theory engine for iterated line graphs -/

/-- A simple graph has a vertex of degree at least 3. -/
def HasDegGeThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃

/-- A simple graph is connected and not a path (`HasDegGeThree G ∨ ¬ G.IsAcyclic`). -/
def IsNonPathConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (HasDegGeThree G ∨ ¬ G.IsAcyclic)

lemma nonPathConnected_card_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsNonPathConnected G) : 3 ≤ Fintype.card V := by
  classical
  rcases h.2 with ⟨v, w₁, w₂, w₃, h12, h13, h23, _, _, _⟩ | hcyc
  · have hsub : ({w₁, w₂, w₃} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hcard : ({w₁, w₂, w₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    calc 3 = ({w₁, w₂, w₃} : Finset V).card := hcard.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card hsub
      _ = Fintype.card V := Finset.card_univ
  · have hex : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
      by_contra hno
      apply hcyc
      intro v p hp
      exact hno ⟨v, p, hp⟩
    obtain ⟨v, p, hp⟩ := hex
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hltail : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    calc 3 ≤ p.length := hlen
      _ = p.support.tail.length := hltail.symm
      _ = p.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _

lemma nonPathConnected_exists_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsNonPathConnected G) (v : V) : ∃ w : V, G.Adj v w := by
  have hcard : 3 ≤ Fintype.card V := nonPathConnected_card_ge_three h
  obtain ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := h.1.preconnected v u
  cases p with
  | nil => exact False.elim (hu rfl)
  | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

/-- Every nonempty closed trail in a simple graph violates `IsAcyclic`. -/
lemma not_acyclic_of_closed_trail {V : Type*} {G : SimpleGraph V}
    {v : V} (p : G.Walk v v) (htrail : p.IsTrail) (hpos : 0 < p.length) :
    ¬ G.IsAcyclic := by
  classical
  suffices ∀ n : ℕ, ∀ (u : V) (q : G.Walk u u), q.length = n → q.IsTrail → 0 < q.length →
      ¬ G.IsAcyclic by
    exact this p.length v p rfl htrail hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u q hlen hqtrail hqpos
    have hne : q ≠ SimpleGraph.Walk.nil := by
      intro hnil
      subst hnil
      simp at hqpos
    by_cases hnodup : q.support.tail.Nodup
    · intro hacyc
      exact hacyc q ⟨⟨hqtrail, hne⟩, hnodup⟩
    · cases q with
      | nil => exact False.elim (hne rfl)
      | @cons _ w _ huw r =>
        have hrtrail : r.IsTrail := hqtrail.of_cons
        by_cases hrunodup : r.support.Nodup
        · exact False.elim (hnodup hrunodup)
        · have hsub : ∀ {a b : V} (s : G.Walk a b), s.IsTrail → ¬ s.support.Nodup →
              ∃ (x : V) (c : G.Walk x x), c.IsTrail ∧ 0 < c.length ∧ c.length ≤ s.length := by
            intro a b s
            induction s with
            | nil =>
              intro _ hnd
              exact False.elim (hnd (by simp))
            | @cons a b c hab rest ihrest =>
              intro hstr hnd
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              by_cases ha_mem : a ∈ rest.support
              · let q1 := rest.takeUntil a ha_mem
                have hq1_trail : (SimpleGraph.Walk.cons hab q1).IsTrail := by
                  have hsplit : SimpleGraph.Walk.cons hab rest =
                      (SimpleGraph.Walk.cons hab q1).append (rest.dropUntil a ha_mem) := by
                    simp [q1, SimpleGraph.Walk.take_spec]
                  rw [hsplit] at hstr
                  exact hstr.of_append_left
                refine ⟨a, SimpleGraph.Walk.cons hab q1, hq1_trail, by simp, ?_⟩
                have hle := SimpleGraph.Walk.length_takeUntil_le_length rest ha_mem
                simp [q1]; omega
              · have hrest_not_nodup : ¬ rest.support.Nodup := fun h => hnd ⟨ha_mem, h⟩
                obtain ⟨x, cyc, hctrail, hcpos, hcle⟩ := ihrest hstr.of_cons hrest_not_nodup
                exact ⟨x, cyc, hctrail, hcpos, by simp; omega⟩
          obtain ⟨x, cyc, hctrail, hcpos, hcle⟩ := hsub r hrtrail hrunodup
          have hclt : cyc.length < n := by
            rw [← hlen]; simp; omega
          exact ih cyc.length hclt x cyc rfl hctrail hcpos

/-- In any finite nonempty simple graph `G` with `G.IsAcyclic` and `2 ≤ Fintype.card V`,
there exists a vertex `v` with at most one neighbor in `G`. -/
lemma acyclic_exists_leaf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, ∀ w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := by
  classical
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let paths : Set ℕ := {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}
  have hne : paths.Nonempty := by
    obtain ⟨v₀⟩ := hnonempty
    exact ⟨0, v₀, v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hbdd : BddAbove paths := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨u, v, p, hp, rfl⟩
    have hle : p.support.length ≤ Fintype.card V := by
      have := Finset.card_le_univ p.support.toFinset
      rwa [List.toFinset_card_of_nodup hp.support_nodup] at this
    rw [SimpleGraph.Walk.length_support] at hle
    omega
  let m := sSup paths
  have hm : m ∈ paths := Nat.sSup_mem hne hbdd
  obtain ⟨u, v, p, hp, hplen⟩ := hm
  refine ⟨u, ?_⟩
  intro w₁ w₂ h1 h2
  have hmem : ∀ w, G.Adj u w → w ∈ p.support := by
    intro w huw
    by_contra hnot
    have hp' : (SimpleGraph.Walk.cons huw.symm p).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hp, hnot⟩
    have hmem' : p.length + 1 ∈ paths := ⟨w, v, SimpleGraph.Walk.cons huw.symm p, hp', by simp⟩
    have hle : p.length + 1 ≤ m := le_csSup hbdd hmem'
    omega
  have hsecond : ∀ w, G.Adj u w → ∀ (hw : w ∈ p.support), (p.takeUntil w hw).length = 1 := by
    intro w huw hw
    have hqpath : (p.takeUntil w hw).IsPath := hp.takeUntil hw
    generalize hqdef : p.takeUntil w hw = q at hqpath ⊢
    have hqne : q.length ≠ 0 := by
      intro h0
      cases q with
      | nil => exact G.ne_of_adj huw rfl
      | cons _ _ => simp at h0
    by_contra hne1
    have hge2 : 2 ≤ q.length := by omega
    have hnotedge : s(w, u) ∉ q.edges := by
      intro hedge
      cases q with
      | nil => simp at hge2
      | @cons _ b _ hub rest =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge
        rcases hedge with heq | hrest
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1', _⟩ | ⟨hbw, _⟩
          · exact G.ne_of_adj huw h1'.symm
          · subst hbw
            have hnodup := hqpath.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            cases rest with
            | nil =>
              have hlen1 : (SimpleGraph.Walk.cons hub SimpleGraph.Walk.nil).length = 1 := rfl
              omega
            | @cons _ c _ hbc rest2 =>
              have hnodup2 := hnodup.2
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup2
              exact hnodup2.1 (SimpleGraph.Walk.end_mem_support rest2)
        · have hu_in : u ∈ rest.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges rest (by rwa [Sym2.eq_swap])
          have hnodup := hqpath.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 hu_in
    have hctrail : (SimpleGraph.Walk.cons huw.symm q).IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotedge, hqpath.isTrail.edges_nodup⟩
    exact not_acyclic_of_closed_trail (SimpleGraph.Walk.cons huw.symm q) hctrail (by simp) hacyc
  have h1len := hsecond w₁ h1 (hmem w₁ h1)
  have h2len := hsecond w₂ h2 (hmem w₂ h2)
  cases p with
  | nil =>
    have hw1 : w₁ = u := by simpa using hmem w₁ h1
    exact False.elim (G.ne_of_adj h1 hw1.symm)
  | @cons _ b _ hub rest =>
    have heq_b : ∀ w (hw : w ∈ (SimpleGraph.Walk.cons hub rest).support),
        ((SimpleGraph.Walk.cons hub rest).takeUntil w hw).length = 1 → w = b := by
      intro w hw hlen1
      by_cases hwu : w = u
      · subst hwu
        have h0 : ((SimpleGraph.Walk.cons hub rest).takeUntil w hw).length = 0 := by
          simp [SimpleGraph.Walk.takeUntil]
        omega
      · have hwr : w ∈ rest.support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          exact hw.resolve_left hwu
        have htake : (SimpleGraph.Walk.cons hub rest).takeUntil w hw =
            SimpleGraph.Walk.cons hub (rest.takeUntil w hwr) := by
          rw [SimpleGraph.Walk.takeUntil_cons hwr (Ne.symm hwu)]
        rw [htake, SimpleGraph.Walk.length_cons] at hlen1
        have h0 : (rest.takeUntil w hwr).length = 0 := by omega
        generalize hrt : rest.takeUntil w hwr = r0 at h0
        cases r0 with
        | nil => rfl
        | cons _ _ => simp at h0
    rw [heq_b w₁ (hmem w₁ h1) h1len, heq_b w₂ (hmem w₂ h2) h2len]

/-- Restricting an acyclic induced subgraph to a subset stays acyclic. -/
lemma inducedIntersectionGraph_isAcyclic_mono {sc : MeasScenario} {A B : Finset (Ctx sc)}
    (hAB : A ⊆ B) (hB : (inducedIntersectionGraph sc B).IsAcyclic) :
    (inducedIntersectionGraph sc A).IsAcyclic := by
  intro v p hp
  let f : inducedIntersectionGraph sc A →g inducedIntersectionGraph sc B :=
    { toFun := fun x => ⟨x.1, hAB x.2⟩
      map_rel' := fun h => h }
  have hfinj : Function.Injective f := fun x y h =>
    Subtype.ext (congrArg (fun z : {C : Ctx sc // C ∈ B} => z.1) h)
  exact hB (p.map f) (hp.map hfinj)

/-- If `intersectionGraph sc` is acyclic, every local section extends to a compatible family. -/
lemma acyclic_intersectionGraph_extends (sc : MeasScenario) (em : EmpiricalModel sc)
    (hacyc : (intersectionGraph sc).IsAcyclic)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) :
    ∃ f, IsCompatibleFamily sc em f ∧ f C₀ = s₀ := by
  classical
  suffices ∀ n : ℕ, ∀ (U : Finset (Ctx sc)), U.card = n →
      (inducedIntersectionGraph sc U).IsAcyclic →
      ∀ (C : Ctx sc) (hCU : C ∈ U) (s : Section sc C.1), s ∈ em.S C.1 →
      ∃ f : {D : Ctx sc // D ∈ U} → (D : Ctx sc) → Section sc D.1,
        (∀ D : {D : Ctx sc // D ∈ U}, f D D.1 ∈ em.S D.1.1) ∧
        (∀ D₁ D₂ : {D : Ctx sc // D ∈ U},
          restrictSec Finset.inter_subset_left (f D₁ D₁.1) =
          restrictSec Finset.inter_subset_right (f D₂ D₂.1)) ∧
        f ⟨C, hCU⟩ C = s by
    have hUacyc : (inducedIntersectionGraph sc Finset.univ).IsAcyclic := by
      intro v p hp
      let e : inducedIntersectionGraph sc Finset.univ →g intersectionGraph sc :=
        { toFun := fun x => x.1, map_rel' := fun h => h }
      exact hacyc (p.map e) (hp.map (fun x y h => Subtype.ext h))
    obtain ⟨f, hfmem, hfcomp, hfC₀⟩ :=
      this (Finset.univ : Finset (Ctx sc)).card Finset.univ rfl hUacyc C₀ (Finset.mem_univ C₀) s₀ hs₀
    refine ⟨fun D => f ⟨D, Finset.mem_univ D⟩ D, ⟨fun D => hfmem ⟨D, Finset.mem_univ D⟩,
      fun D₁ D₂ => hfcomp ⟨D₁, Finset.mem_univ D₁⟩ ⟨D₂, Finset.mem_univ D₂⟩⟩, hfC₀⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUcard hUacyc C hCU s hs
    by_cases hle1 : U.card ≤ 1
    · have hUeq : U = {C} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hCU) (by simpa using hle1)).symm
      refine ⟨fun D E => if hEC : E = C then hEC ▸ s else
        Classical.choose (em.nonempty_ctx E.1 E.2), ?_, ?_, ?_⟩
      · intro D
        have hDC : D.1 = C := Finset.mem_singleton.mp (hUeq ▸ D.2)
        rcases D with ⟨Dval, hDmem⟩; dsimp at hDC; subst hDC
        simpa using hs
      · intro D₁ D₂
        have h1 : D₁.1 = C := Finset.mem_singleton.mp (hUeq ▸ D₁.2)
        have h2 : D₂.1 = C := Finset.mem_singleton.mp (hUeq ▸ D₂.2)
        rcases D₁ with ⟨D₁, hD₁⟩; rcases D₂ with ⟨D₂, hD₂⟩
        dsimp at h1 h2; subst h1; subst h2
        rfl
      · simp
    · have hge2 : 2 ≤ Fintype.card {D : Ctx sc // D ∈ U} := by
        rw [Fintype.card_coe]; omega
      obtain ⟨L, hLleaf⟩ := acyclic_exists_leaf hUacyc hge2
      let U' := U.erase L.1
      have hU'sub : U' ⊆ U := Finset.erase_subset L.1 U
      have hU'card : U'.card < n := by
        rw [← hUcard]
        exact Finset.card_erase_lt_of_mem L.2
      have hU'acyc : (inducedIntersectionGraph sc U').IsAcyclic :=
        inducedIntersectionGraph_isAcyclic_mono hU'sub hUacyc
      have hU'ne : U'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hcard0 : U'.card = 0 := by simp [hemp]
        have hcard1 : U'.card = U.card - 1 := Finset.card_erase_of_mem L.2
        omega
      have glue : ∀ (g : {D : Ctx sc // D ∈ U'} → (D : Ctx sc) → Section sc D.1)
          (hgmem : ∀ D, g D D.1 ∈ em.S D.1.1)
          (hgcomp : ∀ D₁ D₂, restrictSec Finset.inter_subset_left (g D₁ D₁.1) =
            restrictSec Finset.inter_subset_right (g D₂ D₂.1))
          (tL : Section sc L.1.1) (htL : tL ∈ em.S L.1.1)
          (hagree : ∀ D : {D : Ctx sc // D ∈ U'}, (L.1.1 ∩ D.1.1).Nonempty →
            restrictSec Finset.inter_subset_left tL =
            restrictSec Finset.inter_subset_right (g D D.1)),
          ∃ f : {D : Ctx sc // D ∈ U} → (D : Ctx sc) → Section sc D.1,
            (∀ D, f D D.1 ∈ em.S D.1.1) ∧
            (∀ D₁ D₂, restrictSec Finset.inter_subset_left (f D₁ D₁.1) =
              restrictSec Finset.inter_subset_right (f D₂ D₂.1)) ∧
            (∀ D (hD : D ∈ U'), f ⟨D, hU'sub hD⟩ D = g ⟨D, hD⟩ D) ∧
            f L L.1 = tL := by
        intro g hgmem hgcomp tL htL hagree
        refine ⟨fun D E => if hEL : E = L.1 then hEL ▸ tL else
            if hDU' : D.1 ∈ U' then g ⟨D.1, hDU'⟩ E else
            Classical.choose (em.nonempty_ctx E.1 E.2), ?_, ?_, ?_, ?_⟩
        · intro D
          by_cases hDL : D.1 = L.1
          · rcases D with ⟨Dval, hDmem⟩; dsimp at hDL; subst hDL
            simpa using htL
          · have hDU' : D.1 ∈ U' := Finset.mem_erase.mpr ⟨hDL, D.2⟩
            simp [hDL, hDU', hgmem ⟨D.1, hDU'⟩]
        · intro D₁ D₂
          by_cases h1 : D₁.1 = L.1 <;> by_cases h2 : D₂.1 = L.1
          · rcases D₁ with ⟨D₁, hD₁⟩; rcases D₂ with ⟨D₂, hD₂⟩
            dsimp at h1 h2; subst h1; subst h2; rfl
          · have h2U' : D₂.1 ∈ U' := Finset.mem_erase.mpr ⟨h2, D₂.2⟩
            rcases D₁ with ⟨D₁, hD₁⟩; dsimp at h1; subst h1
            simp only [↓reduceDIte, h2, h2U']
            by_cases hint : (L.1.1 ∩ D₂.1.1).Nonempty
            · exact hagree ⟨D₂.1, h2U'⟩ hint
            · funext x
              exact False.elim (hint ⟨x.1, x.2⟩)
          · have h1U' : D₁.1 ∈ U' := Finset.mem_erase.mpr ⟨h1, D₁.2⟩
            rcases D₂ with ⟨D₂, hD₂⟩; dsimp at h2; subst h2
            simp only [h1, ↓reduceDIte, h1U']
            by_cases hint : (L.1.1 ∩ D₁.1.1).Nonempty
            · have ha := hagree ⟨D₁.1, h1U'⟩ hint
              funext x
              have hx2 := Finset.mem_inter.mp x.2
              have hx' : x.1 ∈ L.1.1 ∩ D₁.1.1 := Finset.mem_inter.mpr ⟨hx2.2, hx2.1⟩
              exact (congrFun ha ⟨x.1, hx'⟩).symm
            · funext x
              have hx2 := Finset.mem_inter.mp x.2
              have hx' : x.1 ∈ L.1.1 ∩ D₁.1.1 := Finset.mem_inter.mpr ⟨hx2.2, hx2.1⟩
              exact False.elim (hint ⟨x.1, hx'⟩)
          · have h1U' : D₁.1 ∈ U' := Finset.mem_erase.mpr ⟨h1, D₁.2⟩
            have h2U' : D₂.1 ∈ U' := Finset.mem_erase.mpr ⟨h2, D₂.2⟩
            simp only [h1, h2, ↓reduceDIte, h1U', h2U']
            exact hgcomp ⟨D₁.1, h1U'⟩ ⟨D₂.1, h2U'⟩
        · intro D hD
          have hDL : D ≠ L.1 := (Finset.mem_erase.mp hD).1
          simp [hDL, hD]
        · simp
      by_cases hCL : C = L.1
      · by_cases hnbr : ∃ N : {D : Ctx sc // D ∈ U'}, (L.1.1 ∩ N.1.1).Nonempty
        · obtain ⟨N, hLN⟩ := hnbr
          have hLN_adj : (inducedIntersectionGraph sc U).Adj L ⟨N.1, hU'sub N.2⟩ :=
            ⟨(Finset.mem_erase.mp N.2).1.symm, hLN⟩
          let sL : Section sc L.1.1 := hCL ▸ s
          have hsL : sL ∈ em.S L.1.1 := by subst hCL; exact hs
          obtain ⟨sN, hsN, hresN⟩ := em.flasque N.1.1 N.1.2 Finset.inter_subset_right
            (Finset.Subset.refl _) (restrictSec Finset.inter_subset_left sL)
            (em.presheaf Finset.inter_subset_left sL hsL)
          obtain ⟨g, hgmem, hgcomp, hgN⟩ := ih U'.card hU'card U' rfl hU'acyc N.1 N.2 sN hsN
          obtain ⟨f, hfmem, hfcomp, _, hfL⟩ := glue g hgmem hgcomp sL hsL (by
            intro D hLD
            have hLD_adj : (inducedIntersectionGraph sc U).Adj L ⟨D.1, hU'sub D.2⟩ :=
              ⟨(Finset.mem_erase.mp D.2).1.symm, hLD⟩
            have hDN : (⟨D.1, hU'sub D.2⟩ : {x : Ctx sc // x ∈ U}) = ⟨N.1, hU'sub N.2⟩ :=
              hLleaf _ _ hLD_adj hLN_adj
            have hDN' : D = N := Subtype.ext (congrArg (fun z : {x : Ctx sc // x ∈ U} => z.1) hDN)
            subst hDN'
            rw [hgN, hresN])
          refine ⟨f, hfmem, hfcomp, ?_⟩
          rcases L with ⟨Lval, hLmem⟩
          dsimp at hCL sL hfL
          subst hCL
          exact hfL
        · push Not at hnbr
          obtain ⟨N, hNU'⟩ := hU'ne
          obtain ⟨sN, hsN⟩ := em.nonempty_ctx N.1 N.2
          obtain ⟨g, hgmem, hgcomp, _⟩ := ih U'.card hU'card U' rfl hU'acyc N hNU' sN hsN
          let sL : Section sc L.1.1 := hCL ▸ s
          have hsL : sL ∈ em.S L.1.1 := by subst hCL; exact hs
          obtain ⟨f, hfmem, hfcomp, _, hfL⟩ := glue g hgmem hgcomp sL hsL (by
            intro D hLD
            exact False.elim (Finset.not_nonempty_empty ((hnbr D) ▸ hLD)))
          refine ⟨f, hfmem, hfcomp, ?_⟩
          rcases L with ⟨Lval, hLmem⟩
          dsimp at hCL sL hfL
          subst hCL
          exact hfL
      · have hCU' : C ∈ U' := Finset.mem_erase.mpr ⟨hCL, hCU⟩
        obtain ⟨g, hgmem, hgcomp, hgC⟩ := ih U'.card hU'card U' rfl hU'acyc C hCU' s hs
        by_cases hnbr : ∃ N : {D : Ctx sc // D ∈ U'}, (L.1.1 ∩ N.1.1).Nonempty
        · obtain ⟨N, hLN⟩ := hnbr
          have hLN_adj : (inducedIntersectionGraph sc U).Adj L ⟨N.1, hU'sub N.2⟩ :=
            ⟨(Finset.mem_erase.mp N.2).1.symm, hLN⟩
          obtain ⟨tL, htL, hresL⟩ := em.flasque L.1.1 L.1.2 Finset.inter_subset_left
            (Finset.Subset.refl _) (restrictSec Finset.inter_subset_right (g N N.1))
            (em.presheaf Finset.inter_subset_right (g N N.1) (hgmem N))
          obtain ⟨f, hfmem, hfcomp, hfg, _⟩ := glue g hgmem hgcomp tL htL (by
            intro D hLD
            have hLD_adj : (inducedIntersectionGraph sc U).Adj L ⟨D.1, hU'sub D.2⟩ :=
              ⟨(Finset.mem_erase.mp D.2).1.symm, hLD⟩
            have hDN : (⟨D.1, hU'sub D.2⟩ : {x : Ctx sc // x ∈ U}) = ⟨N.1, hU'sub N.2⟩ :=
              hLleaf _ _ hLD_adj hLN_adj
            have hDN' : D = N := Subtype.ext (congrArg (fun z : {x : Ctx sc // x ∈ U} => z.1) hDN)
            subst hDN'
            exact hresL)
          refine ⟨f, hfmem, hfcomp, ?_⟩
          rw [hfg C hCU', hgC]
        · push Not at hnbr
          obtain ⟨tL, htL⟩ := em.nonempty_ctx L.1.1 L.1.2
          obtain ⟨f, hfmem, hfcomp, hfg, _⟩ := glue g hgmem hgcomp tL htL (by
            intro D hLD
            exact False.elim (Finset.not_nonempty_empty ((hnbr D) ▸ hLD)))
          refine ⟨f, hfmem, hfcomp, ?_⟩
          rw [hfg C hCU', hgC]

lemma isLC_implies_not_acyclic {sc : MeasScenario} {em : EmpiricalModel sc}
    {C₀ : Ctx sc} {s₀ : Section sc C₀.1} (hs₀ : s₀ ∈ em.S C₀.1)
    (hLC : IsLC sc em C₀ s₀) : ¬ (intersectionGraph sc).IsAcyclic := by
  intro hacyc
  exact hLC (acyclic_intersectionGraph_extends sc em hacyc C₀ s₀ hs₀)

/-- Helper: construct a context `{A, B} ∈ (jointScenario sc).M` when `sc.M.card ≠ 1`. -/
lemma mk_jointCtx {sc : MeasScenario} (h1 : sc.M.card ≠ 1) {A B : Ctx sc}
    (hne : A ≠ B) (hint : (A.1 ∩ B.1).Nonempty) :
    ({A, B} : Finset (Ctx sc)) ∈ (jointScenario sc).M :=
  (mem_jointScenario_M_of_card_ne_one h1).mpr ⟨A, B, hne, hint, rfl⟩

/-- Line-graph invariance of `IsNonPathConnected` across `liftSubset`. -/
lemma nonPathConnected_liftSubset {sc : MeasScenario} {U : Finset (Ctx sc)}
    (hU : IsNonPathConnected (inducedIntersectionGraph sc U)) :
    sc.M.card ≠ 1 ∧
    IsNonPathConnected (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)) := by
  classical
  have hUcard : 3 ≤ U.card := by
    have := nonPathConnected_card_ge_three hU
    simpa using this
  have hMge3 : 3 ≤ sc.M.card := by
    calc 3 ≤ U.card := hUcard
      _ ≤ Fintype.card (Ctx sc) := Finset.card_le_univ U
      _ = sc.M.card := Fintype.card_coe sc.M
  have h1 : sc.M.card ≠ 1 := by omega
  have hLne : Nonempty {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U} := by
    obtain ⟨v₀⟩ := hU.1.nonempty
    obtain ⟨w₀, hvw₀⟩ := nonPathConnected_exists_neighbor hU v₀
    refine ⟨⟨⟨{v₀.1, w₀.1}, mk_jointCtx h1 hvw₀.1 hvw₀.2⟩, ?_⟩⟩
    rw [mem_liftSubset]
    intro M hM
    rcases mem_pair_or hM with rfl | rfl
    · exact v₀.2
    · exact w₀.2
  refine ⟨h1, ?_, ?_⟩
  · refine { preconnected := fun ⟨P, hPU⟩ ⟨Q, hQU⟩ => ?_, nonempty := hLne }
    have hPsub := mem_liftSubset.mp hPU
    have hQsub := mem_liftSubset.mp hQU
    obtain ⟨A, B, hAB, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp P.2
    obtain ⟨C, D, hCD, _, hQeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp Q.2
    have hAU : A ∈ U := hPsub A (hPeq ▸ Finset.mem_insert_self A {B})
    have hCU : C ∈ U := hQsub C (hQeq ▸ Finset.mem_insert_self C {D})
    obtain ⟨w⟩ := hU.1.preconnected ⟨A, hAU⟩ ⟨C, hCU⟩
    have hwalk_lift : ∀ {x y : {E : Ctx sc // E ∈ U}},
        (inducedIntersectionGraph sc U).Walk x y →
        ∀ (P₁ P₂ : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U}),
          x.1 ∈ P₁.1.1 → y.1 ∈ P₂.1.1 →
          (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Reachable P₁ P₂ := by
      intro x y walk
      induction walk with
      | @nil x =>
        intro P₁ P₂ hx1 hx2
        by_cases heq : P₁ = P₂
        · subst heq; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨fun h => heq (Subtype.ext h), ⟨x.1, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩⟩
      | @cons x z y hxz rest ih =>
        intro P₁ P₂ hx1 hy2
        let E : Ctx (jointScenario sc) := ⟨{x.1, z.1}, mk_jointCtx h1 hxz.1 hxz.2⟩
        have hEU : E ∈ liftSubset sc U := by
          rw [mem_liftSubset]
          intro M hM
          rcases mem_pair_or hM with rfl | rfl
          · exact x.2
          · exact z.2
        have hr1 : (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Reachable P₁ ⟨E, hEU⟩ := by
          by_cases heq : P₁ = ⟨E, hEU⟩
          · rw [heq]
          · exact SimpleGraph.Adj.reachable ⟨fun h => heq (Subtype.ext h),
              ⟨x.1, Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_self x.1 {z.1}⟩⟩⟩
        have hr2 := ih ⟨E, hEU⟩ P₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z.1)) hy2
        exact hr1.trans hr2
    exact hwalk_lift w ⟨P, hPU⟩ ⟨Q, hQU⟩
      (hPeq ▸ Finset.mem_insert_self A {B}) (hQeq ▸ Finset.mem_insert_self C {D})
  · right
    rcases hU.2 with ⟨v, w₁, w₂, w₃, h12, h13, h23, hv1, hv2, hv3⟩ | hnotacyc
    · let e₁ : Ctx (jointScenario sc) := ⟨{v.1, w₁.1}, mk_jointCtx h1 hv1.1 hv1.2⟩
      let e₂ : Ctx (jointScenario sc) := ⟨{v.1, w₂.1}, mk_jointCtx h1 hv2.1 hv2.2⟩
      let e₃ : Ctx (jointScenario sc) := ⟨{v.1, w₃.1}, mk_jointCtx h1 hv3.1 hv3.2⟩
      have heU : ∀ {w : {E : Ctx sc // E ∈ U}} (hvw : (inducedIntersectionGraph sc U).Adj v w),
          (⟨{v.1, w.1}, mk_jointCtx h1 hvw.1 hvw.2⟩ : Ctx (jointScenario sc)) ∈ liftSubset sc U := by
        intro w hvw
        rw [mem_liftSubset]
        intro M hM
        rcases mem_pair_or hM with rfl | rfl
        · exact v.2
        · exact w.2
      have hne_pair : ∀ {a b : {E : Ctx sc // E ∈ U}}, a ≠ b → v ≠ a → v ≠ b →
          ({v.1, a.1} : Finset (Ctx sc)) ≠ {v.1, b.1} := by
        intro a b hab hva hvb heq
        have ha : a.1 ∈ ({v.1, b.1} : Finset (Ctx sc)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a.1)
        rcases mem_pair_or ha with h1' | h2'
        · exact hva (Subtype.ext h1'.symm)
        · exact hab (Subtype.ext h2')
      have h12e : e₁ ≠ e₂ := fun h => hne_pair h12 (fun h' => hv1.1 (congrArg Subtype.val h'))
        (fun h' => hv2.1 (congrArg Subtype.val h')) (congrArg Subtype.val h)
      have h23e : e₂ ≠ e₃ := fun h => hne_pair h23 (fun h' => hv2.1 (congrArg Subtype.val h'))
        (fun h' => hv3.1 (congrArg Subtype.val h')) (congrArg Subtype.val h)
      have h31e : e₃ ≠ e₁ := fun h => hne_pair h13.symm (fun h' => hv3.1 (congrArg Subtype.val h'))
        (fun h' => hv1.1 (congrArg Subtype.val h')) (congrArg Subtype.val h)
      let E₁ : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U} := ⟨e₁, heU hv1⟩
      let E₂ : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U} := ⟨e₂, heU hv2⟩
      let E₃ : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U} := ⟨e₃, heU hv3⟩
      have hadj12 : (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Adj E₁ E₂ :=
        ⟨h12e, ⟨v.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩⟩
      have hadj23 : (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Adj E₂ E₃ :=
        ⟨h23e, ⟨v.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩⟩
      have hadj31 : (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Adj E₃ E₁ :=
        ⟨h31e, ⟨v.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩⟩
      let tri := SimpleGraph.Walk.cons hadj12 (SimpleGraph.Walk.cons hadj23
        (SimpleGraph.Walk.cons hadj31 SimpleGraph.Walk.nil))
      have htrail : tri.IsTrail := by
        have hE12 : E₁ ≠ E₂ := fun h => h12e (congrArg Subtype.val h)
        have hE23 : E₂ ≠ E₃ := fun h => h23e (congrArg Subtype.val h)
        have hE31 : E₃ ≠ E₁ := fun h => h31e (congrArg Subtype.val h)
        simp [tri, SimpleGraph.Walk.isTrail_def, hE12, hE23, hE31, hE12.symm, hE31.symm]
      exact not_acyclic_of_closed_trail tri htrail (by simp [tri])
    · have hex : ∃ (v : {E : Ctx sc // E ∈ U}) (p : (inducedIntersectionGraph sc U).Walk v v),
          p.IsCycle := by
        by_contra hno
        apply hnotacyc
        intro v p hp
        exact hno ⟨v, p, hp⟩
      obtain ⟨v₀, p, hp⟩ := hex
      let mkE : ∀ {a b : {E : Ctx sc // E ∈ U}},
          (inducedIntersectionGraph sc U).Adj a b →
          {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U} := fun {a b} hab =>
        ⟨⟨{a.1, b.1}, mk_jointCtx h1 hab.1 hab.2⟩, by
          rw [mem_liftSubset]
          intro M hM
          rcases mem_pair_or hM with rfl | rfl
          · exact a.2
          · exact b.2⟩
      have hpair_eq_iff : ∀ {a b c d : {E : Ctx sc // E ∈ U}}
          (hab : (inducedIntersectionGraph sc U).Adj a b)
          (hcd : (inducedIntersectionGraph sc U).Adj c d),
          mkE hab = mkE hcd ↔ s(a, b) = s(c, d) := by
        intro a b c d hab hcd
        constructor
        · intro heq
          have hset : ({a.1, b.1} : Finset (Ctx sc)) = {c.1, d.1} :=
            congrArg (fun x => x.1.1) heq
          have ha : a.1 ∈ ({c.1, d.1} : Finset (Ctx sc)) :=
            hset ▸ Finset.mem_insert_self a.1 {b.1}
          have hb : b.1 ∈ ({c.1, d.1} : Finset (Ctx sc)) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b.1)
          rcases mem_pair_or ha with hac | had <;> rcases mem_pair_or hb with hbc | hbd
          · exact False.elim (hab.1 (hac.trans hbc.symm))
          · rw [Subtype.ext hac, Subtype.ext hbd]
          · rw [Subtype.ext had, Subtype.ext hbc, Sym2.eq_swap]
          · exact False.elim (hab.1 (had.trans hbd.symm))
        · intro heq
          rw [Sym2.eq_iff] at heq
          apply Subtype.ext; apply Subtype.ext
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.pair_comm _ _
      cases p with
      | nil => exact False.elim (hp.ne_nil rfl)
      | @cons _ v₁ _ h₀₁ rest =>
        let H := inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)
        have hlift : ∀ {x y : {E : Ctx sc // E ∈ U}}
            (w : (inducedIntersectionGraph sc U).Walk x y)
            (hw : w.edges.Nodup)
            (E₀ : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U})
            (hxE₀ : x.1 ∈ E₀.1.1)
            (hE₀_ne : ∀ {a b} (hab : (inducedIntersectionGraph sc U).Adj a b),
              s(a, b) ∈ w.edges → E₀ ≠ mkE hab),
            ∃ (E_end : {R : Ctx (jointScenario sc) // R ∈ liftSubset sc U})
              (q : H.Walk E₀ E_end),
              y.1 ∈ E_end.1.1 ∧
              q.length = w.length ∧
              q.support.Nodup ∧
              (∀ E ∈ q.support, E = E₀ ∨ ∃ (a b : {E : Ctx sc // E ∈ U})
                (hab : (inducedIntersectionGraph sc U).Adj a b),
                s(a, b) ∈ w.edges ∧ E = mkE hab) := by
          intro x y w
          induction w with
          | nil =>
            intro _ E₀ hxE₀ _
            exact ⟨E₀, SimpleGraph.Walk.nil, hxE₀, rfl, List.nodup_singleton E₀,
              fun E hE => Or.inl (List.mem_singleton.mp hE)⟩
          | @cons a b c hab rest' ih =>
            intro hwnodup E₀ haE₀ hE₀_ne
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hwnodup
            let E₁ := mkE hab
            have hE₀E₁ : E₀ ≠ E₁ := hE₀_ne hab (by simp)
            have hadj : H.Adj E₀ E₁ :=
              ⟨fun h => hE₀E₁ (Subtype.ext h),
               ⟨a.1, Finset.mem_inter.mpr ⟨haE₀, Finset.mem_insert_self a.1 {b.1}⟩⟩⟩
            have hE₁_ne : ∀ {u v} (huv : (inducedIntersectionGraph sc U).Adj u v),
                s(u, v) ∈ rest'.edges → E₁ ≠ mkE huv := by
              intro u v huv hmem heq
              have := (hpair_eq_iff hab huv).mp heq
              exact hwnodup.1 (this ▸ hmem)
            obtain ⟨E_end, q', hcEnd, hq'len, hq'nodup, hq'supp⟩ :=
              ih hwnodup.2 E₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b.1)) hE₁_ne
            refine ⟨E_end, SimpleGraph.Walk.cons hadj q', hcEnd, by simp [hq'len], ?_, ?_⟩
            · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
              refine ⟨?_, hq'nodup⟩
              intro hmem
              rcases hq'supp E₀ hmem with hEq | ⟨u, v, huv, hmem', hEq⟩
              · exact hE₀E₁ hEq
              · exact hE₀_ne huv (by simp [hmem']) hEq
            · intro E hE
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hE
              rcases hE with rfl | hE'
              · exact Or.inl rfl
              · rcases hq'supp E hE' with rfl | ⟨u, v, huv, hmem', rfl⟩
                · exact Or.inr ⟨a, b, hab, by simp, rfl⟩
                · exact Or.inr ⟨u, v, huv, by simp [hmem'], rfl⟩
        have hptrail : (SimpleGraph.Walk.cons h₀₁ rest).edges.Nodup := hp.isTrail.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hptrail
        let E₀ := mkE h₀₁
        have hE₀_ne : ∀ {a b} (hab : (inducedIntersectionGraph sc U).Adj a b),
            s(a, b) ∈ rest.edges → E₀ ≠ mkE hab := by
          intro a b hab hmem heq
          exact hptrail.1 (((hpair_eq_iff h₀₁ hab).mp heq) ▸ hmem)
        obtain ⟨E_end, q, hv₀End, hqlen, hqnodup, _⟩ :=
          hlift rest hptrail.2 E₀
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁.1)) hE₀_ne
        have hrest_ge2 : 2 ≤ rest.length := by
          have := hp.three_le_length
          simp at this
          omega
        have hEend_ne : E_end ≠ E₀ := by
          cases q with
          | nil => simp at hqlen; omega
          | @cons _ E₁ _ _ q' =>
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hqnodup
            intro heq
            exact hqnodup.1 (heq ▸ SimpleGraph.Walk.end_mem_support q')
        have hclose : H.Adj E_end E₀ :=
          ⟨fun h => hEend_ne (Subtype.ext h),
           ⟨v₀.1, Finset.mem_inter.mpr ⟨hv₀End, Finset.mem_insert_self v₀.1 {v₁.1}⟩⟩⟩
        let cyc : H.Walk E₀ E₀ := q.concat hclose
        have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' hqnodup
        have hnotedge : s(E_end, E₀) ∉ q.edges := by
          intro hedge
          cases q with
          | nil => simp at hqlen; omega
          | @cons _ E₁ _ _ q' =>
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge
            rcases hedge with heq | hmem'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨h1', _⟩
              · exact hEend_ne rfl
              · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hqnodup
                cases q' with
                | nil => simp at hqlen; omega
                | @cons _ E₂ _ _ q'' =>
                  have := hqnodup.2
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
                  exact this.1 (h1'.symm ▸ SimpleGraph.Walk.end_mem_support q'')
            · have hE₀in : E₀ ∈ q'.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap])
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hqnodup
              exact hqnodup.1 hE₀in
        have hctrail : cyc.IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
            List.nodup_append]
          refine ⟨hqpath.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
          intro e1 he1 e2 he2 heq
          rw [List.mem_singleton] at he2
          subst he2; subst heq
          exact hnotedge he1
        exact not_acyclic_of_closed_trail cyc hctrail (by simp [cyc])

/-- Helper: given `P ∈ liftSubset sc U` (`sc.M.card ≠ 1`) and `v ∈ U` with `v.1 ∈ P.1`,
extract the other endpoint `w ∈ U` adjacent to `v` with `P.1 = {v.1, w.1}`. -/
private lemma other_endpoint_of_mem {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {U : Finset (Ctx sc)} {P : Ctx (jointScenario sc)} (hPU : P ∈ liftSubset sc U)
    {v : {D : Ctx sc // D ∈ U}} (hvP : v.1 ∈ P.1) :
    ∃ w : {D : Ctx sc // D ∈ U},
      (inducedIntersectionGraph sc U).Adj v w ∧ P.1 = ({v.1, w.1} : Finset (Ctx sc)) := by
  obtain ⟨A, B, hAB, hint, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp P.2
  have hPsub := mem_liftSubset.mp hPU
  have hv_or : v.1 = A ∨ v.1 = B := mem_pair_or (hPeq ▸ hvP)
  rcases hv_or with hA | hB
  · have hBU : B ∈ U := hPsub B (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
    refine ⟨⟨B, hBU⟩, ⟨by rw [hA]; exact hAB, by rw [hA]; exact hint⟩, ?_⟩
    rw [hPeq, hA]
  · have hAU : A ∈ U := hPsub A (hPeq ▸ Finset.mem_insert_self A {B})
    refine ⟨⟨A, hAU⟩, ⟨by rw [hB]; exact hAB.symm, by rw [hB, Finset.inter_comm]; exact hint⟩, ?_⟩
    rw [hPeq, hB, Finset.pair_comm]

/-- Helper: given `P ∈ liftSubset sc U` (`sc.M.card ≠ 1`) and two distinct vertices `u, v ∈ U`
both in `P.1`, deduce `(inducedIntersectionGraph sc U).Adj u v ∧ P.1 = {u.1, v.1}`. -/
private lemma adj_and_eq_of_two_mem {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {U : Finset (Ctx sc)} {P : Ctx (jointScenario sc)} (hPU : P ∈ liftSubset sc U)
    {u v : {D : Ctx sc // D ∈ U}} (huv : u ≠ v) (huP : u.1 ∈ P.1) (hvP : v.1 ∈ P.1) :
    (inducedIntersectionGraph sc U).Adj u v ∧ P.1 = ({u.1, v.1} : Finset (Ctx sc)) := by
  obtain ⟨w, huw, hPeq⟩ := other_endpoint_of_mem h1 hPU huP
  have hv_or : v.1 = u.1 ∨ v.1 = w.1 := mem_pair_or (hPeq ▸ hvP)
  rcases hv_or with hvu | hvw
  · exact False.elim (huv (Subtype.ext hvu.symm))
  · have hwv : w = v := Subtype.ext hvw.symm
    subst hwv
    exact ⟨huw, hPeq⟩

/-- Every acyclic subset `U` (forest) has strictly fewer edges in `liftSubset sc U` than vertices
whenever `U.Nonempty` and `sc.M.card ≠ 1`. -/
lemma forest_liftSubset_card_lt {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {U : Finset (Ctx sc)} (hUne : U.Nonempty)
    (hacyc : (inducedIntersectionGraph sc U).IsAcyclic) :
    (liftSubset sc U).card < U.card := by
  classical
  suffices ∀ n : ℕ, ∀ (U : Finset (Ctx sc)), U.card = n → U.Nonempty →
      (inducedIntersectionGraph sc U).IsAcyclic → (liftSubset sc U).card < U.card by
    exact this U.card U rfl hUne hacyc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUcard hUne hUacyc
    by_cases hle1 : U.card ≤ 1
    · have hcard0 : (liftSubset sc U).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro P hPU
        have hPsub := mem_liftSubset.mp hPU
        obtain ⟨A, B, hAB, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp P.2
        have hAU : A ∈ U := hPsub A (hPeq ▸ Finset.mem_insert_self A {B})
        have hBU : B ∈ U := hPsub B (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
        have h2 : 2 ≤ U.card := by
          calc 2 = ({A, B} : Finset (Ctx sc)).card := (Finset.card_pair hAB).symm
            _ ≤ U.card := Finset.card_le_card (by
                intro x hx
                rcases mem_pair_or hx with rfl | rfl <;> assumption)
        omega
      have hpos : 0 < U.card := Finset.card_pos.mpr hUne
      omega
    · have hge2 : 2 ≤ Fintype.card {D : Ctx sc // D ∈ U} := by
        rw [Fintype.card_coe]; omega
      obtain ⟨L, hLleaf⟩ := acyclic_exists_leaf hUacyc hge2
      let U' := U.erase L.1
      have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem L.2
      have hU'lt : U'.card < n := by omega
      have hU'ne : U'.Nonempty := Finset.card_pos.mp (by omega)
      have hU'acyc : (inducedIntersectionGraph sc U').IsAcyclic :=
        inducedIntersectionGraph_isAcyclic_mono (Finset.erase_subset L.1 U) hUacyc
      have ih_res := ih U'.card hU'lt U' rfl hU'ne hU'acyc
      let inc := (liftSubset sc U).filter (fun P : Ctx (jointScenario sc) => L.1 ∈ P.1)
      have hinc_le1 : inc.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro P₁ hP₁ P₂ hP₂
        simp only [inc, Finset.mem_filter] at hP₁ hP₂
        obtain ⟨w₁, hw₁, h1eq⟩ := other_endpoint_of_mem h1 hP₁.1 hP₁.2
        obtain ⟨w₂, hw₂, h2eq⟩ := other_endpoint_of_mem h1 hP₂.1 hP₂.2
        have hw : w₁ = w₂ := hLleaf w₁ w₂ hw₁ hw₂
        apply Subtype.ext
        rw [h1eq, h2eq, hw]
      have hsub_union : liftSubset sc U ⊆ liftSubset sc U' ∪ inc := by
        intro P hP
        by_cases hLP : L.1 ∈ P.1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, hLP⟩)
        · apply Finset.mem_union_left
          rw [mem_liftSubset]
          intro C hCP
          exact Finset.mem_erase.mpr ⟨fun h => hLP (h ▸ hCP), mem_liftSubset.mp hP C hCP⟩
      have hle : (liftSubset sc U).card ≤ (liftSubset sc U').card + inc.card :=
        (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      omega

/-- Max degree ≤ 2 is preserved by `liftSubset`. -/
lemma liftSubset_not_degGeThree {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {U : Finset (Ctx sc)}
    (hdeg : ¬ HasDegGeThree (inducedIntersectionGraph sc U)) :
    ¬ HasDegGeThree (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)) := by
  rintro ⟨E, F₁, F₂, F₃, h12, h13, h23, hE1, hE2, hE3⟩
  obtain ⟨A, B, hAB, hABint, hEeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp E.1.2
  have hAU : A ∈ U := mem_liftSubset.mp E.2 A (hEeq ▸ Finset.mem_insert_self A {B})
  have hBU : B ∈ U := mem_liftSubset.mp E.2 B (hEeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  let vA : {D : Ctx sc // D ∈ U} := ⟨A, hAU⟩
  let vB : {D : Ctx sc // D ∈ U} := ⟨B, hBU⟩
  have hBA_adj : (inducedIntersectionGraph sc U).Adj vA vB := ⟨hAB, hABint⟩
  have hAB_adj : (inducedIntersectionGraph sc U).Adj vB vA :=
    ⟨hAB.symm, by rw [Finset.inter_comm]; exact hABint⟩
  have classify : ∀ (F : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}),
      (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Adj E F →
      (∃ w : {D : Ctx sc // D ∈ U}, w ≠ vB ∧
        (inducedIntersectionGraph sc U).Adj vA w ∧ F.1.1 = ({A, w.1} : Finset (Ctx sc))) ∨
      (∃ w : {D : Ctx sc // D ∈ U}, w ≠ vA ∧
        (inducedIntersectionGraph sc U).Adj vB w ∧ F.1.1 = ({B, w.1} : Finset (Ctx sc))) := by
    intro F hEF
    obtain ⟨X, hX⟩ := hEF.2
    rw [Finset.mem_inter] at hX
    rcases mem_pair_or (hEeq ▸ hX.1) with rfl | rfl
    · obtain ⟨w, haw, hFeq⟩ := other_endpoint_of_mem h1 F.2 (v := vA) hX.2
      left
      refine ⟨w, fun h => hEF.1 (Subtype.ext (by rw [hEeq, hFeq, h])), haw, hFeq⟩
    · obtain ⟨w, hbw, hFeq⟩ := other_endpoint_of_mem h1 F.2 (v := vB) hX.2
      right
      refine ⟨w, fun h => hEF.1 (Subtype.ext (by rw [hEeq, hFeq, h, Finset.pair_comm])), hbw, hFeq⟩
  have mk_contra_A : ∀ {F G : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}}
      {w₁ w₂ : {D : Ctx sc // D ∈ U}},
      F ≠ G → w₁ ≠ vB → w₂ ≠ vB →
      (inducedIntersectionGraph sc U).Adj vA w₁ →
      (inducedIntersectionGraph sc U).Adj vA w₂ →
      F.1.1 = ({A, w₁.1} : Finset (Ctx sc)) → G.1.1 = ({A, w₂.1} : Finset (Ctx sc)) → False := by
    intro F G w₁ w₂ hFG hw₁B hw₂B hadj1 hadj2 hF hG
    have hw12 : w₁ ≠ w₂ := fun h => hFG (Subtype.ext (Subtype.ext (by rw [hF, hG, h])))
    exact hdeg ⟨vA, vB, w₁, w₂, hw₁B.symm, hw₂B.symm, hw12, hBA_adj, hadj1, hadj2⟩
  have mk_contra_B : ∀ {F G : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}}
      {w₁ w₂ : {D : Ctx sc // D ∈ U}},
      F ≠ G → w₁ ≠ vA → w₂ ≠ vA →
      (inducedIntersectionGraph sc U).Adj vB w₁ →
      (inducedIntersectionGraph sc U).Adj vB w₂ →
      F.1.1 = ({B, w₁.1} : Finset (Ctx sc)) → G.1.1 = ({B, w₂.1} : Finset (Ctx sc)) → False := by
    intro F G w₁ w₂ hFG hw₁A hw₂A hadj1 hadj2 hF hG
    have hw12 : w₁ ≠ w₂ := fun h => hFG (Subtype.ext (Subtype.ext (by rw [hF, hG, h])))
    exact hdeg ⟨vB, vA, w₁, w₂, hw₁A.symm, hw₂A.symm, hw12, hAB_adj, hadj1, hadj2⟩
  rcases classify F₁ hE1 with ⟨w₁, hw₁B, ha₁, hF₁⟩ | ⟨w₁, hw₁A, hb₁, hF₁⟩ <;>
  rcases classify F₂ hE2 with ⟨w₂, hw₂B, ha₂, hF₂⟩ | ⟨w₂, hw₂A, hb₂, hF₂⟩ <;>
  rcases classify F₃ hE3 with ⟨w₃, hw₃B, ha₃, hF₃⟩ | ⟨w₃, hw₃A, hb₃, hF₃⟩
  · exact mk_contra_A h12 hw₁B hw₂B ha₁ ha₂ hF₁ hF₂
  · exact mk_contra_A h12 hw₁B hw₂B ha₁ ha₂ hF₁ hF₂
  · exact mk_contra_A h13 hw₁B hw₃B ha₁ ha₃ hF₁ hF₃
  · exact mk_contra_B h23 hw₂A hw₃A hb₂ hb₃ hF₂ hF₃
  · exact mk_contra_A h23 hw₂B hw₃B ha₂ ha₃ hF₂ hF₃
  · exact mk_contra_B h13 hw₁A hw₃A hb₁ hb₃ hF₁ hF₃
  · exact mk_contra_B h12 hw₁A hw₂A hb₁ hb₂ hF₁ hF₂
  · exact mk_contra_B h12 hw₁A hw₂A hb₁ hb₂ hF₁ hF₂

/-- Acyclicity is preserved by `liftSubset` whenever max degree ≤ 2. -/
lemma liftSubset_isAcyclic {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {U : Finset (Ctx sc)}
    (hacyc : (inducedIntersectionGraph sc U).IsAcyclic)
    (hdeg : ¬ HasDegGeThree (inducedIntersectionGraph sc U)) :
    (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).IsAcyclic := by
  classical
  have unique_inter : ∀ {E₁ E₂ : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}},
      (inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)).Adj E₁ E₂ →
      ∃! v : {D : Ctx sc // D ∈ U}, v.1 ∈ E₁.1.1 ∧ v.1 ∈ E₂.1.1 := by
    intro E₁ E₂ hAdj
    obtain ⟨v, hv⟩ := hAdj.2
    rw [Finset.mem_inter] at hv
    have hvU : v ∈ U := mem_liftSubset.mp E₁.2 v hv.1
    refine ⟨⟨v, hvU⟩, hv, ?_⟩
    intro w hw
    by_contra hne
    have hE₁ := (adj_and_eq_of_two_mem h1 E₁.2 hne hw.1 hv.1).2
    have hE₂ := (adj_and_eq_of_two_mem h1 E₂.2 hne hw.2 hv.2).2
    exact hAdj.1 (Subtype.ext (hE₁.trans hE₂.symm))
  have no_three_at_v : ∀ (v : {D : Ctx sc // D ∈ U})
      (E₁ E₂ E₃ : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}),
      E₁ ≠ E₂ → E₁ ≠ E₃ → E₂ ≠ E₃ →
      v.1 ∈ E₁.1.1 → v.1 ∈ E₂.1.1 → v.1 ∈ E₃.1.1 → False := by
    intro v E₁ E₂ E₃ h12 h13 h23 hv1 hv2 hv3
    obtain ⟨w₁, ha₁, hE₁⟩ := other_endpoint_of_mem h1 E₁.2 hv1
    obtain ⟨w₂, ha₂, hE₂⟩ := other_endpoint_of_mem h1 E₂.2 hv2
    obtain ⟨w₃, ha₃, hE₃⟩ := other_endpoint_of_mem h1 E₃.2 hv3
    exact hdeg ⟨v, w₁, w₂, w₃,
      fun h => h12 (Subtype.ext (Subtype.ext (by rw [hE₁, hE₂, h]))),
      fun h => h13 (Subtype.ext (Subtype.ext (by rw [hE₁, hE₃, h]))),
      fun h => h23 (Subtype.ext (Subtype.ext (by rw [hE₂, hE₃, h]))),
      ha₁, ha₂, ha₃⟩
  intro E₀ p hp
  let H := inducedIntersectionGraph (jointScenario sc) (liftSubset sc U)
  let G := inducedIntersectionGraph sc U
  cases p with
  | nil => exact False.elim (hp.ne_nil rfl)
  | @cons _ E₁ _ h01 rest =>
    obtain ⟨v₀, ⟨hv₀0, hv₀1⟩, _⟩ := unique_inter h01
    have htrace : ∀ {A B : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U}}
        (w : H.Walk A B) (hwnodup : w.support.Nodup)
        (E_prev : {P : Ctx (jointScenario sc) // P ∈ liftSubset sc U})
        (hprev_not : ∀ E ∈ w.support, E ≠ E_prev)
        (v_start : {D : Ctx sc // D ∈ U})
        (hvs_prev : v_start.1 ∈ E_prev.1.1) (hvs_A : v_start.1 ∈ A.1.1),
        ∃ (v_end : {D : Ctx sc // D ∈ U}) (q : G.Walk v_start v_end),
          v_end.1 ∈ B.1.1 ∧
          q.length = w.length ∧
          (∀ e ∈ q.edges, ∃ E ∈ w.support, E ≠ B ∧
            ∃ a b : {D : Ctx sc // D ∈ U}, e = s(a, b) ∧ E.1.1 = ({a.1, b.1} : Finset (Ctx sc))) ∧
          q.IsTrail ∧
          (∀ (u : {D : Ctx sc // D ∈ U}), u.1 ∈ B.1.1 → u ≠ v_end →
            G.Adj v_end u ∧ B.1.1 = ({v_end.1, u.1} : Finset (Ctx sc))) := by
      intro A B w
      induction w with
      | @nil A =>
        intro _ _ _ v_start _ hvs_A
        refine ⟨v_start, SimpleGraph.Walk.nil, hvs_A, rfl,
          fun e he => by simp at he, SimpleGraph.Walk.IsTrail.nil, ?_⟩
        intro u hu hne
        exact adj_and_eq_of_two_mem h1 A.2 hne.symm hvs_A hu
      | @cons A C B hAC rest' ih =>
        intro hwnodup E_prev hprev_not v_start hvs_prev hvs_A
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hwnodup
        have hA_ne_prev : A ≠ E_prev := hprev_not A (by simp)
        have hC_ne_prev : C ≠ E_prev := hprev_not C (by simp [SimpleGraph.Walk.start_mem_support])
        have hA_ne_C : A ≠ C := fun h => hAC.1 (congrArg Subtype.val h)
        obtain ⟨v_mid, ⟨hvm_A, hvm_C⟩, _⟩ := unique_inter hAC
        have hvne : v_start ≠ v_mid := by
          intro heq
          subst heq
          exact no_three_at_v v_start E_prev A C hA_ne_prev.symm hC_ne_prev.symm hA_ne_C
            hvs_prev hvs_A hvm_C
        have hA_adj := adj_and_eq_of_two_mem h1 A.2 hvne hvs_A hvm_A
        have hA_not_rest : ∀ E ∈ rest'.support, E ≠ A := fun E hE hEA =>
          hwnodup.1 (hEA ▸ hE)
        obtain ⟨v_end, q', hve_B, hq'len, hq'edges, hq'trail, hBend⟩ :=
          ih hwnodup.2 A hA_not_rest v_mid hvm_A hvm_C
        have hnot_in_q' : s(v_start, v_mid) ∉ q'.edges := by
          intro hmem
          obtain ⟨E, hErest, _, a, b, heq, hEeq⟩ := hq'edges _ hmem
          have hEA : E = A := by
            apply Subtype.ext; apply Subtype.ext
            rw [hEeq, hA_adj.2]
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          exact hA_not_rest E hErest hEA
        refine ⟨v_end, SimpleGraph.Walk.cons hA_adj.1 q', hve_B, by simp [hq'len], ?_, ?_, hBend⟩
        · intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · refine ⟨A, by simp, fun hAB => hwnodup.1 (hAB ▸ SimpleGraph.Walk.end_mem_support rest'),
              v_start, v_mid, rfl, hA_adj.2⟩
          · obtain ⟨E, hErest, hEB, a, b, heq, hEeq⟩ := hq'edges e he'
            exact ⟨E, by simp [hErest], hEB, a, b, heq, hEeq⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨hnot_in_q', hq'trail.edges_nodup⟩
    cases hrev : rest.reverse with
    | nil =>
      have hlen0 : rest.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hrev
        simpa using this
      have h3 := hp.three_le_length
      simp [hlen0] at h3
    | @cons _ E_last _ h0last rest_rev' =>
      let rest_init : H.Walk E₁ E_last := rest_rev'.reverse
      have hrest_eq : rest = rest_init.concat h0last.symm := by
        have := congrArg SimpleGraph.Walk.reverse hrev
        simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at this
        exact this
      have hnodup_rest : rest.support.Nodup := hp.support_nodup
      rw [hrest_eq, SimpleGraph.Walk.support_concat, List.nodup_append] at hnodup_rest
      have hE₀_not_init : ∀ E ∈ rest_init.support, E ≠ E₀ := by
        intro E hE hEE₀
        exact hnodup_rest.2.2 E hE E₀ (List.mem_singleton_self E₀) hEE₀
      obtain ⟨v_end, q, hve_last, hqlen, hqedges, hqtrail, hlast_end⟩ :=
        htrace rest_init hnodup_rest.1 E₀ hE₀_not_init v₀ hv₀0 hv₀1
      obtain ⟨v_close, ⟨hvc_last, hvc_0⟩, _⟩ := unique_inter h0last.symm
      have hinit_pos : 1 ≤ rest_init.length := by
        have h3 := hp.three_le_length
        rw [SimpleGraph.Walk.length_cons, hrest_eq, SimpleGraph.Walk.length_concat] at h3
        omega
      have hvc_ne_ve : v_close ≠ v_end := by
        cases hqrev : q.reverse with
        | nil =>
          have : q.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hqrev
            simpa using this
          omega
        | @cons _ u_prev _ hlast_q _ =>
          have hmem_e : s(v_end, u_prev) ∈ q.edges := by
            have : s(v_end, u_prev) ∈ q.reverse.edges := by rw [hqrev]; simp
            rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
          obtain ⟨E_prev, hEp_in, hEp_ne_last, a, b, heq, hEp_eq⟩ := hqedges _ hmem_e
          have hve_Ep : v_end.1 ∈ E_prev.1.1 := by
            rw [hEp_eq]
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hEp_ne_0 : E_prev ≠ E₀ := hE₀_not_init E_prev hEp_in
          have hElast_ne_0 : E_last ≠ E₀ := fun h => h0last.1 (congrArg Subtype.val h).symm
          intro heq_v
          subst heq_v
          exact no_three_at_v v_close E_prev E_last E₀ hEp_ne_last hEp_ne_0 hElast_ne_0
            hve_Ep hvc_last hvc_0
      have hvc_ne_v₀ : v_close ≠ v₀ := by
        have hElast_ne_0 : E_last ≠ E₀ := fun h => h0last.1 (congrArg Subtype.val h).symm
        have hE₁_ne_0 : E₁ ≠ E₀ := fun h => h01.1 (congrArg Subtype.val h).symm
        have hElast_ne_E₁ : E_last ≠ E₁ := by
          intro heq
          have hnd := hnodup_rest.1
          generalize hri : rest_init = ri at hinit_pos hnd
          cases ri with
          | nil => simp at hinit_pos
          | @cons _ X _ _ r2 =>
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (heq ▸ SimpleGraph.Walk.end_mem_support r2)
        intro heq_v
        subst heq_v
        exact no_three_at_v v_close E_last E₀ E₁ hElast_ne_0 hElast_ne_E₁ hE₁_ne_0.symm
          hvc_last hv₀0 hv₀1
      obtain ⟨hlast_adj, hElast_eq⟩ := hlast_end v_close hvc_last hvc_ne_ve
      have h0_adj := adj_and_eq_of_two_mem h1 E₀.2 hvc_ne_v₀ hvc_0 hv₀0
      let q_closed : G.Walk v₀ v₀ := (q.concat hlast_adj).concat h0_adj.1
      have hnot_last : s(v_end, v_close) ∉ q.edges := by
        intro hmem
        obtain ⟨E, _, hE_ne_last, a, b, heq, hEeq⟩ := hqedges _ hmem
        apply hE_ne_last
        apply Subtype.ext; apply Subtype.ext
        rw [hEeq, hElast_eq]
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      have hnot_0 : s(v_close, v₀) ∉ (q.concat hlast_adj).edges := by
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | heq)
        · obtain ⟨E, hEin, _, a, b, heq, hEeq⟩ := hqedges _ hmem
          apply hE₀_not_init E hEin
          apply Subtype.ext; apply Subtype.ext
          rw [hEeq, h0_adj.2]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.pair_comm _ _
        · have hElast_ne_0 : E_last ≠ E₀ := fun h => h0last.1 (congrArg Subtype.val h).symm
          apply hElast_ne_0
          apply Subtype.ext; apply Subtype.ext
          rw [hElast_eq, h0_adj.2]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1', h2'⟩ | ⟨_, h2'⟩
          · exact False.elim (hvc_ne_v₀ h2'.symm)
          · rw [h2', Finset.pair_comm]
      have hctrail : q_closed.IsTrail := by
        have h1tr : (q.concat hlast_adj).IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
            List.nodup_append]
          refine ⟨hqtrail.edges_nodup, List.nodup_singleton _, fun e1 h1' e2 h2' heq => ?_⟩
          rw [List.mem_singleton] at h2'; subst h2'; subst heq; exact hnot_last h1'
        rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
          List.nodup_append]
        refine ⟨h1tr.edges_nodup, List.nodup_singleton _, fun e1 h1' e2 h2' heq => ?_⟩
        rw [List.mem_singleton] at h2'; subst h2'; subst heq; exact hnot_0 h1'
      exact not_acyclic_of_closed_trail q_closed hctrail (by simp [q_closed]) hacyc

/-- Iterated path-vanishing bound: if `(iterJoint j p).1.M.card ≠ 1` for all `j < k` and `U`
is acyclic with max degree ≤ 2, then `(iterLiftSubset k p U).card ≤ U.card - k`. -/
lemma iterLiftSubset_path_card_le (k : ℕ) (p : ModelPair)
    (hcard_ne1 : ∀ j < k, (iterJoint j p).1.M.card ≠ 1)
    {U : Finset (Ctx p.1)}
    (hacyc : (inducedIntersectionGraph p.1 U).IsAcyclic)
    (hdeg : ¬ HasDegGeThree (inducedIntersectionGraph p.1 U)) :
    (inducedIntersectionGraph (iterJoint k p).1 (iterLiftSubset k p U)).IsAcyclic ∧
    ¬ HasDegGeThree (inducedIntersectionGraph (iterJoint k p).1 (iterLiftSubset k p U)) ∧
    (iterLiftSubset k p U).card ≤ U.card - k := by
  induction k with
  | zero =>
    exact ⟨hacyc, hdeg, by change U.card ≤ U.card - 0; omega⟩
  | succ k ih =>
    obtain ⟨hacyc_k, hdeg_k, hle_k⟩ := ih (fun j hj => hcard_ne1 j (Nat.lt_succ_of_lt hj))
    have hne1_k : (iterJoint k p).1.M.card ≠ 1 := hcard_ne1 k (Nat.lt_succ_self k)
    refine ⟨liftSubset_isAcyclic hne1_k hacyc_k hdeg_k,
      liftSubset_not_degGeThree hne1_k hdeg_k, ?_⟩
    by_cases hne : (iterLiftSubset k p U).Nonempty
    · have hlt := forest_liftSubset_card_lt hne1_k hne hacyc_k
      change (liftSubset (iterJoint k p).1 (iterLiftSubset k p U)).card ≤ U.card - (k + 1)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (liftSubset (iterJoint k p).1 (iterLiftSubset k p U)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro P hP
        obtain ⟨C, hCP⟩ := (iterJoint (k + 1) p).1.nonempty_ctx P.1 P.2
        have hC := mem_liftSubset.mp hP C hCP
        rw [hne] at hC
        exact Finset.notMem_empty C hC
      change (liftSubset (iterJoint k p).1 (iterLiftSubset k p U)).card ≤ U.card - (k + 1)
      omega

/-- If `intersectionGraph p.1` is not acyclic, then `(iterJoint j p).1.M.card ≠ 1` for all `j`. -/
lemma iterJoint_card_ne_one_of_not_acyclic (p : ModelPair)
    (hnotacyc : ¬ (intersectionGraph p.1).IsAcyclic) (j : ℕ) :
    (iterJoint j p).1.M.card ≠ 1 := by
  have hnon_univ : Nonempty {C : Ctx p.1 // C ∈ (Finset.univ : Finset (Ctx p.1))} := by
    obtain ⟨C, hC⟩ := p.1.nonempty_cover
    exact ⟨⟨⟨C, hC⟩, Finset.mem_univ _⟩⟩
  have huniv : IsNonPathConnected (inducedIntersectionGraph p.1 Finset.univ) := by
    refine ⟨{ preconnected := fun ⟨A, _⟩ ⟨B, _⟩ => ?_, nonempty := hnon_univ }, Or.inr ?_⟩
    · have hrel := p.1.connected A.1 A.2 B.1 B.2
      suffices ∀ U V, Relation.ReflTransGen (fun X Y => X ∈ p.1.M ∧ Y ∈ p.1.M ∧ (X ∩ Y).Nonempty) U V →
          ∀ (hU : U ∈ p.1.M) (hV : V ∈ p.1.M),
          (inducedIntersectionGraph p.1 Finset.univ).Reachable
            ⟨⟨U, hU⟩, Finset.mem_univ _⟩ ⟨⟨V, hV⟩, Finset.mem_univ _⟩ by
        exact this A.1 B.1 hrel A.2 B.2
      intro U V hwalk
      induction hwalk with
      | refl => intro hU _; exact SimpleGraph.Reachable.refl _
      | @tail X Y _ hXY ih =>
        intro hU hY
        have hr := ih hU hXY.1
        by_cases hEq : X = Y
        · subst hEq; exact hr
        · exact hr.trans (SimpleGraph.Adj.reachable ⟨fun h => hEq (congrArg Subtype.val h), hXY.2.2⟩)
    · intro hacyc
      apply hnotacyc
      intro v q hq
      let e : intersectionGraph p.1 →g inducedIntersectionGraph p.1 Finset.univ :=
        { toFun := fun x => ⟨x, Finset.mem_univ x⟩, map_rel' := fun h => h }
      exact hacyc (q.map e) (hq.map (fun _ _ h => congrArg Subtype.val h))
  suffices ∀ n : ℕ,
      IsNonPathConnected (inducedIntersectionGraph (iterJoint n p).1 (iterLiftSubset n p Finset.univ)) by
    have hcard := nonPathConnected_card_ge_three (this j)
    rw [Fintype.card_coe] at hcard
    have hle : (iterLiftSubset j p Finset.univ).card ≤ (iterJoint j p).1.M.card := by
      calc (iterLiftSubset j p Finset.univ).card
          ≤ Fintype.card (Ctx (iterJoint j p).1) := Finset.card_le_univ _
        _ = (iterJoint j p).1.M.card := Fintype.card_coe _
    omega
  intro n
  induction n with
  | zero => exact huniv
  | succ n ih => exact (nonPathConnected_liftSubset ih).2

/-! ### Section 4: Parts 1 and 2 of `CechCohomologyStabilization.statement` -/

/-- Reverse direction of depth-0 characterization: `HasDepth0PureNonPathWitness` implies
all-depth escape `∀ k, ¬ IsCLCk R k`. -/
theorem not_isCLCk_all_of_depth0_witness (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1)
    (hwit : HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀) :
    ∀ k : ℕ, ¬ IsCLCk R k sc em C₀ s₀ := by
  classical
  obtain ⟨F₀, U₀, hF₀ker, hF₀C₀, hC₀U₀, hU₀pure, hU₀conn, hU₀nonpath⟩ := hwit
  have hU₀npc : IsNonPathConnected (inducedIntersectionGraph sc U₀) := ⟨hU₀conn, hU₀nonpath⟩
  have hiter : ∀ k : ℕ,
      ∃ (F : CechC0 R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2)
        (U : Finset (Ctx (iterJoint k ⟨sc, em⟩).1))
        (P : Ctx (iterJoint k ⟨sc, em⟩).1)
        (t : Section (iterJoint k ⟨sc, em⟩).1 P.1)
        (ht : t ∈ (iterJoint k ⟨sc, em⟩).2.S P.1),
        F ∈ LinearMap.ker (delta0 R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) ∧
        IsNonPathConnected (inducedIntersectionGraph (iterJoint k ⟨sc, em⟩).1 U) ∧
        (∀ Q ∈ U, ∃ (s : Section (iterJoint k ⟨sc, em⟩).1 Q.1)
          (hs : s ∈ (iterJoint k ⟨sc, em⟩).2.S Q.1), F Q = basis R ⟨s, hs⟩) ∧
        P ∈ U ∧ F P = basis R ⟨t, ht⟩ ∧
        (⟨C₀, s₀⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ P t := by
    intro k
    induction k with
    | zero =>
      refine ⟨F₀, U₀, C₀, s₀, hs₀, LinearMap.mem_ker.mpr hF₀ker, hU₀npc, hU₀pure, hC₀U₀, hF₀C₀,
        Finset.mem_singleton_self _⟩
    | succ k ih =>
      obtain ⟨Fk, Uk, Pk, tk, htk, hFkker, hUknpc, hUkpure, hPkUk, hFkPk, hflatk⟩ := ih
      obtain ⟨hcard_ne1, hUk1npc⟩ := nonPathConnected_liftSubset hUknpc
      obtain ⟨Fk1, hFk1ker, _, hFk1pure⟩ :=
        part2_cocycle_lift R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 Fk hFkker
      have hUk1pure : ∀ Q ∈ liftSubset (iterJoint k ⟨sc, em⟩).1 Uk,
          ∃ (s : Section (jointScenario (iterJoint k ⟨sc, em⟩).1) Q.1)
            (hs : s ∈ (jointModel (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2).S Q.1),
            Fk1 Q = basis R ⟨s, hs⟩ := by
        intro Q hQU
        obtain ⟨A, B, hAB, _, hQeq⟩ := (mem_jointScenario_M_of_card_ne_one hcard_ne1).mp Q.2
        have hAU : A ∈ Uk := mem_liftSubset.mp hQU A (hQeq ▸ Finset.mem_insert_self A {B})
        have hBU : B ∈ Uk := mem_liftSubset.mp hQU B (hQeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
        obtain ⟨sA, hsA, hFA⟩ := hUkpure A hAU
        obtain ⟨sB, hsB, hFB⟩ := hUkpure B hBU
        have hagree : restrictSec Finset.inter_subset_left sA =
            restrictSec Finset.inter_subset_right sB := by
          have hker := ker_delta0_inter_eq R hFkker A B
          rw [hFA, hFB, resMap_basis, resMap_basis] at hker
          exact congrArg Subtype.val (basis_injective R hker)
        obtain ⟨tQ, htQmem, htQA, htQB⟩ := mk_pair_joint_mem hAB sA hsA sB hsB hagree.symm
        have htQ' : ∃ (s : Section (jointScenario (iterJoint k ⟨sc, em⟩).1) Q.1)
            (hs : s ∈ (jointModel (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2).S Q.1),
            ∀ (C : {C : Ctx (iterJoint k ⟨sc, em⟩).1 // C ∈ Q.1}),
              Fk C.1 = basis R ⟨s C, ((mem_jointModel_S _ _ Q.1 s).mp hs).1 C⟩ := by
          rcases Q with ⟨Qval, hQmem⟩
          dsimp at hQeq
          subst hQeq
          refine ⟨tQ, htQmem, ?_⟩
          intro ⟨C, hC⟩
          rcases mem_pair_or hC with rfl | rfl
          · convert hFA using 2; exact Subtype.ext (by convert htQA; rfl)
          · convert hFB using 2; exact Subtype.ext (by convert htQB; rfl)
        obtain ⟨s, hs, hFs⟩ := htQ'
        exact ⟨s, hs, hFk1pure Q s hs hFs⟩
      obtain ⟨Qk, hPQadj⟩ := nonPathConnected_exists_neighbor hUknpc ⟨Pk, hPkUk⟩
      let Pk1 : Ctx (jointScenario (iterJoint k ⟨sc, em⟩).1) :=
        ⟨{Pk, Qk.1}, mk_jointCtx hcard_ne1 hPQadj.1 hPQadj.2⟩
      have hPk1U : Pk1 ∈ liftSubset (iterJoint k ⟨sc, em⟩).1 Uk := by
        rw [mem_liftSubset]
        intro M hM
        rcases mem_pair_or hM with rfl | rfl
        · exact hPkUk
        · exact Qk.2
      obtain ⟨sQ, hsQ, hFQ⟩ := hUkpure Qk.1 Qk.2
      have hagreePQ : restrictSec Finset.inter_subset_left tk =
          restrictSec Finset.inter_subset_right sQ := by
        have hker := ker_delta0_inter_eq R hFkker Pk Qk.1
        rw [hFkPk, hFQ, resMap_basis, resMap_basis] at hker
        exact congrArg Subtype.val (basis_injective R hker)
      obtain ⟨tk1, htk1, htk1P, htk1Q⟩ := mk_pair_joint_mem hPQadj.1 tk htk sQ hsQ hagreePQ.symm
      have hFk1Pk1 : Fk1 Pk1 = basis R ⟨tk1, htk1⟩ := by
        apply hFk1pure Pk1 tk1 htk1
        intro ⟨C, hC⟩
        rcases mem_pair_or hC with rfl | rfl
        · convert hFkPk using 2; exact Subtype.ext (by convert htk1P; rfl)
        · convert hFQ using 2; exact Subtype.ext (by convert htk1Q; rfl)
      have hflatk1 : (⟨C₀, s₀⟩ : LocalSec sc) ∈ flatten (k + 1) ⟨sc, em⟩ Pk1 tk1 := by
        simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨Pk, Finset.mem_insert_self Pk {Qk.1}, ?_⟩
        have hPeq : tk1 ⟨Pk, Finset.mem_insert_self Pk {Qk.1}⟩ = tk := htk1P
        exact hPeq.symm ▸ hflatk
      exact ⟨Fk1, liftSubset (iterJoint k ⟨sc, em⟩).1 Uk, Pk1, tk1, htk1,
        hFk1ker, hUk1npc, hUk1pure, hPk1U, hFk1Pk1, hflatk1⟩
  intro k hCLCk
  obtain ⟨Fk, _, Pk, tk, htk, hFkker, _, _, _, hFkPk, hflatk⟩ := hiter k
  have hnotCLC : ¬ IsCLC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 Pk tk htk :=
    (not_isCLC_iff R _ _ Pk tk htk).mpr ⟨Fk, hFkker, hFkPk⟩
  exact hnotCLC (hCLCk Pk tk htk hflatk)

/-- Forward direction of depth-0 characterization: under `IsLC`, escaping depth `|M| - 1`
yields `HasDepth0PureNonPathWitness`. -/
theorem depth0_witness_of_not_isCLCk_pred (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1)
    (hLC : IsLC sc em C₀ s₀)
    (hnot : ¬ IsCLCk R (sc.M.card - 1) sc em C₀ s₀) :
    HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀ := by
  classical
  simp only [IsCLCk, not_forall] at hnot
  obtain ⟨P, t, ht, hflat, hnotCLC⟩ := hnot
  obtain ⟨F, hFker, hFP⟩ := (not_isCLC_iff R _ _ P t ht).mp hnotCLC
  obtain ⟨F₀, hF₀ker, hF₀all⟩ := iter_project_cocycle_all R (sc.M.card - 1) ⟨sc, em⟩ F hFker
  obtain ⟨hF₀flat, hF₀supp⟩ := hF₀all P t ht hFP
  let U := ctxSupport (sc.M.card - 1) ⟨sc, em⟩ P
  have hC₀U : C₀ ∈ U := mem_ctxSupport_of_mem_flatten (sc.M.card - 1) ⟨sc, em⟩ P t hflat
  have hF₀C₀ : F₀ C₀ = basis R ⟨s₀, hs₀⟩ := by
    obtain ⟨_, hEq⟩ := hF₀flat C₀ s₀ hflat
    exact hEq
  have hUconn : (inducedIntersectionGraph sc U).Connected :=
    ctxSupport_connected (sc.M.card - 1) ⟨sc, em⟩ P
  have hUcard_le : U.card ≤ sc.M.card - 1 := by
    have hle_all : U.card ≤ sc.M.card := by
      calc U.card ≤ Fintype.card (Ctx sc) := Finset.card_le_univ U
        _ = sc.M.card := Fintype.card_coe sc.M
    by_contra hgt
    have heq : U.card = sc.M.card := by omega
    have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by rwa [Fintype.card_coe])
    have hallpure : ∀ C : Ctx sc, ∃ (s : Section sc C.1) (hs : s ∈ em.S C.1), F₀ C = basis R ⟨s, hs⟩ :=
      fun C => hF₀supp C (by change C ∈ U; rw [hUuniv]; exact Finset.mem_univ C)
    let f : (C : Ctx sc) → Section sc C.1 := fun C => Classical.choose (hallpure C)
    have hf : ∀ C : Ctx sc, ∃ hs : f C ∈ em.S C.1, F₀ C = basis R ⟨f C, hs⟩ :=
      fun C => Classical.choose_spec (hallpure C)
    have hcomp : IsCompatibleFamily sc em f := by
      refine ⟨fun C => (hf C).1, fun C C' => ?_⟩
      obtain ⟨_, hF1⟩ := hf C
      obtain ⟨_, hF2⟩ := hf C'
      have hker := ker_delta0_inter_eq R hF₀ker C C'
      rw [hF1, hF2, resMap_basis, resMap_basis] at hker
      exact congrArg Subtype.val (basis_injective R hker)
    have hfC₀ : f C₀ = s₀ := by
      obtain ⟨_, hF1⟩ := hf C₀
      rw [hF₀C₀] at hF1
      exact congrArg Subtype.val (basis_injective R hF1.symm)
    exact hLC ⟨f, hcomp, hfC₀⟩
  have hnonpath : HasDegGeThree (inducedIntersectionGraph sc U) ∨
      ¬ (inducedIntersectionGraph sc U).IsAcyclic := by
    by_contra hpath
    push Not at hpath
    have hnotacyc_sc : ¬ (intersectionGraph sc).IsAcyclic := isLC_implies_not_acyclic hs₀ hLC
    have hne1 : ∀ j < sc.M.card - 1, (iterJoint j ⟨sc, em⟩).1.M.card ≠ 1 :=
      fun j _ => iterJoint_card_ne_one_of_not_acyclic ⟨sc, em⟩ hnotacyc_sc j
    have hcard0 := (iterLiftSubset_path_card_le (sc.M.card - 1) ⟨sc, em⟩ hne1 hpath.2 hpath.1).2.2
    have hP_in : P ∈ iterLiftSubset (sc.M.card - 1) ⟨sc, em⟩ U :=
      (mem_iterLiftSubset_iff (sc.M.card - 1) ⟨sc, em⟩ U P).mpr (Finset.Subset.refl _)
    have hpos : 0 < (iterLiftSubset (sc.M.card - 1) ⟨sc, em⟩ U).card :=
      Finset.card_pos.mpr ⟨P, hP_in⟩
    omega
  exact ⟨F₀, U, LinearMap.mem_ker.mp hF₀ker, hF₀C₀, hC₀U, hF₀supp, hUconn, hnonpath⟩

/-- Part 1 of `CechCohomologyStabilization.statement`. -/
theorem part1_local_stabilization (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) :
    (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → IsCLCk R k₁ sc em C₀ s₀ → IsCLCk R k₂ sc em C₀ s₀) ∧
    (IsLC sc em C₀ s₀ →
      ((∃ k : ℕ, IsCLCk R k sc em C₀ s₀) ↔
        IsCLCk R (sc.M.card - 1) sc em C₀ s₀) ∧
      ((∀ k : ℕ, ¬ IsCLCk R k sc em C₀ s₀) ↔
        HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀)) := by
  refine ⟨fun _ _ hle h => isCLCk_mono R sc em C₀ s₀ hle h, fun hLC => ?_⟩
  have hchar : (∀ k : ℕ, ¬ IsCLCk R k sc em C₀ s₀) ↔
      HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀ :=
    ⟨fun hall => depth0_witness_of_not_isCLCk_pred R sc em C₀ s₀ hs₀ hLC (hall (sc.M.card - 1)),
     not_isCLCk_all_of_depth0_witness R sc em C₀ s₀ hs₀⟩
  refine ⟨?_, hchar⟩
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnot
    have hwit := depth0_witness_of_not_isCLCk_pred R sc em C₀ s₀ hs₀ hLC hnot
    exact not_isCLCk_all_of_depth0_witness R sc em C₀ s₀ hs₀ hwit k hk
  · exact fun h => ⟨sc.M.card - 1, h⟩

/-- Part 2 of `CechCohomologyStabilization.statement`. -/
theorem part2_strong_stabilization (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc) :
    (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      IsCSC R (iterJoint k₁ ⟨sc, em⟩).1 (iterJoint k₁ ⟨sc, em⟩).2 →
      IsCSC R (iterJoint k₂ ⟨sc, em⟩).1 (iterJoint k₂ ⟨sc, em⟩).2) ∧
    ((∃ k : ℕ, IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) ↔
      IsCSC R (iterJoint (sc.M.card - 1) ⟨sc, em⟩).1 (iterJoint (sc.M.card - 1) ⟨sc, em⟩).2) := by
  refine ⟨fun _ _ hle h => isCSC_mono R sc em hle h, ?_⟩
  constructor
  · rintro ⟨k, hk⟩
    have hSC : IsSC sc em := isCSC_iterJoint_implies_isSC R k hk
    by_contra hnot
    simp only [IsCSC, not_forall] at hnot
    obtain ⟨P, t, ht, hnotCLC⟩ := hnot
    obtain ⟨⟨⟨C₀, s₀⟩, hflat⟩, hmem⟩ := flatten_nonempty_and_mem (sc.M.card - 1) P t ht
    have hs₀ : s₀ ∈ em.S C₀.1 := hmem ⟨C₀, s₀⟩ hflat
    have hnotCLCk : ¬ IsCLCk R (sc.M.card - 1) sc em C₀ s₀ :=
      fun h => hnotCLC (h P t ht hflat)
    have hwit := depth0_witness_of_not_isCLCk_pred R sc em C₀ s₀ hs₀ (hSC C₀ s₀ hs₀) hnotCLCk
    have hnot_k := not_isCLCk_all_of_depth0_witness R sc em C₀ s₀ hs₀ hwit k
    apply hnot_k
    intro Q tQ htQ _
    exact hk Q tQ htQ
  · exact fun h => ⟨sc.M.card - 1, h⟩

end CechCohomologyStabilization
