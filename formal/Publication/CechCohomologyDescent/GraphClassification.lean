import Publication.CechCohomologyDescent.CyclicCompleteness

namespace CechCohomologyDescent

open scoped BigOperators

/-!
# Diamond Refutation (Part 3) and Complete Graph Classification (Part 4)

Proves:
- **Part 3 (`part3_diamond_refutation`)**: On the 4-vertex, 5-edge diamond graph `K₄ - e`, there is
  a single strongly contextual empirical model `em` satisfying Carù's Cyclic Contextuality Property
  (`HasCCP`) and a single fixed logically contextual section `(C₀, s₀)` such that for **every**
  nontrivial commutative ring `R` and **every** iteration depth `k : ℕ`,
    `¬ IsCSC R ... ∧ ¬ IsCLCk R k diamondScenario em C₀ s₀`.
  This simultaneously refutes Carù (`arXiv:1807.04203`) Proposition 8.1, Theorem 8.3 (CCP), and
  Conjecture 9.1.
- **Part 4 (`part4_graph_classification`)**: Complete two-way site classification for every
  connected finite simple graph `G` on `Fin n` (`n ≥ 2`) and every nontrivial commutative ring `R`:
  both local (`LC ↔ CLC_R^{(k)}`) and strong (`SC ↔ CSC_R^{(k)}`) iterated Čech cohomology
  completeness hold for all finite outcome assignments and all empirical models on `G` if and only
  if `G.IsTree ∨ IsSimpleCycle G`.
-/

/-! ### Helper: Edges as contexts in `graphScenario` -/

section GraphHelpers

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {hconn : G.Connected} {hn : 2 ≤ n}
  {O : Fin n → Type} [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]

private noncomputable def mkEdgeCtx (hconn : G.Connected) (hn : 2 ≤ n)
    (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
    {u v : Fin n} (hadj : G.Adj u v) : Ctx (graphScenario G hconn hn O) :=
  ⟨({u, v} : Finset (Fin n)), by
    change ({u, v} : Finset (Fin n)) ∈
      Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v})
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, u, v, hadj, rfl⟩⟩

private lemma mem_graphScenario_M_iff {e : Finset (Fin n)} :
    e ∈ (graphScenario G hconn hn O).M ↔ ∃ u v : Fin n, G.Adj u v ∧ e = ({u, v} : Finset (Fin n)) := by
  change e ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_pair_iff {α : Type*} [DecidableEq α] {x a b : α} :
    x ∈ ({a, b} : Finset α) ↔ x = a ∨ x = b := by
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma pair_inter_ne_unique {sc : MeasScenario} {u v : sc.X}
    (he : ({u, v} : Finset sc.X) ∈ sc.M)
    {C' : Finset sc.X} (hC'M : C' ∈ sc.M) (hC'ne : C' ≠ ({u, v} : Finset sc.X))
    {a b : sc.X} (ha : a ∈ ({u, v} : Finset sc.X)) (hb : b ∈ ({u, v} : Finset sc.X))
    (haC' : a ∈ C') (hbC' : b ∈ C') : a = b := by
  by_contra hne
  have hsub : ({u, v} : Finset sc.X) ⊆ C' := by
    intro z hz
    rcases mem_pair_iff.mp ha with rfl | rfl <;>
    rcases mem_pair_iff.mp hb with rfl | rfl <;>
    rcases mem_pair_iff.mp hz with rfl | rfl
    all_goals first | exact absurd rfl hne | assumption
  exact hC'ne (sc.antichain ({u, v} : Finset sc.X) he C' hC'M hsub).symm

end GraphHelpers

/-! ### Universal equality/inequality empirical model and 0-cocycle on any graph -/

section EqIneqModel

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (hconn : G.Connected) (hn : 2 ≤ n)
  (uStar vStar : Fin n) (hadjStar : G.Adj uStar vStar)

private abbrev scFin3 := graphScenario G hconn hn (fun _ => Fin 3)

private noncomputable def eStarCtx : Ctx (scFin3 G hconn hn) :=
  mkEdgeCtx hconn hn (fun _ => Fin 3) hadjStar

private def graphValid (U : Finset (Fin n))
    (s : Section (scFin3 G hconn hn) U) : Prop :=
  (∀ (hu : uStar ∈ U) (hv : vStar ∈ U), s ⟨uStar, hu⟩ ≠ s ⟨vStar, hv⟩) ∧
  (∀ C ∈ (scFin3 G hconn hn).M, C ≠ ({uStar, vStar} : Finset (Fin n)) →
    ∀ x y : {x : Fin n // x ∈ U}, x.1 ∈ C → y.1 ∈ C → s x = s y)

private noncomputable def graphEqIneqS (U : Finset (Fin n)) :
    Finset (Section (scFin3 G hconn hn) U) :=
  @Finset.filter ((x : {x : Fin n // x ∈ U}) → Fin 3)
    (graphValid G hconn hn uStar vStar U) (Classical.decPred _)
    (@Finset.univ ((x : {x : Fin n // x ∈ U}) → Fin 3) _)

private lemma mem_graphEqIneqS_iff {U : Finset (Fin n)}
    {s : Section (scFin3 G hconn hn) U} :
    s ∈ graphEqIneqS G hconn hn uStar vStar U ↔ graphValid G hconn hn uStar vStar U s := by
  let s' : (x : {x : Fin n // x ∈ U}) → Fin 3 := s
  exact (@Finset.mem_filter ((x : {x : Fin n // x ∈ U}) → Fin 3)
    (graphValid G hconn hn uStar vStar U) (Classical.decPred _) Finset.univ s').trans
    ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Universal equality/inequality model on `graphScenario G _ _ (fun _ => Fin 3)`:
every edge `C ≠ {u*, v*}` enforces equality, while `e* = {u*, v*}` enforces inequality. -/
private noncomputable def graphEqIneqModel : EmpiricalModel (scFin3 G hconn hn) where
  S := graphEqIneqS G hconn hn uStar vStar
  presheaf := by
    intro U V hUV s hs
    obtain ⟨hneq, hconst⟩ := (mem_graphEqIneqS_iff G hconn hn uStar vStar).mp hs
    refine (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩
    · intro hu hv; exact hneq (hUV hu) (hUV hv)
    · intro C hCM hCne x y hxC hyC
      exact hconst C hCM hCne ⟨x.1, hUV x.2⟩ ⟨y.1, hUV y.2⟩ hxC hyC
  nonempty_ctx := by
    intro C hCM
    have heStar : ({uStar, vStar} : Finset (Fin n)) ∈ (scFin3 G hconn hn).M :=
      (eStarCtx G hconn hn uStar vStar hadjStar).2
    by_cases hC : C = ({uStar, vStar} : Finset (Fin n))
    · subst hC
      refine ⟨fun x => let vx : Fin n := x.1; if vx = uStar then (0 : Fin 3) else (1 : Fin 3),
        (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩⟩
      · intro _ _
        simp only [↓reduceIte, hadjStar.ne.symm]
        exact (by decide : (0 : Fin 3) ≠ 1)
      · intro C' hC'M hC'ne x y hxC' hyC'
        have hxy : x = y := Subtype.ext
          (pair_inter_ne_unique heStar hC'M hC'ne x.2 y.2 hxC' hyC')
        subst hxy; rfl
    · refine ⟨fun _ => (0 : Fin 3),
        (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩⟩
      · intro hu hv
        have hsub : ({uStar, vStar} : Finset (Fin n)) ⊆ C := by
          intro z hz; rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption
        exact False.elim (hC ((scFin3 G hconn hn).antichain _ heStar C hCM hsub).symm)
      · intro _ _ _ _ _ _ _; rfl
  flasque := by
    intro C hCM U V hUV hVC s hs
    have heStar : ({uStar, vStar} : Finset (Fin n)) ∈ (scFin3 G hconn hn).M :=
      (eStarCtx G hconn hn uStar vStar hadjStar).2
    obtain ⟨hneq, hconst⟩ := (mem_graphEqIneqS_iff G hconn hn uStar vStar).mp hs
    by_cases hC : C = ({uStar, vStar} : Finset (Fin n))
    · subst hC
      by_cases huU : uStar ∈ U
      · by_cases hvU : vStar ∈ U
        · have hUVeq : U = V := by
            apply Finset.Subset.antisymm hUV
            intro z hz
            rcases mem_pair_iff.mp (hVC hz) with rfl | rfl <;> assumption
          subst hUVeq; exact ⟨s, hs, rfl⟩
        · let c : Fin 3 := s ⟨uStar, huU⟩
          let t : Section (scFin3 G hconn hn) V :=
            fun x => let vx : Fin n := x.1; if vx = uStar then c else c + 1
          refine ⟨t, (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩, ?_⟩
          · intro _ _
            dsimp only [t]; simp only [↓reduceIte, hadjStar.ne.symm]
            exact (by decide : ∀ x : Fin 3, x ≠ x + 1) c
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y := Subtype.ext
              (pair_inter_ne_unique heStar hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            have hxu : x.1 = uStar := by
              rcases mem_pair_iff.mp (hVC (hUV x.2)) with h | h
              · exact h
              · exact False.elim (hvU (h ▸ x.2))
            have hxeq : x = ⟨uStar, huU⟩ := Subtype.ext hxu
            subst hxeq; dsimp only [restrictSec, t, c]; simp only [↓reduceIte]
      · by_cases hvU : vStar ∈ U
        · let c : Fin 3 := s ⟨vStar, hvU⟩
          let t : Section (scFin3 G hconn hn) V :=
            fun x => let vx : Fin n := x.1; if vx = vStar then c else c + 1
          refine ⟨t, (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩, ?_⟩
          · intro _ _
            dsimp only [t]; simp only [↓reduceIte, hadjStar.ne]
            exact ((by decide : ∀ x : Fin 3, x ≠ x + 1) c).symm
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y := Subtype.ext
              (pair_inter_ne_unique heStar hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            have hxv : x.1 = vStar := by
              rcases mem_pair_iff.mp (hVC (hUV x.2)) with h | h
              · exact False.elim (huU (h ▸ x.2))
              · exact h
            have hxeq : x = ⟨vStar, hvU⟩ := Subtype.ext hxv
            subst hxeq; dsimp only [restrictSec, t, c]; simp only [↓reduceIte]
        · let t : Section (scFin3 G hconn hn) V :=
            fun x => let vx : Fin n := x.1; if vx = uStar then (0 : Fin 3) else (1 : Fin 3)
          refine ⟨t, (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩, ?_⟩
          · intro _ _
            dsimp only [t]; simp only [↓reduceIte, hadjStar.ne.symm]
            exact (by decide : (0 : Fin 3) ≠ 1)
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y := Subtype.ext
              (pair_inter_ne_unique heStar hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            rcases mem_pair_iff.mp (hVC (hUV x.2)) with h | h
            · exact False.elim (huU (h ▸ x.2))
            · exact False.elim (hvU (h ▸ x.2))
    · have hnot : ¬ (uStar ∈ V ∧ vStar ∈ V) := by
        rintro ⟨huV, hvV⟩
        have hsub : ({uStar, vStar} : Finset (Fin n)) ⊆ C := by
          intro z hz
          rcases mem_pair_iff.mp hz with rfl | rfl
          · exact hVC huV
          · exact hVC hvV
        exact hC ((scFin3 G hconn hn).antichain _ heStar C hCM hsub).symm
      by_cases hU : U.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hU
        refine ⟨fun _ => s ⟨u₀, hu₀⟩,
          (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩, ?_⟩
        · intro huV hvV; exact False.elim (hnot ⟨huV, hvV⟩)
        · intro _ _ _ _ _ _ _; rfl
        · funext x
          exact hconst C hCM hC ⟨u₀, hu₀⟩ x (hVC (hUV hu₀)) (hVC (hUV x.2))
      · refine ⟨fun _ => (0 : Fin 3),
          (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩, ?_⟩
        · intro huV hvV; exact False.elim (hnot ⟨huV, hvV⟩)
        · intro _ _ _ _ _ _ _; rfl
        · funext x; exact False.elim (hU ⟨x.1, x.2⟩)
  sheaf_global := by
    intro g hg
    refine (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩
    · intro _ _
      have he := ((mem_graphEqIneqS_iff G hconn hn uStar vStar).mp
        (hg _ (eStarCtx G hconn hn uStar vStar hadjStar).2)).1
      exact he (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro C hCM hCne x y hxC hyC
      exact ((mem_graphEqIneqS_iff G hconn hn uStar vStar).mp (hg C hCM)).2
        C hCM hCne ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ hxC hyC

private lemma const_mem_graphEqIneqS {U : Finset (Fin n)} (hnot : ¬ (uStar ∈ U ∧ vStar ∈ U))
    (c : Fin 3) :
    (fun _ : {x : Fin n // x ∈ U} => c) ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U := by
  refine (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩
  · intro hu hv; exact False.elim (hnot ⟨hu, hv⟩)
  · intro _ _ _ _ _ _ _; rfl

private lemma const_mem_of_ne_eStar (C : Ctx (scFin3 G hconn hn))
    (hC : C ≠ eStarCtx G hconn hn uStar vStar hadjStar) (c : Fin 3) :
    (fun _ : {x : Fin n // x ∈ C.1} => c) ∈
      (graphEqIneqModel G hconn hn uStar vStar hadjStar).S C.1 := by
  apply const_mem_graphEqIneqS
  rintro ⟨hu, hv⟩
  have hsub : ({uStar, vStar} : Finset (Fin n)) ⊆ C.1 := by
    intro z hz; rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption
  exact hC (Subtype.ext ((scFin3 G hconn hn).antichain _
    (eStarCtx G hconn hn uStar vStar hadjStar).2 C.1 C.2 hsub).symm)

private def pairSec (a b : Fin 3) :
    Section (scFin3 G hconn hn) (eStarCtx G hconn hn uStar vStar hadjStar).1 :=
  fun x => let vx : Fin n := x.1; if vx = uStar then a else b

private lemma pairSec_mem {a b : Fin 3} (hab : a ≠ b) :
    pairSec G hconn hn uStar vStar hadjStar a b ∈
      (graphEqIneqModel G hconn hn uStar vStar hadjStar).S
        (eStarCtx G hconn hn uStar vStar hadjStar).1 := by
  refine (mem_graphEqIneqS_iff G hconn hn uStar vStar).mpr ⟨?_, ?_⟩
  · intro _ _
    dsimp only [pairSec]
    simp only [↓reduceIte, hadjStar.ne.symm]
    exact hab
  · intro C' hC'M hC'ne x y hxC' hyC'
    have hxy : x = y := Subtype.ext
      (pair_inter_ne_unique (eStarCtx G hconn hn uStar vStar hadjStar).2 hC'M hC'ne x.2 y.2 hxC' hyC')
    subst hxy; rfl

/-- Universal ring-independent 0-cocycle on `graphEqIneqModel`:
pure basis `[(0, 0)]` on every `C ≠ e*`, and `[(0, 1)] + [(2, 0)] - [(2, 1)]` on `e*`. -/
private noncomputable def graphEqIneqCocycle (R : Type) [CommRing R] :
    CechC0 R (scFin3 G hconn hn) (graphEqIneqModel G hconn hn uStar vStar hadjStar) :=
  fun C =>
    if h : C = eStarCtx G hconn hn uStar vStar hadjStar then
      h.symm ▸
        (basis R ⟨pairSec G hconn hn uStar vStar hadjStar 0 1,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩ +
         basis R ⟨pairSec G hconn hn uStar vStar hadjStar 2 0,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩ -
         basis R ⟨pairSec G hconn hn uStar vStar hadjStar 2 1,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩)
    else
      basis R ⟨fun _ => (0 : Fin 3),
        const_mem_of_ne_eStar G hconn hn uStar vStar hadjStar C h 0⟩

private lemma graphEqIneqCocycle_of_ne (R : Type) [CommRing R]
    (C : Ctx (scFin3 G hconn hn)) (hC : C ≠ eStarCtx G hconn hn uStar vStar hadjStar) :
    graphEqIneqCocycle G hconn hn uStar vStar hadjStar R C =
      basis R ⟨fun _ => (0 : Fin 3),
        const_mem_of_ne_eStar G hconn hn uStar vStar hadjStar C hC 0⟩ := by
  dsimp only [graphEqIneqCocycle]
  simp only [hC, ↓reduceDIte]

private lemma graphEqIneqCocycle_res_eq_zero_const (R : Type) [CommRing R]
    (C : Ctx (scFin3 G hconn hn)) {U : Finset (scFin3 G hconn hn).X} (hUC : U ⊆ C.1)
    (hnot : ¬ ((uStar : (scFin3 G hconn hn).X) ∈ U ∧ (vStar : (scFin3 G hconn hn).X) ∈ U)) :
    resMap R (scFin3 G hconn hn) (graphEqIneqModel G hconn hn uStar vStar hadjStar) hUC
      (graphEqIneqCocycle G hconn hn uStar vStar hadjStar R C) =
    basis R ⟨fun _ => (0 : Fin 3),
      const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 0⟩ := by
  by_cases hC : C = eStarCtx G hconn hn uStar vStar hadjStar
  · subst hC
    have hFe : graphEqIneqCocycle G hconn hn uStar vStar hadjStar R
        (eStarCtx G hconn hn uStar vStar hadjStar) =
        basis R ⟨pairSec G hconn hn uStar vStar hadjStar 0 1,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩ +
         basis R ⟨pairSec G hconn hn uStar vStar hadjStar 2 0,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩ -
         basis R ⟨pairSec G hconn hn uStar vStar hadjStar 2 1,
            pairSec_mem G hconn hn uStar vStar hadjStar (by decide)⟩ := by
      dsimp only [graphEqIneqCocycle]; simp only [↓reduceDIte]
    rw [hFe, map_sub, map_add, resMap_basis, resMap_basis, resMap_basis]
    by_cases hvU : (vStar : (scFin3 G hconn hn).X) ∈ U
    · have huU : (uStar : (scFin3 G hconn hn).X) ∉ U := fun hu => hnot ⟨hu, hvU⟩
      have h1 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 0 1) =
          (fun _ => (1 : Fin 3)) := by
        funext x; let vx : Fin n := x.1
        have hne : vx ≠ uStar := fun h => huU (h ▸ x.2)
        change (if vx = uStar then (0 : Fin 3) else (1 : Fin 3)) = (1 : Fin 3)
        simp only [hne, ↓reduceIte]
      have h2 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 0) =
          (fun _ => (0 : Fin 3)) := by
        funext x; let vx : Fin n := x.1
        have hne : vx ≠ uStar := fun h => huU (h ▸ x.2)
        change (if vx = uStar then (2 : Fin 3) else (0 : Fin 3)) = (0 : Fin 3)
        simp only [hne, ↓reduceIte]
      have h3 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 1) =
          (fun _ => (1 : Fin 3)) := by
        funext x; let vx : Fin n := x.1
        have hne : vx ≠ uStar := fun h => huU (h ▸ x.2)
        change (if vx = uStar then (2 : Fin 3) else (1 : Fin 3)) = (1 : Fin 3)
        simp only [hne, ↓reduceIte]
      have hb1 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 0 1),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (1 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 1⟩ :=
        Subtype.ext h1
      have hb2 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 0),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (0 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 0⟩ :=
        Subtype.ext h2
      have hb3 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 1),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (1 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 1⟩ :=
        Subtype.ext h3
      rw [hb1, hb2, hb3, add_sub_cancel_left]
    · have h1 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 0 1) =
          (fun _ => (0 : Fin 3)) := by
        funext x; dsimp only [restrictSec, pairSec]
        have heq : (x.1 : Fin n) = uStar := by
          rcases mem_pair_iff.mp (hUC x.2) with h | h
          · exact h
          · exact False.elim (hvU (h ▸ x.2))
        simp only [heq, ↓reduceIte]; rfl
      have h2 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 0) =
          (fun _ => (2 : Fin 3)) := by
        funext x; dsimp only [restrictSec, pairSec]
        have heq : (x.1 : Fin n) = uStar := by
          rcases mem_pair_iff.mp (hUC x.2) with h | h
          · exact h
          · exact False.elim (hvU (h ▸ x.2))
        simp only [heq, ↓reduceIte]; rfl
      have h3 : restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 1) =
          (fun _ => (2 : Fin 3)) := by
        funext x; dsimp only [restrictSec, pairSec]
        have heq : (x.1 : Fin n) = uStar := by
          rcases mem_pair_iff.mp (hUC x.2) with h | h
          · exact h
          · exact False.elim (hvU (h ▸ x.2))
        simp only [heq, ↓reduceIte]; rfl
      have hb1 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 0 1),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (0 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 0⟩ :=
        Subtype.ext h1
      have hb2 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 0),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (2 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 2⟩ :=
        Subtype.ext h2
      have hb3 : (⟨restrictSec hUC (pairSec G hconn hn uStar vStar hadjStar 2 1),
          (graphEqIneqModel G hconn hn uStar vStar hadjStar).presheaf hUC _
            (pairSec_mem G hconn hn uStar vStar hadjStar (by decide))⟩ :
          {s // s ∈ (graphEqIneqModel G hconn hn uStar vStar hadjStar).S U}) =
          ⟨fun _ => (2 : Fin 3), const_mem_graphEqIneqS G hconn hn uStar vStar hadjStar hnot 2⟩ :=
        Subtype.ext h3
      rw [hb1, hb2, hb3, add_sub_cancel_right]
  · rw [graphEqIneqCocycle_of_ne G hconn hn uStar vStar hadjStar R C hC, resMap_basis]
    rfl

private lemma graphEqIneqCocycle_mem_ker (R : Type) [CommRing R] :
    graphEqIneqCocycle G hconn hn uStar vStar hadjStar R ∈
      LinearMap.ker (delta0 R (scFin3 G hconn hn)
        (graphEqIneqModel G hconn hn uStar vStar hadjStar)) := by
  rw [LinearMap.mem_ker]
  funext e
  rcases e with ⟨⟨A, B⟩, hAB⟩
  dsimp only [delta0, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hEq : A = B
  · subst hEq
    rw [sub_self]; rfl
  · have hnot : ¬ ((uStar : (scFin3 G hconn hn).X) ∈ A.1 ∩ B.1 ∧
        (vStar : (scFin3 G hconn hn).X) ∈ A.1 ∩ B.1) := by
      rintro ⟨hu, hv⟩
      have hAsub : ({uStar, vStar} : Finset (Fin n)) ⊆ A.1 := by
        intro z hz; rcases mem_pair_iff.mp hz with rfl | rfl
        · exact (Finset.mem_inter.mp hu).1
        · exact (Finset.mem_inter.mp hv).1
      have hBsub : ({uStar, vStar} : Finset (Fin n)) ⊆ B.1 := by
        intro z hz; rcases mem_pair_iff.mp hz with rfl | rfl
        · exact (Finset.mem_inter.mp hu).2
        · exact (Finset.mem_inter.mp hv).2
      have hAe := (scFin3 G hconn hn).antichain _
        (eStarCtx G hconn hn uStar vStar hadjStar).2 A.1 A.2 hAsub
      have hBe := (scFin3 G hconn hn).antichain _
        (eStarCtx G hconn hn uStar vStar hadjStar).2 B.1 B.2 hBsub
      exact hEq (Subtype.ext (hAe.symm.trans hBe))
    rw [graphEqIneqCocycle_res_eq_zero_const G hconn hn uStar vStar hadjStar R B
          Finset.inter_subset_right hnot,
        graphEqIneqCocycle_res_eq_zero_const G hconn hn uStar vStar hadjStar R A
          Finset.inter_subset_left hnot,
        sub_self]; rfl

/-- Any walk from `u*` to `v*` avoiding edge `s(u*, v*)` forces `graphEqIneqModel` to be strongly
contextual (`IsSC`). -/
private lemma graphEqIneqModel_isSC_of_altWalk
    (q : G.Walk uStar vStar) (hq : s(uStar, vStar) ∉ q.edges) :
    IsSC (scFin3 G hconn hn) (graphEqIneqModel G hconn hn uStar vStar hadjStar) := by
  intro C₀ s₀ _ ⟨f, ⟨hf_mem, hf_compat⟩, _⟩
  have hwalk_eq : ∀ {a b : Fin n} (w : G.Walk a b),
      s(uStar, vStar) ∉ w.edges →
      ∀ (Ca Cb : Ctx (scFin3 G hconn hn)) (ha : a ∈ Ca.1) (hb : b ∈ Cb.1),
        f Ca ⟨a, ha⟩ = f Cb ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil =>
      intro _ Ca Cb ha hb
      exact congrFun (hf_compat Ca Cb) ⟨_, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
    | @cons x y z hxy w' ih =>
      intro hnot Ca Cz hx hz
      have hnot_head : s(x, y) ≠ s(uStar, vStar) := fun h =>
        hnot (h ▸ List.mem_cons_self)
      have hnot_tail : s(uStar, vStar) ∉ w'.edges := fun h =>
        hnot (List.mem_cons_of_mem _ h)
      let Cxy : Ctx (scFin3 G hconn hn) := mkEdgeCtx hconn hn (fun _ => Fin 3) hxy
      have hxy_ne : Cxy.1 ≠ ({uStar, vStar} : Finset (Fin n)) := by
        intro hEq
        apply hnot_head
        have hx' : x ∈ ({uStar, vStar} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self x {y}
        have hy' : y ∈ ({uStar, vStar} : Finset (Fin n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        rcases mem_pair_iff.mp hx' with rfl | rfl <;>
        rcases mem_pair_iff.mp hy' with rfl | rfl
        · exact absurd rfl hxy.ne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy.ne
      have hxCxy : x ∈ Cxy.1 := Finset.mem_insert_self x {y}
      have hyCxy : y ∈ Cxy.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have h1 : f Ca ⟨x, hx⟩ = f Cxy ⟨x, hxCxy⟩ :=
        congrFun (hf_compat Ca Cxy) ⟨x, Finset.mem_inter.mpr ⟨hx, hxCxy⟩⟩
      have h2 : f Cxy ⟨x, hxCxy⟩ = f Cxy ⟨y, hyCxy⟩ :=
        ((mem_graphEqIneqS_iff G hconn hn uStar vStar).mp (hf_mem Cxy)).2
          Cxy.1 Cxy.2 hxy_ne ⟨x, hxCxy⟩ ⟨y, hyCxy⟩ hxCxy hyCxy
      have h3 : f Cxy ⟨y, hyCxy⟩ = f Cz ⟨z, hz⟩ := ih hnot_tail Cxy Cz hyCxy hz
      exact h1.trans (h2.trans h3)
  let eS := eStarCtx G hconn hn uStar vStar hadjStar
  have huS : uStar ∈ eS.1 := Finset.mem_insert_self _ _
  have hvS : vStar ∈ eS.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hneq := ((mem_graphEqIneqS_iff G hconn hn uStar vStar).mp (hf_mem eS)).1 huS hvS
  exact hneq (hwalk_eq q hq eS eS huS hvS)

end EqIneqModel

/-! ### Part 3: Simultaneous Refutation of Carù Prop. 8.1, Thm. 8.3 (CCP), and Conj. 9.1 on `K₄ - e` -/

private lemma diamond_adj_01 : diamondGraph.Adj 0 1 := by decide
private lemma diamond_adj_02 : diamondGraph.Adj 0 2 := by decide
private lemma diamond_adj_03 : diamondGraph.Adj 0 3 := by decide
private lemma diamond_adj_12 : diamondGraph.Adj 1 2 := by decide
private lemma diamond_adj_13 : diamondGraph.Adj 1 3 := by decide

private lemma diamond_ctx_cases (C : Ctx diamondScenario) :
    C.1 = ({(0 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)) ∨
    C.1 = ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∨
    C.1 = ({(0 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) ∨
    C.1 = ({(1 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)) ∨
    C.1 = ({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)) := by
  obtain ⟨u, v, huv, hEq⟩ := mem_graphScenario_M_iff.mp C.2
  rw [hEq]
  have hcheck : ∀ a b : Fin 4, diamondGraph.Adj a b →
      ({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {0, 2} ∨
      ({a, b} : Finset (Fin 4)) = {0, 3} ∨ ({a, b} : Finset (Fin 4)) = {1, 2} ∨
      ({a, b} : Finset (Fin 4)) = {1, 3} := by decide
  exact hcheck u v huv

/-- **Part 3 — Simultaneous Refutation on the Diamond Graph `K₄ - e`.** -/
theorem part3_diamond_refutation :
    ∃ (em : EmpiricalModel diamondScenario),
      IsSC diamondScenario em ∧
      HasCCP diamondScenario em ∧
      ∃ (C₀ : Ctx diamondScenario) (s₀ : Section diamondScenario C₀.1),
        s₀ ∈ em.S C₀.1 ∧
        IsLC diamondScenario em C₀ s₀ ∧
        ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ),
          ¬ IsCSC R (iterJoint k ⟨diamondScenario, em⟩).1
                    (iterJoint k ⟨diamondScenario, em⟩).2 ∧
          ¬ IsCLCk R k diamondScenario em C₀ s₀ := by
  let em := graphEqIneqModel diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12
  have hSC : IsSC diamondScenario em := by
    let q : diamondGraph.Walk 1 2 :=
      SimpleGraph.Walk.cons diamond_adj_01.symm (SimpleGraph.Walk.cons diamond_adj_02 .nil)
    exact graphEqIneqModel_isSC_of_altWalk diamondGraph diamondGraph_connected (by decide)
      1 2 diamond_adj_12 q (by decide)
  let c01 : Ctx diamondScenario := mkEdgeCtx diamondGraph_connected (by decide) (fun _ => Fin 3) diamond_adj_01
  let c02 : Ctx diamondScenario := mkEdgeCtx diamondGraph_connected (by decide) (fun _ => Fin 3) diamond_adj_02
  let c03 : Ctx diamondScenario := mkEdgeCtx diamondGraph_connected (by decide) (fun _ => Fin 3) diamond_adj_03
  let c12 : Ctx diamondScenario := mkEdgeCtx diamondGraph_connected (by decide) (fun _ => Fin 3) diamond_adj_12
  let c13 : Ctx diamondScenario := mkEdgeCtx diamondGraph_connected (by decide) (fun _ => Fin 3) diamond_adj_13
  -- Prove HasCCP: every context lies in either the 3-cycle {01, 02, 12} or the 4-cycle {03, 13, 12, 02}.
  have hCCP : HasCCP diamondScenario em := by
    intro C₀ s₀ _ _
    let D3 : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), {0, 2}, {1, 2}}
    let D4 : Finset (Finset (Fin 4)) := {({0, 3} : Finset (Fin 4)), {1, 3}, {1, 2}, {0, 2}}
    have hD3_cyc : IsCyclicSubcover diamondScenario D3 := by
      refine ⟨?_, 3, le_rfl, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | h1
        · exact c01.2
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact c02.2
          · rw [Finset.mem_singleton.mp h2]; exact c12.2
      · let f3 : Fin 3 → {C : Finset (Fin 4) // C ∈ D3} := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨({(0 : Fin 4), 1} : Finset (Fin 4)), Finset.mem_insert_self _ _⟩
          | ⟨1, _⟩ => ⟨({(1 : Fin 4), 2} : Finset (Fin 4)),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
          | ⟨2, _⟩ => ⟨({(0 : Fin 4), 2} : Finset (Fin 4)),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        have hbij3 : Function.Bijective f3 := by
          constructor
          · intro a b hab
            fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd (congrArg Subtype.val hab) (by decide)
          · rintro ⟨C, hC⟩
            rcases Finset.mem_insert.mp hC with h0 | h1
            · exact ⟨0, Subtype.ext h0.symm⟩
            · rcases Finset.mem_insert.mp h1 with h2 | h3
              · exact ⟨2, Subtype.ext h2.symm⟩
              · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp h3).symm⟩
        refine ⟨Equiv.ofBijective f3 hbij3, ?_⟩
        intro i j hij
        change ((f3 i).1 ∩ (f3 j).1).Nonempty ↔ (j.1 = (i.1 + 1) % 3 ∨ i.1 = (j.1 + 1) % 3)
        have hcheck : ∀ a b : Fin 3, a ≠ b →
            (((f3 a).1 ∩ (f3 b).1).Nonempty ↔ (b.1 = (a.1 + 1) % 3 ∨ a.1 = (b.1 + 1) % 3)) := by
          decide
        exact hcheck i j hij
    have hD4_cyc : IsCyclicSubcover diamondScenario D4 := by
      refine ⟨?_, 4, by omega, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | h1
        · exact c03.2
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact c13.2
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact c12.2
            · rw [Finset.mem_singleton.mp h3]; exact c02.2
      · let f4 : Fin 4 → {C : Finset (Fin 4) // C ∈ D4} := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨({(0 : Fin 4), 3} : Finset (Fin 4)), Finset.mem_insert_self _ _⟩
          | ⟨1, _⟩ => ⟨({(1 : Fin 4), 3} : Finset (Fin 4)),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          | ⟨2, _⟩ => ⟨({(1 : Fin 4), 2} : Finset (Fin 4)),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
          | ⟨3, _⟩ => ⟨({(0 : Fin 4), 2} : Finset (Fin 4)),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
        have hbij4 : Function.Bijective f4 := by
          constructor
          · intro a b hab
            fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd (congrArg Subtype.val hab) (by decide)
          · rintro ⟨C, hC⟩
            rcases Finset.mem_insert.mp hC with h0 | h1
            · exact ⟨0, Subtype.ext h0.symm⟩
            · rcases Finset.mem_insert.mp h1 with h2 | h3
              · exact ⟨1, Subtype.ext h2.symm⟩
              · rcases Finset.mem_insert.mp h3 with h4 | h5
                · exact ⟨2, Subtype.ext h4.symm⟩
                · exact ⟨3, Subtype.ext (Finset.mem_singleton.mp h5).symm⟩
        refine ⟨Equiv.ofBijective f4 hbij4, ?_⟩
        intro i j hij
        change ((f4 i).1 ∩ (f4 j).1).Nonempty ↔ (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4)
        have hcheck : ∀ a b : Fin 4, a ≠ b →
            (((f4 a).1 ∩ (f4 b).1).Nonempty ↔ (b.1 = (a.1 + 1) % 4 ∨ a.1 = (b.1 + 1) % 4)) := by
          decide
        exact hcheck i j hij
    have h0_01 : (0 : Fin 4) ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)) := by decide
    have h1_01 : (1 : Fin 4) ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)) := by decide
    have h0_02 : (0 : Fin 4) ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)) := by decide
    have h2_02 : (2 : Fin 4) ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)) := by decide
    have h0_03 : (0 : Fin 4) ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)) := by decide
    have h3_03 : (3 : Fin 4) ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)) := by decide
    have h1_12 : (1 : Fin 4) ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)) := by decide
    have h2_12 : (2 : Fin 4) ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)) := by decide
    have h1_13 : (1 : Fin 4) ∈ ({(1 : Fin 4), 3} : Finset (Fin 4)) := by decide
    have h3_13 : (3 : Fin 4) ∈ ({(1 : Fin 4), 3} : Finset (Fin 4)) := by decide
    have hD3_LC : ∀ (hC : C₀.1 ∈ D3), IsLCOnSubcover diamondScenario em D3 ⟨C₀.1, hC⟩ s₀ := by
      intro hC ⟨f, hf_mem, hf_compat, _⟩
      let d01 : {C : Finset (Fin 4) // C ∈ D3} := ⟨({(0 : Fin 4), 1} : Finset (Fin 4)), by decide⟩
      let d02 : {C : Finset (Fin 4) // C ∈ D3} := ⟨({(0 : Fin 4), 2} : Finset (Fin 4)), by decide⟩
      let d12 : {C : Finset (Fin 4) // C ∈ D3} := ⟨({(1 : Fin 4), 2} : Finset (Fin 4)), by decide⟩
      have h01 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d01)).2 c01.1 c01.2 (by decide : ({(0 : Fin 4), 1} : Finset (Fin 4)) ≠ {1, 2})
      have h02 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d02)).2 c02.1 c02.2 (by decide : ({(0 : Fin 4), 2} : Finset (Fin 4)) ≠ {1, 2})
      have h12 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d12)).1 h1_12 h2_12
      have e1 : f d12 ⟨(1 : Fin 4), h1_12⟩ = f d01 ⟨(1 : Fin 4), h1_01⟩ :=
        congrFun (hf_compat d12 d01) ⟨(1 : Fin 4), Finset.mem_inter.mpr ⟨h1_12, h1_01⟩⟩
      have e2 : f d01 ⟨(1 : Fin 4), h1_01⟩ = f d01 ⟨(0 : Fin 4), h0_01⟩ :=
        h01 ⟨(1 : Fin 4), h1_01⟩ ⟨(0 : Fin 4), h0_01⟩ h1_01 h0_01
      have e3 : f d01 ⟨(0 : Fin 4), h0_01⟩ = f d02 ⟨(0 : Fin 4), h0_02⟩ :=
        congrFun (hf_compat d01 d02) ⟨(0 : Fin 4), Finset.mem_inter.mpr ⟨h0_01, h0_02⟩⟩
      have e4 : f d02 ⟨(0 : Fin 4), h0_02⟩ = f d02 ⟨(2 : Fin 4), h2_02⟩ :=
        h02 ⟨(0 : Fin 4), h0_02⟩ ⟨(2 : Fin 4), h2_02⟩ h0_02 h2_02
      have e5 : f d02 ⟨(2 : Fin 4), h2_02⟩ = f d12 ⟨(2 : Fin 4), h2_12⟩ :=
        congrFun (hf_compat d02 d12) ⟨(2 : Fin 4), Finset.mem_inter.mpr ⟨h2_02, h2_12⟩⟩
      exact h12 (e1.trans (e2.trans (e3.trans (e4.trans e5))))
    have hD4_LC : ∀ (hC : C₀.1 ∈ D4), IsLCOnSubcover diamondScenario em D4 ⟨C₀.1, hC⟩ s₀ := by
      intro hC ⟨f, hf_mem, hf_compat, _⟩
      let d03 : {C : Finset (Fin 4) // C ∈ D4} := ⟨({(0 : Fin 4), 3} : Finset (Fin 4)), by decide⟩
      let d13 : {C : Finset (Fin 4) // C ∈ D4} := ⟨({(1 : Fin 4), 3} : Finset (Fin 4)), by decide⟩
      let d12 : {C : Finset (Fin 4) // C ∈ D4} := ⟨({(1 : Fin 4), 2} : Finset (Fin 4)), by decide⟩
      let d02 : {C : Finset (Fin 4) // C ∈ D4} := ⟨({(0 : Fin 4), 2} : Finset (Fin 4)), by decide⟩
      have h03 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d03)).2 c03.1 c03.2 (by decide : ({(0 : Fin 4), 3} : Finset (Fin 4)) ≠ {1, 2})
      have h13 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d13)).2 c13.1 c13.2 (by decide : ({(1 : Fin 4), 3} : Finset (Fin 4)) ≠ {1, 2})
      have h02 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d02)).2 c02.1 c02.2 (by decide : ({(0 : Fin 4), 2} : Finset (Fin 4)) ≠ {1, 2})
      have h12 := ((mem_graphEqIneqS_iff diamondGraph diamondGraph_connected (by decide) 1 2).mp
        (hf_mem d12)).1 h1_12 h2_12
      have e1 : f d12 ⟨(1 : Fin 4), h1_12⟩ = f d13 ⟨(1 : Fin 4), h1_13⟩ :=
        congrFun (hf_compat d12 d13) ⟨(1 : Fin 4), Finset.mem_inter.mpr ⟨h1_12, h1_13⟩⟩
      have e2 : f d13 ⟨(1 : Fin 4), h1_13⟩ = f d13 ⟨(3 : Fin 4), h3_13⟩ :=
        h13 ⟨(1 : Fin 4), h1_13⟩ ⟨(3 : Fin 4), h3_13⟩ h1_13 h3_13
      have e3 : f d13 ⟨(3 : Fin 4), h3_13⟩ = f d03 ⟨(3 : Fin 4), h3_03⟩ :=
        congrFun (hf_compat d13 d03) ⟨(3 : Fin 4), Finset.mem_inter.mpr ⟨h3_13, h3_03⟩⟩
      have e4 : f d03 ⟨(3 : Fin 4), h3_03⟩ = f d03 ⟨(0 : Fin 4), h0_03⟩ :=
        h03 ⟨(3 : Fin 4), h3_03⟩ ⟨(0 : Fin 4), h0_03⟩ h3_03 h0_03
      have e5 : f d03 ⟨(0 : Fin 4), h0_03⟩ = f d02 ⟨(0 : Fin 4), h0_02⟩ :=
        congrFun (hf_compat d03 d02) ⟨(0 : Fin 4), Finset.mem_inter.mpr ⟨h0_03, h0_02⟩⟩
      have e6 : f d02 ⟨(0 : Fin 4), h0_02⟩ = f d02 ⟨(2 : Fin 4), h2_02⟩ :=
        h02 ⟨(0 : Fin 4), h0_02⟩ ⟨(2 : Fin 4), h2_02⟩ h0_02 h2_02
      have e7 : f d02 ⟨(2 : Fin 4), h2_02⟩ = f d12 ⟨(2 : Fin 4), h2_12⟩ :=
        congrFun (hf_compat d02 d12) ⟨(2 : Fin 4), Finset.mem_inter.mpr ⟨h2_02, h2_12⟩⟩
      exact h12 (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))))
    rcases diamond_ctx_cases C₀ with h | h | h | h | h
    · have hmem : C₀.1 ∈ D3 := by rw [h]; decide
      exact ⟨D3, hmem, hD3_cyc, hD3_LC hmem⟩
    · have hmem : C₀.1 ∈ D3 := by rw [h]; decide
      exact ⟨D3, hmem, hD3_cyc, hD3_LC hmem⟩
    · have hmem : C₀.1 ∈ D4 := by rw [h]; decide
      exact ⟨D4, hmem, hD4_cyc, hD4_LC hmem⟩
    · have hmem : C₀.1 ∈ D3 := by rw [h]; decide
      exact ⟨D3, hmem, hD3_cyc, hD3_LC hmem⟩
    · have hmem : C₀.1 ∈ D4 := by rw [h]; decide
      exact ⟨D4, hmem, hD4_cyc, hD4_LC hmem⟩
  -- Fixed section (c01, fun _ => 0) survives at all depths k over every nontrivial ring R!
  have h01_ne : c01 ≠ eStarCtx diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 :=
    fun h => absurd (congrArg Subtype.val h) (by decide)
  have h02_ne : c02 ≠ eStarCtx diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 :=
    fun h => absurd (congrArg Subtype.val h) (by decide)
  have h03_ne : c03 ≠ eStarCtx diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 :=
    fun h => absurd (congrArg Subtype.val h) (by decide)
  let s01 : {s : Section diamondScenario c01.1 // s ∈ em.S c01.1} :=
    ⟨fun _ => (0 : Fin 3),
      const_mem_of_ne_eStar diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 c01 h01_ne 0⟩
  let s02 : {s : Section diamondScenario c02.1 // s ∈ em.S c02.1} :=
    ⟨fun _ => (0 : Fin 3),
      const_mem_of_ne_eStar diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 c02 h02_ne 0⟩
  let s03 : {s : Section diamondScenario c03.1 // s ∈ em.S c03.1} :=
    ⟨fun _ => (0 : Fin 3),
      const_mem_of_ne_eStar diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 c03 h03_ne 0⟩
  refine ⟨em, hSC, hCCP, c01, s01.1, s01.2, hSC c01 s01.1 s01.2, ?_⟩
  intro R _ _ k
  have h01_02 : (c01.1 ∩ c02.1).Nonempty := ⟨(0 : Fin 4), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  have h02_03 : (c02.1 ∩ c03.1).Nonempty := ⟨(0 : Fin 4), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  have h01_03 : (c01.1 ∩ c03.1).Nonempty := ⟨(0 : Fin 4), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  exact triangle_all_depth_survival R diamondScenario em c01 c02 c03
    (fun h => absurd (congrArg Subtype.val h) (by decide : ({(0 : Fin 4), 1} : Finset (Fin 4)) ≠ {0, 2}))
    (fun h => absurd (congrArg Subtype.val h) (by decide : ({(0 : Fin 4), 2} : Finset (Fin 4)) ≠ {0, 3}))
    (fun h => absurd (congrArg Subtype.val h) (by decide : ({(0 : Fin 4), 1} : Finset (Fin 4)) ≠ {0, 3}))
    h01_02 h02_03 h01_03
    s01.1 s01.2 s02.1 s02.2 s03.1 s03.2
    (graphEqIneqCocycle diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 R)
    (graphEqIneqCocycle_mem_ker diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 R)
    (graphEqIneqCocycle_of_ne diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 R c01 h01_ne)
    (graphEqIneqCocycle_of_ne diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 R c02 h02_ne)
    (graphEqIneqCocycle_of_ne diamondGraph diamondGraph_connected (by decide) 1 2 diamond_adj_12 R c03 h03_ne)
    k

/-! ### Part 4a: Trees are complete at `k = 0` (every local section extends globally) -/

section TreeCompleteness

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- If `T : Finset (Fin n)` is connected in `G` and `G` is acyclic, then any vertex `b ∉ T` has at
most one neighbor in `T`. -/
private lemma tree_unique_neighbor_in_connected_finset
    (hacyc : G.IsAcyclic) {T : Finset (Fin n)}
    (hTconn : ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ T)
    {b : Fin n} (hbT : b ∉ T) {a₁ a₂ : Fin n}
    (ha₁T : a₁ ∈ T) (ha₂T : a₂ ∈ T) (hba₁ : G.Adj b a₁) (hba₂ : G.Adj b a₂) :
    a₁ = a₂ := by
  by_contra hne
  obtain ⟨p, hpT⟩ := hTconn a₁ ha₁T a₂ ha₂T
  let q := p.toPath
  have hqT : ∀ z ∈ q.1.support, z ∈ T :=
    fun z hz => hpT z (SimpleGraph.Walk.support_toPath_subset_support p hz)
  have hb_not_q : b ∉ q.1.support := fun h => hbT (hqT b h)
  -- Closed walk `b — a₁ —(q)— a₂ — b` is a simple cycle!
  let cyc : G.Walk b b :=
    SimpleGraph.Walk.cons hba₁ (q.1.concat hba₂.symm)
  have hcyc : cyc.IsCycle := by
    have hq_edges_nodup : q.1.edges.Nodup := q.2.isTrail.edges_nodup
    have hmem_supp_of_edge : ∀ {u v : Fin n} (w : G.Walk u v) (e : Sym2 (Fin n)),
        e ∈ w.edges → ∀ x ∈ e, x ∈ w.support := by
      intro u v w
      induction w with
      | nil => intro e he; simp at he
      | @cons x y z hxy w' ih =>
        intro e he a ha
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · rcases Sym2.mem_iff.mp ha with rfl | rfl
          · exact SimpleGraph.Walk.start_mem_support _
          · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        · exact List.mem_cons_of_mem _ (ih e he' a ha)
    have hb_not_edges : ∀ e ∈ q.1.edges, b ∉ e := fun e he hbe =>
      hb_not_q (hmem_supp_of_edge q.1 e he b hbe)
    have hconcat_edges : (q.1.concat hba₂.symm).edges = q.1.edges ++ [s(a₂, b)] :=
      (SimpleGraph.Walk.edges_concat q.1 hba₂.symm).trans List.concat_eq_append
    have hedges_nodup : cyc.edges.Nodup := by
      rw [SimpleGraph.Walk.edges_cons, hconcat_edges, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hb_not_edges s(b, a₁) h1 (Sym2.mem_mk_left b a₁)
        · have heq := List.mem_singleton.mp h2
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hba₂.ne h1
          · exact hne h2
      · rw [List.nodup_append]
        refine ⟨hq_edges_nodup, List.nodup_singleton _, ?_⟩
        intro e he e' he' hEq
        subst hEq
        rw [List.mem_singleton.mp he'] at he
        exact hb_not_edges s(a₂, b) he (Sym2.mem_mk_right a₂ b)
    have htail_nodup : cyc.support.tail.Nodup := by
      have htail : cyc.support.tail = q.1.support ++ [b] := by
        simp [cyc, SimpleGraph.Walk.support_concat]
      rw [htail, List.nodup_append]
      refine ⟨q.2.support_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      subst hxy
      exact hb_not_q hx
    have hne_nil : cyc ≠ SimpleGraph.Walk.nil := by
      intro h; have := congrArg SimpleGraph.Walk.length h; simp [cyc] at this
    exact SimpleGraph.Walk.IsCycle.mk ⟨⟨hedges_nodup⟩, hne_nil⟩ htail_nodup
  exact hacyc cyc hcyc

private lemma tree_every_section_extends
    (htree : G.IsTree) (hn : 2 ≤ n)
    (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
    (em : EmpiricalModel (graphScenario G htree.connected hn O))
    (C₀ : Ctx (graphScenario G htree.connected hn O))
    (s₀ : Section (graphScenario G htree.connected hn O) C₀.1)
    (hs₀ : s₀ ∈ em.S C₀.1) :
    ¬ IsLC (graphScenario G htree.connected hn O) em C₀ s₀ := by
  let sc := graphScenario G htree.connected hn O
  obtain ⟨u₀, v₀, huv₀, hC₀eq⟩ := mem_graphScenario_M_iff.mp C₀.2
  -- Induct on `rem = n - T.card` to grow a connected finset `T ⊇ {u₀, v₀}` with a valid assignment `g`!
  have hgrow : ∀ (rem : ℕ) (T : Finset (Fin n)),
      n - T.card = rem →
      u₀ ∈ T → v₀ ∈ T →
      (∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ T) →
      (∃ g : (x : Fin n) → O x,
        (∀ (x : {x : Fin n // x ∈ C₀.1}), g x.1 = s₀ x) ∧
        (∀ (a b : Fin n) (hab : G.Adj a b), a ∈ T → b ∈ T →
          (fun z : {x : Fin n // x ∈ ({a, b} : Finset (Fin n))} => g z.1) ∈ em.S {a, b})) →
      ∃ g : (x : Fin n) → O x,
        (∀ (x : {x : Fin n // x ∈ C₀.1}), g x.1 = s₀ x) ∧
        (∀ (a b : Fin n) (hab : G.Adj a b),
          (fun z : {x : Fin n // x ∈ ({a, b} : Finset (Fin n))} => g z.1) ∈ em.S {a, b}) := by
    intro rem
    induction rem with
    | zero =>
      intro T hrem _ _ _ ⟨g, hg0, hgedge⟩
      have hcard : T.card = Fintype.card (Fin n) := by
        have hle : T.card ≤ Fintype.card (Fin n) := Finset.card_le_univ T
        simp only [Fintype.card_fin] at hle ⊢
        omega
      have hTun : T = Finset.univ := Finset.eq_univ_of_card T hcard
      exact ⟨g, hg0, fun a b hab => hgedge a b hab (hTun ▸ Finset.mem_univ a) (hTun ▸ Finset.mem_univ b)⟩
    | succ rem' ih =>
      intro T hrem hu₀T hv₀T hTconn ⟨g, hg0, hgedge⟩
      have hne_univ : T ≠ Finset.univ := by
        intro hEq; subst hEq; simp only [Finset.card_univ, Fintype.card_fin] at hrem; omega
      have hnot_all : ∃ w : Fin n, w ∉ T := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨w, hwT⟩ := hnot_all
      -- Walk from u₀ ∈ T to w ∉ T; extract the first edge crossing out of T!
      obtain ⟨pw⟩ := htree.connected u₀ w
      have hcross : ∀ {x y : Fin n} (p : G.Walk x y), x ∈ T → y ∉ T →
          ∃ a b : Fin n, a ∈ T ∧ b ∉ T ∧ G.Adj a b := by
        intro x y p
        induction p with
        | nil => intro hx hy; exact False.elim (hy hx)
        | @cons x₁ x₂ x₃ h12 p' ihp =>
          intro hx₁ hx₃
          by_cases hx₂ : x₂ ∈ T
          · exact ihp hx₂ hx₃
          · exact ⟨x₁, x₂, hx₁, hx₂, h12⟩
      obtain ⟨a, b, haT, hbT, hab⟩ := hcross pw hu₀T hwT
      -- Find a neighbor `a₂ ∈ T` of `a` (using `|T| ≥ 2` and connectedness of `T`) to get `g|_a ∈ S {a}`!
      have ha_nbr_T : ∃ a₂ ∈ T, G.Adj a a₂ := by
        have hex : ∃ y ∈ T, y ≠ a := by
          by_cases hau : a = u₀
          · exact ⟨v₀, hv₀T, hau ▸ huv₀.ne.symm⟩
          · exact ⟨u₀, hu₀T, Ne.symm hau⟩
        obtain ⟨y, hyT, hya⟩ := hex
        obtain ⟨py, hpyT⟩ := hTconn a haT y hyT
        cases py with
        | nil => exact False.elim (hya rfl)
        | @cons _ a₂ _ haa₂ p' =>
          exact ⟨a₂, hpyT a₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p')), haa₂⟩
      obtain ⟨a₂, ha₂T, haa₂⟩ := ha_nbr_T
      have hga_mem : (fun z : {x : Fin n // x ∈ ({a} : Finset (Fin n))} => g z.1) ∈ em.S {a} := by
        have hsub : ({a} : Finset (Fin n)) ⊆ {a, a₂} :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {a₂})
        exact em.presheaf hsub (fun z : {x : Fin n // x ∈ ({a, a₂} : Finset (Fin n))} => g z.1)
          (hgedge a a₂ haa₂ haT ha₂T)
      have hsub_ab : ({a} : Finset (Fin n)) ⊆ {a, b} :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})
      obtain ⟨tab, htab_mem, htab_eq⟩ :=
        em.flasque ({a, b} : Finset (Fin n))
          (mem_graphScenario_M_iff.mpr ⟨a, b, hab, rfl⟩)
          hsub_ab Finset.Subset.rfl _ hga_mem
      have htab_a : tab ⟨a, Finset.mem_insert_self a {b}⟩ = g a :=
        congrFun htab_eq ⟨a, Finset.mem_singleton_self a⟩
      let T' : Finset (Fin n) := insert b T
      let g' : (x : Fin n) → O x := fun x =>
        if h : x = b then h ▸ tab ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
        else g x
      have hg'_b : g' b = tab ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
        dsimp only [g']; exact dite_eq_left_iff.mpr fun h => False.elim (h rfl)
      have hg'_ne : ∀ x : Fin n, x ≠ b → g' x = g x := fun x hx => by
        dsimp only [g']; simp only [hx, ↓reduceDIte]
      have hT'card : n - T'.card = rem' := by
        rw [Finset.card_insert_of_notMem hbT]
        have hle : T.card < n := by
          have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this; omega
        omega
      have hT'conn : ∀ x ∈ T', ∀ y ∈ T', ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ T' := by
        intro x hx y hy
        have hto : ∀ z ∈ T', ∃ p : G.Walk z a, ∀ v ∈ p.support, v ∈ T' := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzb | hzT
          · subst z
            refine ⟨SimpleGraph.Walk.cons hab.symm .nil, ?_⟩
            intro v hv
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_insert_self _ T
            · exact Finset.mem_insert_of_mem haT
          · obtain ⟨pz, hpz⟩ := hTconn z hzT a haT
            exact ⟨pz, fun v hv => Finset.mem_insert_of_mem (hpz v hv)⟩
        obtain ⟨px, hpx⟩ := hto x hx
        obtain ⟨py, hpy⟩ := hto y hy
        refine ⟨px.append py.reverse, ?_⟩
        intro z hz
        have happ : ∀ {u₁ u₂ u₃ : Fin n} (w₁ : G.Walk u₁ u₂) (w₂ : G.Walk u₂ u₃),
            z ∈ (w₁.append w₂).support → z ∈ w₁.support ∨ z ∈ w₂.support := by
          intro u₁ u₂ u₃ w₁ w₂
          induction w₁ with
          | nil => intro h; exact Or.inr h
          | @cons s₁ s₂ s₃ h12 w₁' ihw =>
            intro h
            rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at h
            rcases h with rfl | h'
            · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
            · rcases ihw w₂ h' with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr h2
        rcases happ px py.reverse hz with h1 | h2
        · exact hpx z h1
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
          exact hpy z h2
      refine ih T' hT'card (Finset.mem_insert_of_mem hu₀T) (Finset.mem_insert_of_mem hv₀T) hT'conn ⟨g', ?_, ?_⟩
      · intro x
        have hxb : x.1 ≠ b := by
          intro hEq; apply hbT
          have hxC : x.1 ∈ ({u₀, v₀} : Finset (Fin n)) := hC₀eq ▸ x.2
          rcases mem_pair_iff.mp hxC with h1 | h1 <;> rw [← hEq, h1] <;> assumption
        rw [hg'_ne x.1 hxb]; exact hg0 x
      · intro x y hxy hxT' hyT'
        rcases Finset.mem_insert.mp hxT' with hxb | hxT <;>
        rcases Finset.mem_insert.mp hyT' with hyb | hyT
        · exact False.elim (hxy.ne (hxb.trans hyb.symm))
        · subst x
          have hya : y = a :=
            (tree_unique_neighbor_in_connected_finset G htree.isAcyclic hTconn hbT haT hyT
              hab.symm hxy).symm
          subst y
          have hpair : ({b, a} : Finset (Fin n)) = {a, b} := Finset.pair_comm b a
          have hEq : (fun z : {v : Fin n // v ∈ ({b, a} : Finset (Fin n))} => g' z.1) =
              restrictSec (hpair.subset) tab := by
            funext z; rcases z with ⟨vz, hvz⟩
            rcases mem_pair_iff.mp hvz with h1 | h1
            · subst vz; exact hg'_b
            · subst vz; rw [hg'_ne a hab.ne]; exact htab_a.symm
          rw [hEq]
          exact em.presheaf hpair.subset tab htab_mem
        · subst y
          have hxa : x = a :=
            (tree_unique_neighbor_in_connected_finset G htree.isAcyclic hTconn hbT haT hxT
              hab.symm hxy.symm).symm
          subst x
          have hEq : (fun z : {v : Fin n // v ∈ ({a, b} : Finset (Fin n))} => g' z.1) = tab := by
            funext z; rcases z with ⟨vz, hvz⟩
            rcases mem_pair_iff.mp hvz with h1 | h1
            · subst vz; rw [hg'_ne a hab.ne]; exact htab_a.symm
            · subst vz; exact hg'_b
          rw [hEq]; exact htab_mem
        · have hEq : (fun z : {v : Fin n // v ∈ ({x, y} : Finset (Fin n))} => g' z.1) =
              (fun z : {v : Fin n // v ∈ ({x, y} : Finset (Fin n))} => g z.1) := by
            funext z; rcases z with ⟨vz, hvz⟩
            have hne : vz ≠ b := by
              rcases mem_pair_iff.mp hvz with rfl | rfl
              · exact fun h => hbT (h ▸ hxT)
              · exact fun h => hbT (h ▸ hyT)
            exact hg'_ne vz hne
          rw [hEq]; exact hgedge x y hxy hxT hyT
  -- Base case: T₀ = {u₀, v₀}, with g₀ extending s₀!
  let T₀ : Finset (Fin n) := {u₀, v₀}
  have hT₀conn : ∀ x ∈ T₀, ∀ y ∈ T₀, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ T₀ := by
    intro x hx y hy
    rcases mem_pair_iff.mp hx with rfl | rfl <;>
    rcases mem_pair_iff.mp hy with rfl | rfl
    · exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; exact Finset.mem_insert_self _ _⟩
    · refine ⟨SimpleGraph.Walk.cons huv₀ .nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine ⟨SimpleGraph.Walk.cons huv₀.symm .nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Finset.mem_insert_self _ _
    · exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hnonempty_O : ∀ x : Fin n, Nonempty (O x) := by
    intro x
    obtain ⟨C, hCM, hxC⟩ := sc.covers x
    obtain ⟨s, _⟩ := em.nonempty_ctx C hCM
    exact ⟨s ⟨x, hxC⟩⟩
  let C₀set : Finset (Fin n) := C₀.1
  let g₀ : (x : Fin n) → O x := fun x =>
    if h : x ∈ C₀set then s₀ ⟨x, h⟩ else Classical.arbitrary (O x)
  have hg₀_base : (∀ (x : {x : Fin n // x ∈ C₀.1}), g₀ x.1 = s₀ x) ∧
      (∀ (a b : Fin n) (hab : G.Adj a b), a ∈ T₀ → b ∈ T₀ →
        (fun z : {x : Fin n // x ∈ ({a, b} : Finset (Fin n))} => g₀ z.1) ∈ em.S {a, b}) := by
    refine ⟨fun x => by
      have hx : (x.1 : Fin n) ∈ C₀set := x.2
      simp only [g₀, hx, ↓reduceDIte]; rfl, ?_⟩
    intro a b hab haT₀ hbT₀
    have hsub : ({a, b} : Finset (Fin n)) ⊆ C₀.1 := by
      rw [hC₀eq]; intro z hz
      rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption
    have hEq : (fun z : {x : Fin n // x ∈ ({a, b} : Finset (Fin n))} => g₀ z.1) =
        restrictSec hsub s₀ := by
      funext z
      have hz : (z.1 : Fin n) ∈ C₀set := hsub z.2
      simp only [restrictSec, g₀, hz, ↓reduceDIte]; rfl
    rw [hEq]
    exact em.presheaf hsub s₀ hs₀
  obtain ⟨g, hg0, hgedge⟩ := hgrow (n - T₀.card) T₀ rfl
    (Finset.mem_insert_self u₀ {v₀}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
    hT₀conn ⟨g₀, hg₀_base⟩
  refine not_not.mpr ⟨fun C x => g x.1, ⟨fun C => ?_, fun A B => by funext x; rfl⟩, ?_⟩
  · obtain ⟨a, b, hab, hCeq⟩ := mem_graphScenario_M_iff.mp C.2
    have hsub : C.1 ⊆ ({a, b} : Finset (Fin n)) := hCeq.subset
    have hres := em.presheaf hsub (fun z : {x : Fin n // x ∈ ({a, b} : Finset (Fin n))} => g z.1)
      (hgedge a b hab)
    exact hres
  · funext x; exact hg0 x

end TreeCompleteness

/-! ### Part 4b: Simple cycles yield cyclic measurement scenarios -/

section SimpleCycleScenario

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private noncomputable def otherNbr (h2 : ∀ v : Fin n, (G.neighborFinset v).card = 2)
    (v u : Fin n) (hu : u ∈ G.neighborFinset v) : Fin n :=
  Classical.choose (Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hu, h2 v]))

private lemma otherNbr_spec (h2 : ∀ v : Fin n, (G.neighborFinset v).card = 2)
    (v u : Fin n) (hu : u ∈ G.neighborFinset v) :
    (G.neighborFinset v).erase u = {otherNbr G h2 v u hu} :=
  Classical.choose_spec (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu, h2 v]))

private lemma otherNbr_adj (h2 : ∀ v : Fin n, (G.neighborFinset v).card = 2)
    (v u : Fin n) (hu : u ∈ G.neighborFinset v) :
    G.Adj v (otherNbr G h2 v u hu) := by
  have hm : otherNbr G h2 v u hu ∈ (G.neighborFinset v).erase u := by
    rw [otherNbr_spec G h2 v u hu]; exact Finset.mem_singleton_self _
  exact (SimpleGraph.mem_neighborFinset G v _).mp (Finset.mem_of_mem_erase hm)

private lemma otherNbr_ne (h2 : ∀ v : Fin n, (G.neighborFinset v).card = 2)
    (v u : Fin n) (hu : u ∈ G.neighborFinset v) :
    otherNbr G h2 v u hu ≠ u := by
  have hm : otherNbr G h2 v u hu ∈ (G.neighborFinset v).erase u := by
    rw [otherNbr_spec G h2 v u hu]; exact Finset.mem_singleton_self _
  exact (Finset.mem_erase.mp hm).1

private lemma otherNbr_eq_of_mem (h2 : ∀ v : Fin n, (G.neighborFinset v).card = 2)
    (v u w : Fin n) (hu : u ∈ G.neighborFinset v) (hw : w ∈ G.neighborFinset v) (hne : w ≠ u) :
    w = otherNbr G h2 v u hu := by
  have hm : w ∈ (G.neighborFinset v).erase u := Finset.mem_erase.mpr ⟨hne, hw⟩
  rw [otherNbr_spec G h2 v u hu, Finset.mem_singleton] at hm
  exact hm

private lemma simpleCycle_isCyclicScenario (hcyc : IsSimpleCycle G) (hn : 2 ≤ n)
    (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)] :
    IsCyclicScenario (graphScenario G hcyc.1 hn O) := by
  obtain ⟨hconn, h2⟩ := hcyc
  let v₀ : Fin n := ⟨0, by omega⟩
  have hv₀_ne : (G.neighborFinset v₀).Nonempty := Finset.card_pos.mp (by rw [h2 v₀]; omega)
  let v₁ : Fin n := Classical.choose hv₀_ne
  have hv₁_mem : v₁ ∈ G.neighborFinset v₀ := Classical.choose_spec hv₀_ne
  have hv₀₁ : G.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset G v₀ v₁).mp hv₁_mem
  -- Define infinite non-backtracking walk `seq : ℕ → Fin n × Fin n` where `seq k = (w k, w (k + 1))`.
  let stepPair : {p : Fin n × Fin n // G.Adj p.1 p.2} → {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    fun ⟨⟨a, b⟩, hab⟩ =>
      ⟨⟨b, otherNbr G h2 b a ((SimpleGraph.mem_neighborFinset G b a).mpr hab.symm)⟩,
        otherNbr_adj G h2 b a ((SimpleGraph.mem_neighborFinset G b a).mpr hab.symm)⟩
  let seqP : ℕ → {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    fun k => stepPair^[k] ⟨⟨v₀, v₁⟩, hv₀₁⟩
  let w : ℕ → Fin n := fun k => (seqP k).1.1
  have hw0 : w 0 = v₀ := rfl
  have hw1 : w 1 = v₁ := rfl
  have hw_snd : ∀ k : ℕ, (seqP k).1.2 = w (k + 1) := by
    intro k; dsimp only [w, seqP]; rw [Function.iterate_succ_apply']
  have hw_adj : ∀ k : ℕ, G.Adj (w k) (w (k + 1)) := by
    intro k; rw [← hw_snd k]; exact (seqP k).2
  have hw_step : ∀ k : ℕ,
      w (k + 2) = otherNbr G h2 (w (k + 1)) (w k)
        ((SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj k).symm) := by
    intro k
    have h1 : w (k + 2) = (seqP (k + 1)).1.2 := (hw_snd (k + 1)).symm
    have hp : seqP k = ⟨⟨w k, w (k + 1)⟩, hw_adj k⟩ := Subtype.ext (Prod.ext rfl (hw_snd k))
    have hstep_k : seqP (k + 1) = stepPair (seqP k) := Function.iterate_succ_apply' stepPair k _
    rw [h1, hstep_k, hp]
  have hw_ne_prev : ∀ k : ℕ, w (k + 2) ≠ w k := by
    intro k; rw [hw_step k]; exact otherNbr_ne G h2 _ _ _
  -- `stepPair` is injective (since `a = otherNbr b c` when `c = otherNbr b a`)!
  have hstep_inj : Function.Injective stepPair := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hEq
    have hb : b₁ = b₂ := congrArg (fun x => x.1.1) hEq
    subst hb
    have hc : otherNbr G h2 b₁ a₁ ((SimpleGraph.mem_neighborFinset G b₁ a₁).mpr h₁.symm) =
        otherNbr G h2 b₁ a₂ ((SimpleGraph.mem_neighborFinset G b₁ a₂).mpr h₂.symm) :=
      congrArg (fun x => x.1.2) hEq
    have ha : a₁ = a₂ := by
      have hm1 : a₁ ∈ G.neighborFinset b₁ := (SimpleGraph.mem_neighborFinset G b₁ a₁).mpr h₁.symm
      have hm2 : a₂ ∈ G.neighborFinset b₁ := (SimpleGraph.mem_neighborFinset G b₁ a₂).mpr h₂.symm
      have hc_mem : otherNbr G h2 b₁ a₁ hm1 ∈ G.neighborFinset b₁ :=
        (SimpleGraph.mem_neighborFinset G b₁ _).mpr (otherNbr_adj G h2 b₁ a₁ hm1)
      have ha1_eq := otherNbr_eq_of_mem G h2 b₁ _ a₁ hc_mem hm1 (otherNbr_ne G h2 b₁ a₁ hm1).symm
      have ha2_eq := otherNbr_eq_of_mem G h2 b₁ _ a₂ hc_mem hm2 (by rw [hc]; exact (otherNbr_ne G h2 b₁ a₂ hm2).symm)
      exact ha1_eq.trans ha2_eq.symm
    subst ha; rfl
  -- By pigeonhole on the finite type `Fin n`, `w` repeats; let `m > 0` be the least period returning to `v₀`!
  have hrepeat_pair : ∃ k : ℕ, 0 < k ∧ seqP k = seqP 0 := by
    have hnotinj : ¬ Function.Injective seqP := by
      intro hinj
      have : Finite ℕ := Finite.of_injective seqP hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hne.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have hiter : stepPair^[i] (seqP (j - i)) = stepPair^[i] (seqP 0) := by
      dsimp only [seqP]
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), Function.iterate_zero_apply]
      exact hij.symm
    exact (hstep_inj.iterate i) hiter
  have hex_return : ∃ k : ℕ, 0 < k ∧ w k = v₀ := by
    obtain ⟨k, hk, hEq⟩ := hrepeat_pair
    exact ⟨k, hk, congrArg (fun x => x.1.1) hEq⟩
  let m : ℕ := Nat.find hex_return
  have hm_pos : 0 < m := (Nat.find_spec hex_return).1
  have hm_eq : w m = v₀ := (Nat.find_spec hex_return).2
  have hm_min : ∀ k : ℕ, 0 < k → k < m → w k ≠ v₀ := fun k hk hkm =>
    fun h => Nat.find_min hex_return hkm ⟨hk, h⟩
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with hm1 | hm2
    · exact hv₀₁.ne (hw0.symm.trans (hm1 ▸ hm_eq).symm)
    · have h2 : w 2 = w 0 := (hm2 ▸ hm_eq).trans hw0.symm
      exact hw_ne_prev 0 h2
  -- `w` is injective on `0 .. m - 1`!
  have hw_inj : ∀ i j : ℕ, i < m → j < m → w i = w j → i = j := by
    intro i j hi hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    by_cases hi0 : i = 0
    · subst hi0; exact hm_min j (by omega) hj hij.symm
    · -- Look at the smallest `j' > i'` with `w j' = w i'` (`i' > 0`, `j' < m`).
      -- Wait: if `w i = w j` with `0 < i < j < m`, then `w i` has neighbors `w (i-1), w (i+1)` AND `w (j-1)`!
      -- Since `deg(w i) = 2`, either `w (j-1) = w (i-1)` (step backward!) or `w (j-1) = w (i+1)` (palindrome!).
      -- Better yet: prove by induction on `i` that `w i ≠ w j` for all `i < j < m`?
      -- Even simpler: prove `∀ d, 0 < d → d < m → ∀ i, i + d < m → w i ≠ w (i + d)`?
      -- No! Wait: if `w (j-1) = w (i+1)`, then `w` walks backward along `i+1, ..., j-1`, hitting a vertex `w k = w (k+1)` or `w k = w (k+2)`!
      -- Let's prove: `∀ a b, a < b → b < m → w a ≠ w b` by strong induction on `b - a`!
      have hno_eq : ∀ d : ℕ, 0 < d → ∀ a : ℕ, a + d < m → w a ≠ w (a + d) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro hdpos a had heq
          by_cases hd1 : d = 1
          · subst hd1; exact (hw_adj a).ne heq
          · by_cases hd2 : d = 2
            · subst hd2; exact (hw_ne_prev a).symm heq
            · by_cases ha0 : a = 0
              · subst ha0
                rw [Nat.zero_add] at heq
                exact hm_min d hdpos (by omega) (heq.symm.trans hw0)
              · -- `w (a + d) = w a` has neighbors `w (a - 1)` and `w (a + 1)` (distinct!).
                -- Also `w (a + d - 1)` is a neighbor of `w (a + d) = w a`!
                have h_am1_adj : w (a - 1) ∈ G.neighborFinset (w a) := by
                  rw [SimpleGraph.mem_neighborFinset]
                  have := (hw_adj (a - 1)).symm; rwa [Nat.sub_add_cancel (by omega)] at this
                have h_ap1_adj : w (a + 1) ∈ G.neighborFinset (w a) :=
                  (SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj a)
                have h_prev_adj : w (a + d - 1) ∈ G.neighborFinset (w a) := by
                  rw [heq, SimpleGraph.mem_neighborFinset]
                  have := (hw_adj (a + d - 1)).symm; rwa [Nat.sub_add_cancel (by omega)] at this
                have h_ne_nbr : w (a + 1) ≠ w (a - 1) := by
                  have := hw_ne_prev (a - 1)
                  rwa [show a - 1 + 2 = a + 1 by omega] at this
                have h_eq_or : w (a + d - 1) = w (a - 1) ∨ w (a + d - 1) = w (a + 1) := by
                  by_cases h1 : w (a + d - 1) = w (a - 1)
                  · exact Or.inl h1
                  · right
                    exact (otherNbr_eq_of_mem G h2 (w a) (w (a - 1)) (w (a + d - 1)) h_am1_adj h_prev_adj h1).trans
                      (otherNbr_eq_of_mem G h2 (w a) (w (a - 1)) (w (a + 1)) h_am1_adj h_ap1_adj h_ne_nbr).symm
                rcases h_eq_or with hback | hpal
                · exfalso
                  have hdesc : ∀ a' : ℕ, a' + d < m → w a' ≠ w (a' + d) := by
                    intro a'
                    induction a' with
                    | zero =>
                      intro hlt' h0
                      rw [Nat.zero_add] at h0
                      exact hm_min d hdpos (by omega) (h0.symm.trans hw0)
                    | succ a'' iha =>
                      intro hlt' heq'
                      have h1_adj : w a'' ∈ G.neighborFinset (w (a'' + 1)) :=
                        (SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj a'').symm
                      have h2_adj : w (a'' + 2) ∈ G.neighborFinset (w (a'' + 1)) :=
                        (SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj (a'' + 1))
                      have h3_adj : w (a'' + d) ∈ G.neighborFinset (w (a'' + 1)) := by
                        rw [heq', SimpleGraph.mem_neighborFinset]
                        have := (hw_adj (a'' + d)).symm; rwa [show a'' + d + 1 = a'' + 1 + d by omega] at this
                      by_cases h1 : w (a'' + d) = w a''
                      · exact iha (by omega) h1.symm
                      · have h2 := (otherNbr_eq_of_mem G h2 _ _ _ h1_adj h3_adj h1).trans
                          (otherNbr_eq_of_mem G h2 _ _ _ h1_adj h2_adj (hw_ne_prev a'')).symm
                        exact ihd (d - 2) (by omega) (by omega) (a'' + 2) (by omega)
                          (by rw [show a'' + 2 + (d - 2) = a'' + d by omega]; exact h2.symm)
                  exact hdesc a had heq
                · -- Palindrome! `w (a + 1) = w (a + 1 + (d - 2))`, gap `d - 2 < d`!
                  exact ihd (d - 2) (by omega) (by omega) (a + 1) (by omega)
                    (by rw [show a + 1 + (d - 2) = a + d - 1 by omega]; exact hpal.symm)
      exact hno_eq (j - i) (by omega) i (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
  -- Show `S = {w 0, ..., w (m - 1)}` is closed under `G.Adj`!
  -- First: `w (m - 1)` is the OTHER neighbor of `v₀ = w 0` (distinct from `w 1 = v₁`)!
  have hwm1_adj : G.Adj (w (m - 1)) v₀ := by
    have := hw_adj (m - 1); rwa [Nat.sub_add_cancel (by omega), hm_eq] at this
  have hwm1_ne_w1 : w (m - 1) ≠ w 1 := fun h => by
    have := hw_inj (m - 1) 1 (by omega) (by omega) h; omega
  let S : Finset (Fin n) := (Finset.range m).image w
  have hS_closed : ∀ x ∈ S, ∀ y : Fin n, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.mp hx
    have hkm' : k < m := Finset.mem_range.mp hkm
    by_cases hk0 : k = 0
    · subst hk0
      have hy_mem : y ∈ G.neighborFinset (w 0) := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
      have hw1_mem : w 1 ∈ G.neighborFinset (w 0) := (SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj 0)
      have hwm1_mem : w (m - 1) ∈ G.neighborFinset (w 0) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr hwm1_adj.symm
      by_cases hy1 : y = w 1
      · rw [hy1]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hy_eq : y = w (m - 1) :=
          (otherNbr_eq_of_mem G h2 (w 0) (w 1) y hw1_mem hy_mem hy1).trans
            (otherNbr_eq_of_mem G h2 (w 0) (w 1) (w (m - 1)) hw1_mem hwm1_mem hwm1_ne_w1).symm
        rw [hy_eq]; exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hy_mem : y ∈ G.neighborFinset (w k) := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
      have hprev_mem : w (k - 1) ∈ G.neighborFinset (w k) := by
        rw [SimpleGraph.mem_neighborFinset]
        have := (hw_adj (k - 1)).symm; rwa [Nat.sub_add_cancel (by omega)] at this
      have hnext_mem : w (k + 1) ∈ G.neighborFinset (w k) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hw_adj k)
      have hne_pn : w (k + 1) ≠ w (k - 1) := by
        have := hw_ne_prev (k - 1); rwa [show k - 1 + 2 = k + 1 by omega] at this
      by_cases hyp : y = w (k - 1)
      · rw [hyp]; exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hy_eq : y = w (k + 1) :=
          (otherNbr_eq_of_mem G h2 (w k) (w (k - 1)) y hprev_mem hy_mem hyp).trans
            (otherNbr_eq_of_mem G h2 (w k) (w (k - 1)) (w (k + 1)) hprev_mem hnext_mem hne_pn).symm
        rw [hy_eq]
        by_cases hkl : k + 1 = m
        · rw [hkl, hm_eq, ← hw0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : ∀ y : Fin n, y ∈ S := by
    intro y
    obtain ⟨p⟩ := hconn (w 0) y
    have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ a₂ a₃ h12 q' ih => intro ha₁; exact ih (hS_closed a₁ ha₁ a₂ h12)
    exact hwalk p (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  -- Define `v : Fin m → Fin n := fun i => w i.1` (bijective!).
  let v : Fin m → Fin n := fun i => w i.1
  have hv_inj : Function.Injective v := fun i j hij => Fin.ext (hw_inj i.1 j.1 i.2 j.2 hij)
  have hv_surj : Function.Surjective v := by
    intro y
    obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.mp (hS_univ y)
    exact ⟨⟨k, Finset.mem_range.mp hkm⟩, rfl⟩
  have hv_adj_next : ∀ i : Fin m, G.Adj (v i) (v (cycNext hm_ge3 i)) := by
    intro i
    dsimp only [v, cycNext, cycAdd]
    by_cases hlt : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; exact hw_adj i.1
    · have hEq : i.1 + 1 = m := by omega
      have hadj := hw_adj i.1
      rw [hEq, hm_eq] at hadj
      rw [hEq, Nat.mod_self, hw0]
      exact hadj
  -- Every edge `{x, y}` of `G` is `{v i, v (cycNext i)}` for a unique `i : Fin m`!
  have hv_adj_iff : ∀ i j : Fin m, G.Adj (v i) (v j) ↔ j = cycNext hm_ge3 i ∨ i = cycNext hm_ge3 j := by
    intro i j
    constructor
    · intro hadj
      let prev_i : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hprev_next : cycNext hm_ge3 prev_i = i := by
        apply Fin.ext; dsimp only [cycNext, cycAdd, prev_i]
        rw [Nat.mod_add_mod, show i.1 + m - 1 + 1 = i.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hprev_adj : G.Adj (v i) (v prev_i) := by
        have := (hv_adj_next prev_i).symm; rwa [hprev_next] at this
      have hnext_adj : G.Adj (v i) (v (cycNext hm_ge3 i)) := hv_adj_next i
      have hprev_ne_next : v (cycNext hm_ge3 i) ≠ v prev_i := by
        intro h; have h1 := hv_inj h
        have h2 := congrArg (cycNext hm_ge3) h1
        rw [hprev_next] at h2
        exact cycNext_ne_prev hm_ge3 i h2
      by_cases hj : j = prev_i
      · exact Or.inr (hj ▸ hprev_next.symm)
      · left
        apply hv_inj
        exact (otherNbr_eq_of_mem G h2 (v i) (v prev_i) (v j)
            ((SimpleGraph.mem_neighborFinset G _ _).mpr hprev_adj)
            ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
            (fun h => hj (hv_inj h))).trans
          (otherNbr_eq_of_mem G h2 (v i) (v prev_i) (v (cycNext hm_ge3 i))
            ((SimpleGraph.mem_neighborFinset G _ _).mpr hprev_adj)
            ((SimpleGraph.mem_neighborFinset G _ _).mpr hnext_adj)
            hprev_ne_next).symm
    · rintro (rfl | rfl)
      · exact hv_adj_next i
      · exact (hv_adj_next j).symm
  -- Build the cyclic bijection `e : Fin m ≃ Ctx (graphScenario G hconn hn O)`!
  let toCtx : Fin m → Ctx (graphScenario G hconn hn O) :=
    fun i => mkEdgeCtx hconn hn O (hv_adj_next i)
  have htoCtx_inj : Function.Injective toCtx := by
    intro i j hij
    by_contra hne
    have hset : ({v i, v (cycNext hm_ge3 i)} : Finset (Fin n)) = {v j, v (cycNext hm_ge3 j)} :=
      congrArg Subtype.val hij
    have h1 : v i ∈ ({v j, v (cycNext hm_ge3 j)} : Finset (Fin n)) :=
      hset ▸ Finset.mem_insert_self _ _
    have h2 : v (cycNext hm_ge3 i) ∈ ({v j, v (cycNext hm_ge3 j)} : Finset (Fin n)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases mem_pair_iff.mp h1 with h1' | h1'
    · exact hne (hv_inj h1')
    · have hi : i = cycNext hm_ge3 j := hv_inj h1'
      rcases mem_pair_iff.mp h2 with h2' | h2'
      · exact cycNext_ne_prev hm_ge3 j (hi ▸ hv_inj h2')
      · exact hne (cycNext_inj hm_ge3 (hv_inj h2'))
  have htoCtx_surj : Function.Surjective toCtx := by
    intro C
    obtain ⟨x, y, hxy, hCeq⟩ := mem_graphScenario_M_iff.mp C.2
    obtain ⟨i, rfl⟩ := hv_surj x
    obtain ⟨j, rfl⟩ := hv_surj y
    rcases (hv_adj_iff i j).mp hxy with rfl | rfl
    · exact ⟨i, Subtype.ext hCeq.symm⟩
    · exact ⟨j, Subtype.ext ((Finset.pair_comm (v j) (v (cycNext hm_ge3 j))).trans hCeq.symm)⟩
  refine ⟨m, hm_ge3, Equiv.ofBijective toCtx ⟨htoCtx_inj, htoCtx_surj⟩, ?_⟩
  intro i j hij
  rw [cyc_adj_iff hm_ge3 i j]
  change (({v i, v (cycNext hm_ge3 i)} : Finset (Fin n)) ∩
    {v j, v (cycNext hm_ge3 j)}).Nonempty ↔ _
  constructor
  · rintro ⟨z, hz⟩
    rw [Finset.mem_inter] at hz
    rcases mem_pair_iff.mp hz.1 with h1 | h1 <;>
    rcases mem_pair_iff.mp hz.2 with h2 | h2
    · exact False.elim (hij (hv_inj (h1.symm.trans h2)))
    · exact Or.inr (hv_inj (h1.symm.trans h2))
    · exact Or.inl (hv_inj (h2.symm.trans h1))
    · exact False.elim (hij (cycNext_inj hm_ge3 (hv_inj (h1.symm.trans h2))))
  · rintro (rfl | rfl)
    · exact ⟨v (cycNext hm_ge3 i), Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩
    · exact ⟨v (cycNext hm_ge3 j), Finset.mem_inter.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

end SimpleCycleScenario

/-! ### Part 4c: Non-tree, non-cycle connected graphs fail at all depths `k` -/

section NonTreeNonCycle

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Every vertex on a cycle `c : G.Walk v v` has at least two distinct neighbors in `c.support`. -/
private lemma cycle_vertex_two_nbrs_in_support {v : Fin n} (c : G.Walk v v) (hc : c.IsCycle)
    {w : Fin n} (hw : w ∈ c.support) :
    ∃ a b : Fin n, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ G.Adj w a ∧ G.Adj w b := by
  have hc' : (c.rotate w hw).IsCycle := hc.rotate hw
  have hsupp : ∀ z : Fin n, z ∈ (c.rotate w hw).support ↔ z ∈ c.support :=
    fun z => SimpleGraph.Walk.mem_support_rotate_iff c w hw
  have hlen : 3 ≤ (c.rotate w hw).length := hc'.three_le_length
  generalize hmatch : c.rotate w hw = c' at hc' hsupp hlen
  cases c' with
  | nil => simp at hlen
  | @cons _ a _ hwa p =>
    have hpend : ∃ b : Fin n, ∃ q : G.Walk a b, ∃ hbw : G.Adj b w, p = q.concat hbw := by
      cases hrev : p.reverse with
      | nil => exact False.elim (hwa.ne rfl)
      | @cons _ b _ hwb r =>
        refine ⟨b, r.reverse, hwb.symm, ?_⟩
        have := congrArg SimpleGraph.Walk.reverse hrev
        simpa [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using this
    obtain ⟨b, q, hbw, hp_eq⟩ := hpend
    have ha_supp : a ∈ (SimpleGraph.Walk.cons hwa p).support :=
      List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p)
    have hb_supp : b ∈ (SimpleGraph.Walk.cons hwa p).support := by
      rw [hp_eq]
      exact List.mem_cons_of_mem _ (by simp [SimpleGraph.Walk.support_concat])
    have hab : a ≠ b := by
      intro hEq
      have hnodup := hc'.support_nodup
      rw [hp_eq] at hnodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
        List.tail_cons] at hnodup
      have hq_len : 1 ≤ q.length := by
        rw [hp_eq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat] at hlen
        omega
      cases q with
      | nil => simp at hq_len
      | @cons _ z _ haz q' =>
        simp only [SimpleGraph.Walk.support_cons, List.cons_append, List.nodup_cons] at hnodup
        have hb_mem : b ∈ q'.support := SimpleGraph.Walk.end_mem_support q'
        exact hnodup.1 (List.mem_append_left _ (hEq ▸ hb_mem))
    exact ⟨a, b, hab, (hsupp a).mp ha_supp, (hsupp b).mp hb_supp, hwa, hbw.symm⟩

/-- Every connected finite simple graph that is neither a tree nor a simple cycle contains a cycle
edge `e* = {x, y}` and a vertex `w₀ ∉ {x, y}` of degree `≥ 3`. -/
private lemma exists_cycle_edge_and_deg3 (hconn : G.Connected)
    (hnotTree : ¬ G.IsTree) (hnotCyc : ¬ IsSimpleCycle G) :
    ∃ (uStar vStar w₀ : Fin n) (_ : G.Adj uStar vStar) (q : G.Walk uStar vStar),
      s(uStar, vStar) ∉ q.edges ∧
      w₀ ≠ uStar ∧ w₀ ≠ vStar ∧
      3 ≤ (G.neighborFinset w₀).card := by
  have hnotAcyc : ¬ G.IsAcyclic := fun ha => hnotTree ⟨hconn, ha⟩
  unfold SimpleGraph.IsAcyclic at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨v, c, hc⟩ := hnotAcyc
  have hdeg3 : ∃ w₀ ∈ c.support, 3 ≤ (G.neighborFinset w₀).card := by
    by_contra hno
    push Not at hno
    have hdeg_eq2 : ∀ w ∈ c.support, (G.neighborFinset w).card = 2 := by
      intro w hw
      obtain ⟨a, b, hab, _, _, hwa, hwb⟩ := cycle_vertex_two_nbrs_in_support G c hc hw
      have hle : ({a, b} : Finset (Fin n)).card ≤ (G.neighborFinset w).card := by
        apply Finset.card_le_card
        intro z hz
        rcases mem_pair_iff.mp hz with h | h
        · rw [h]; exact (SimpleGraph.mem_neighborFinset G w a).mpr hwa
        · rw [h]; exact (SimpleGraph.mem_neighborFinset G w b).mpr hwb
      rw [Finset.card_pair hab] at hle
      have hlt := hno w hw
      omega
    have hclosed : ∀ w ∈ c.support, ∀ y : Fin n, G.Adj w y → y ∈ c.support := by
      intro w hw y hwy
      obtain ⟨a, b, hab, haS, hbS, hwa, hwb⟩ := cycle_vertex_two_nbrs_in_support G c hc hw
      have hsub : ({a, b} : Finset (Fin n)) ⊆ G.neighborFinset w := by
        intro z hz; rcases mem_pair_iff.mp hz with h | h
        · rw [h]; exact (SimpleGraph.mem_neighborFinset G w a).mpr hwa
        · rw [h]; exact (SimpleGraph.mem_neighborFinset G w b).mpr hwb
      have hEq : ({a, b} : Finset (Fin n)) = G.neighborFinset w :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hdeg_eq2 w hw])
      have hy : y ∈ ({a, b} : Finset (Fin n)) :=
        hEq ▸ (SimpleGraph.mem_neighborFinset G w y).mpr hwy
      rcases mem_pair_iff.mp hy with h | h <;> rwa [h]
    have hall : ∀ y : Fin n, y ∈ c.support := by
      intro y
      obtain ⟨p⟩ := hconn v y
      have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a₁ a₂ a₃ h12 q' ih => intro ha₁; exact ih (hclosed a₁ ha₁ a₂ h12)
      exact hwalk p (SimpleGraph.Walk.start_mem_support c)
    exact hnotCyc ⟨hconn, fun w => hdeg_eq2 w (hall w)⟩
  obtain ⟨w₀, hw₀, hdegw₀⟩ := hdeg3
  have hc' : (c.rotate w₀ hw₀).IsCycle := hc.rotate hw₀
  have hlen : 3 ≤ (c.rotate w₀ hw₀).length := hc'.three_le_length
  generalize hmatch : c.rotate w₀ hw₀ = c' at hc' hlen
  cases c' with
  | nil => rw [SimpleGraph.Walk.length_nil] at hlen; omega
  | @cons _ x _ hwx p =>
    cases p with
    | nil => rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen; omega
    | @cons _ y _ hxy rest =>
      have hnodup_edges : (SimpleGraph.Walk.cons hwx (SimpleGraph.Walk.cons hxy rest)).edges.Nodup :=
        hc'.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons] at hnodup_edges
      have hnodup_supp : (SimpleGraph.Walk.cons hwx (SimpleGraph.Walk.cons hxy rest)).support.tail.Nodup :=
        hc'.support_nodup
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup_supp
      have hwx_ne : w₀ ≠ x := hwx.ne
      have hwy_ne : w₀ ≠ y := by
        intro hEq
        cases rest with
        | nil =>
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil] at hlen
          omega
        | @cons _ z _ hyz rest' =>
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup_supp
          exact hnodup_supp.2.1 (hEq ▸ SimpleGraph.Walk.end_mem_support rest')
      let q : G.Walk x y := SimpleGraph.Walk.cons hwx.symm rest.reverse
      have hq_not : s(x, y) ∉ q.edges := by
        rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse, List.mem_cons]
        rintro (h1 | h2)
        · rcases Sym2.eq_iff.mp h1 with ⟨_, hEq⟩ | ⟨hEq, _⟩
          · exact hwy_ne hEq.symm
          · exact hwx_ne hEq.symm
        · rw [List.mem_reverse] at h2
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup_edges).2).1 h2
      exact ⟨x, y, w₀, hxy, q, hq_not, hwx_ne, hwy_ne, hdegw₀⟩

end NonTreeNonCycle

/-! ### Part 4: Complete Two-Way Site Classification for All Connected Finite Simple Graphs -/

/-- **Part 4 — Complete Two-Way Site Classification for Connected Finite Simple Graphs.** -/
theorem part4_graph_classification (R : Type) [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ((∀ (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
        (em : EmpiricalModel (graphScenario G hconn hn O)),
        ∃ k : ℕ, ∀ (C₀ : Ctx (graphScenario G hconn hn O))
                   (s₀ : Section (graphScenario G hconn hn O) C₀.1),
          s₀ ∈ em.S C₀.1 →
          (IsLC (graphScenario G hconn hn O) em C₀ s₀ ↔
           IsCLCk R k (graphScenario G hconn hn O) em C₀ s₀)) ↔
     (G.IsTree ∨ IsSimpleCycle G)) ∧
    ((∀ (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
        (em : EmpiricalModel (graphScenario G hconn hn O)),
        ∃ k : ℕ,
          IsSC (graphScenario G hconn hn O) em ↔
          IsCSC R (iterJoint k ⟨graphScenario G hconn hn O, em⟩).1
                  (iterJoint k ⟨graphScenario G hconn hn O, em⟩).2) ↔
     (G.IsTree ∨ IsSimpleCycle G)) := by
  -- Forward non-completeness counterexample whenever `¬ G.IsTree ∧ ¬ IsSimpleCycle G`:
  have hneg : ¬ (G.IsTree ∨ IsSimpleCycle G) →
      ∃ (em : EmpiricalModel (scFin3 G hconn hn))
        (C₀ : Ctx (scFin3 G hconn hn)) (s₀ : Section (scFin3 G hconn hn) C₀.1),
        s₀ ∈ em.S C₀.1 ∧
        IsSC (scFin3 G hconn hn) em ∧
        IsLC (scFin3 G hconn hn) em C₀ s₀ ∧
        ∀ k : ℕ,
          ¬ IsCSC R (iterJoint k ⟨scFin3 G hconn hn, em⟩).1
                    (iterJoint k ⟨scFin3 G hconn hn, em⟩).2 ∧
          ¬ IsCLCk R k (scFin3 G hconn hn) em C₀ s₀ := by
    intro hnot
    push Not at hnot
    obtain ⟨uStar, vStar, w₀, hadj, q, hq, hw_u, hw_v, hdeg3⟩ :=
      exists_cycle_edge_and_deg3 G hconn hnot.1 hnot.2
    -- Extract 3 distinct neighbors `a, b, d` of `w₀`!
    obtain ⟨a, ha, s1, hs1_sub, ha_not, hs1_card⟩ :
        ∃ a ∈ G.neighborFinset w₀, ∃ s1 ⊆ G.neighborFinset w₀, a ∉ s1 ∧ 2 ≤ s1.card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w₀).card)
      refine ⟨a, ha, (G.neighborFinset w₀).erase a, Finset.erase_subset _ _,
        Finset.notMem_erase _ _, ?_⟩
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb1, d, hd1, hbd⟩ := Finset.one_lt_card.mp (by omega : 1 < s1.card)
    have hb : b ∈ G.neighborFinset w₀ := hs1_sub hb1
    have hd : d ∈ G.neighborFinset w₀ := hs1_sub hd1
    have hab : a ≠ b := fun h => ha_not (h ▸ hb1)
    have had : a ≠ d := fun h => ha_not (h ▸ hd1)
    let em := graphEqIneqModel G hconn hn uStar vStar hadj
    let Ca : Ctx (scFin3 G hconn hn) :=
      mkEdgeCtx hconn hn (fun _ => Fin 3) ((SimpleGraph.mem_neighborFinset G w₀ a).mp ha)
    let Cb : Ctx (scFin3 G hconn hn) :=
      mkEdgeCtx hconn hn (fun _ => Fin 3) ((SimpleGraph.mem_neighborFinset G w₀ b).mp hb)
    let Cd : Ctx (scFin3 G hconn hn) :=
      mkEdgeCtx hconn hn (fun _ => Fin 3) ((SimpleGraph.mem_neighborFinset G w₀ d).mp hd)
    have hCa_ne_Cb : Ca ≠ Cb := by
      intro h
      have hset : ({w₀, a} : Finset (Fin n)) = {w₀, b} := congrArg Subtype.val h
      have ha_in : a ∈ ({w₀, b} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
      rcases mem_pair_iff.mp ha_in with h1 | h1
      · exact ((SimpleGraph.mem_neighborFinset G w₀ a).mp ha).ne.symm h1
      · exact hab h1
    have hCb_ne_Cd : Cb ≠ Cd := by
      intro h
      have hset : ({w₀, b} : Finset (Fin n)) = {w₀, d} := congrArg Subtype.val h
      have hb_in : b ∈ ({w₀, d} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases mem_pair_iff.mp hb_in with h1 | h1
      · exact ((SimpleGraph.mem_neighborFinset G w₀ b).mp hb).ne.symm h1
      · exact hbd h1
    have hCd_ne_Ca : Cd ≠ Ca := by
      intro h
      have hset : ({w₀, d} : Finset (Fin n)) = {w₀, a} := congrArg Subtype.val h
      have hd_in : d ∈ ({w₀, a} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      rcases mem_pair_iff.mp hd_in with h1 | h1
      · exact ((SimpleGraph.mem_neighborFinset G w₀ d).mp hd).ne.symm h1
      · exact had h1.symm
    have hne_eStar : ∀ (C : Ctx (scFin3 G hconn hn)), w₀ ∈ C.1 →
        C ≠ eStarCtx G hconn hn uStar vStar hadj := by
      intro C hwC hEq
      have hw_in : w₀ ∈ ({uStar, vStar} : Finset (Fin n)) := by
        have hval : C.1 = ({uStar, vStar} : Finset (Fin n)) := congrArg Subtype.val hEq
        rwa [← hval]
      rcases mem_pair_iff.mp hw_in with h1 | h1
      · exact hw_u h1
      · exact hw_v h1
    have hCa_ne : Ca ≠ eStarCtx G hconn hn uStar vStar hadj := hne_eStar Ca (Finset.mem_insert_self _ _)
    have hCb_ne : Cb ≠ eStarCtx G hconn hn uStar vStar hadj := hne_eStar Cb (Finset.mem_insert_self _ _)
    have hCd_ne : Cd ≠ eStarCtx G hconn hn uStar vStar hadj := hne_eStar Cd (Finset.mem_insert_self _ _)
    let sa : {s : Section (scFin3 G hconn hn) Ca.1 // s ∈ em.S Ca.1} :=
      ⟨fun _ => (0 : Fin 3), const_mem_of_ne_eStar G hconn hn uStar vStar hadj Ca hCa_ne 0⟩
    let sb : {s : Section (scFin3 G hconn hn) Cb.1 // s ∈ em.S Cb.1} :=
      ⟨fun _ => (0 : Fin 3), const_mem_of_ne_eStar G hconn hn uStar vStar hadj Cb hCb_ne 0⟩
    let sd : {s : Section (scFin3 G hconn hn) Cd.1 // s ∈ em.S Cd.1} :=
      ⟨fun _ => (0 : Fin 3), const_mem_of_ne_eStar G hconn hn uStar vStar hadj Cd hCd_ne 0⟩
    have hSC : IsSC (scFin3 G hconn hn) em :=
      graphEqIneqModel_isSC_of_altWalk G hconn hn uStar vStar hadj q hq
    refine ⟨em, Ca, sa.1, sa.2, hSC, hSC Ca sa.1 sa.2, fun k => ?_⟩
    exact triangle_all_depth_survival R (scFin3 G hconn hn) em Ca Cb Cd
      hCa_ne_Cb hCb_ne_Cd hCd_ne_Ca.symm
      ⟨w₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
      ⟨w₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
      ⟨w₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
      sa.1 sa.2 sb.1 sb.2 sd.1 sd.2
      (graphEqIneqCocycle G hconn hn uStar vStar hadj R)
      (graphEqIneqCocycle_mem_ker G hconn hn uStar vStar hadj R)
      (graphEqIneqCocycle_of_ne G hconn hn uStar vStar hadj R Ca hCa_ne)
      (graphEqIneqCocycle_of_ne G hconn hn uStar vStar hadj R Cb hCb_ne)
      (graphEqIneqCocycle_of_ne G hconn hn uStar vStar hadj R Cd hCd_ne)
      k
  -- Positive direction for both LC and SC:
  have hpos : (G.IsTree ∨ IsSimpleCycle G) →
      ∀ (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
        (em : EmpiricalModel (graphScenario G hconn hn O)),
        ∃ k : ℕ,
          (∀ (C₀ : Ctx (graphScenario G hconn hn O))
             (s₀ : Section (graphScenario G hconn hn O) C₀.1),
            s₀ ∈ em.S C₀.1 →
            (IsLC (graphScenario G hconn hn O) em C₀ s₀ ↔
             IsCLCk R k (graphScenario G hconn hn O) em C₀ s₀)) ∧
          (IsSC (graphScenario G hconn hn O) em ↔
           IsCSC R (iterJoint k ⟨graphScenario G hconn hn O, em⟩).1
                   (iterJoint k ⟨graphScenario G hconn hn O, em⟩).2) := by
    rintro (htree | hcyc) O _ _ em
    · -- Tree: complete at k = 0!
      refine ⟨0, fun C₀ s₀ hs₀ => ?_, ?_⟩
      · have hnotLC := tree_every_section_extends G htree hn O em C₀ s₀ hs₀
        exact ⟨fun h => False.elim (hnotLC h), fun h => False.elim (hnotLC (isCLCk_implies_isLC R 0 h))⟩
      · have hnotSC : ¬ IsSC (graphScenario G hconn hn O) em := by
          intro hSC
          obtain ⟨C, hCM⟩ := (graphScenario G hconn hn O).nonempty_cover
          obtain ⟨s, hs⟩ := em.nonempty_ctx C hCM
          exact tree_every_section_extends G htree hn O em ⟨C, hCM⟩ s hs (hSC ⟨C, hCM⟩ s hs)
        exact ⟨fun h => False.elim (hnotSC h),
          fun h => False.elim (hnotSC (isCSC_iterJoint_implies_isSC R 0 h))⟩
    · -- Simple cycle: complete at k = sc.M.card - 1 via Part 1!
      exact ⟨(graphScenario G hconn hn O).M.card - 1,
        part1_cyclic_completeness R (graphScenario G hconn hn O) em
          (simpleCycle_isCyclicScenario G hcyc hn O)⟩
  constructor
  · constructor
    · intro hLC
      by_contra hnot
      obtain ⟨em, C₀, s₀, hs₀, _, hLC0, hsurv⟩ := hneg hnot
      obtain ⟨k, hk⟩ := hLC (fun _ => Fin 3) em
      exact (hsurv k).2 ((hk C₀ s₀ hs₀).mp hLC0)
    · intro h O _ _ em
      obtain ⟨k, hkLC, _⟩ := hpos h O em
      exact ⟨k, hkLC⟩
  · constructor
    · intro hSC_all
      by_contra hnot
      obtain ⟨em, _, _, _, hSC0, _, hsurv⟩ := hneg hnot
      obtain ⟨k, hk⟩ := hSC_all (fun _ => Fin 3) em
      exact (hsurv k).1 (hk.mp hSC0)
    · intro h O _ _ em
      obtain ⟨k, _, hkSC⟩ := hpos h O em
      exact ⟨k, hkSC⟩

end CechCohomologyDescent
