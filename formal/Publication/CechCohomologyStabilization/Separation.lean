import Publication.CechCohomologyStabilization.Stabilization

namespace CechCohomologyStabilization

open scoped BigOperators

/-!
# Identical-Intersection-Graph Completeness Separation on `K₄ - e` (Part 4)

Proves Part 4 of `CechCohomologyStabilization.statement`:
- `k4MinusEIncompleteScenario O₁` (`M₁ = {{0,1}, {1,2,3}, {0,2,4}, {3,4}}` on `Fin 5`) and
  `k4MinusEAcyclicScenario O₂` (`M₂ = {{0,5}, {0,1,2}, {0,1,3}, {1,4}}` on `Fin 6`) have
  isomorphic intersection graphs (`≃g K₄ - e`).
- `k4MinusEAcyclicScenario O` is Graham-acyclic: every local section of every empirical model
  extends to a compatible family, so iterated Čech cohomology is universally complete at `k = 0`.
- `k4MinusEIncompleteScenario (fun _ => Fin 3)` admits a strongly contextual empirical model
  with a depth-0 pure-basis triangle witness `{A, B, C}`, escaping `IsCLCk` and `IsCSC` at
  every depth `k ≥ 0` over every nontrivial commutative ring `R`.
-/

/-! ### Section 1: Graph isomorphism `I(M₁) ≃g I(M₂)` -/

private lemma k4eInc_ne_AB : k4eIncA ≠ k4eIncB := by decide
private lemma k4eInc_ne_AC : k4eIncA ≠ k4eIncC := by decide
private lemma k4eInc_ne_AD : k4eIncA ≠ k4eIncD := by decide
private lemma k4eInc_ne_BC : k4eIncB ≠ k4eIncC := by decide
private lemma k4eInc_ne_BD : k4eIncB ≠ k4eIncD := by decide
private lemma k4eInc_ne_CD : k4eIncC ≠ k4eIncD := by decide

private lemma k4eAcy_ne_AB : k4eAcyA ≠ k4eAcyB := by decide
private lemma k4eAcy_ne_AC : k4eAcyA ≠ k4eAcyC := by decide
private lemma k4eAcy_ne_AD : k4eAcyA ≠ k4eAcyD := by decide
private lemma k4eAcy_ne_BC : k4eAcyB ≠ k4eAcyC := by decide
private lemma k4eAcy_ne_BD : k4eAcyB ≠ k4eAcyD := by decide
private lemma k4eAcy_ne_CD : k4eAcyC ≠ k4eAcyD := by decide

private lemma k4eInc_mem_cases {U : Finset (Fin 5)} (hU : U ∈ k4eIncM) :
    U = k4eIncA ∨ U = k4eIncB ∨ U = k4eIncC ∨ U = k4eIncD := by
  simpa only [k4eIncM, Finset.mem_insert, Finset.mem_singleton] using hU

private lemma k4eAcy_mem_cases {U : Finset (Fin 6)} (hU : U ∈ k4eAcyM) :
    U = k4eAcyA ∨ U = k4eAcyB ∨ U = k4eAcyC ∨ U = k4eAcyD := by
  simpa only [k4eAcyM, Finset.mem_insert, Finset.mem_singleton] using hU

theorem k4MinusE_intersectionGraph_iso
    (O₁ : Fin 5 → Type) (O₂ : Fin 6 → Type)
    [∀ x, Fintype (O₁ x)] [∀ x, DecidableEq (O₁ x)]
    [∀ x, Fintype (O₂ x)] [∀ x, DecidableEq (O₂ x)] :
    Nonempty (intersectionGraph (k4MinusEIncompleteScenario O₁) ≃g
              intersectionGraph (k4MinusEAcyclicScenario O₂)) := by
  classical
  have h1A : k4eIncA ∈ k4eIncM := by decide
  have h1B : k4eIncB ∈ k4eIncM := by decide
  have h1C : k4eIncC ∈ k4eIncM := by decide
  have h1D : k4eIncD ∈ k4eIncM := by decide
  have h2A : k4eAcyA ∈ k4eAcyM := by decide
  have h2B : k4eAcyB ∈ k4eAcyM := by decide
  have h2C : k4eAcyC ∈ k4eAcyM := by decide
  have h2D : k4eAcyD ∈ k4eAcyM := by decide
  let a1 : Ctx (k4MinusEIncompleteScenario O₁) := ⟨k4eIncA, h1A⟩
  let b1 : Ctx (k4MinusEIncompleteScenario O₁) := ⟨k4eIncB, h1B⟩
  let c1 : Ctx (k4MinusEIncompleteScenario O₁) := ⟨k4eIncC, h1C⟩
  let d1 : Ctx (k4MinusEIncompleteScenario O₁) := ⟨k4eIncD, h1D⟩
  let a2 : Ctx (k4MinusEAcyclicScenario O₂) := ⟨k4eAcyA, h2A⟩
  let b2 : Ctx (k4MinusEAcyclicScenario O₂) := ⟨k4eAcyB, h2B⟩
  let c2 : Ctx (k4MinusEAcyclicScenario O₂) := ⟨k4eAcyC, h2C⟩
  let d2 : Ctx (k4MinusEAcyclicScenario O₂) := ⟨k4eAcyD, h2D⟩
  let toF : Ctx (k4MinusEIncompleteScenario O₁) → Ctx (k4MinusEAcyclicScenario O₂) := fun x =>
    if x = a1 then a2
    else if x = b1 then b2
    else if x = c1 then c2
    else d2
  let invF : Ctx (k4MinusEAcyclicScenario O₂) → Ctx (k4MinusEIncompleteScenario O₁) := fun y =>
    if y = a2 then a1
    else if y = b2 then b1
    else if y = c2 then c1
    else d1
  have hmem1 : ∀ x : Ctx (k4MinusEIncompleteScenario O₁),
      x = a1 ∨ x = b1 ∨ x = c1 ∨ x = d1 := by
    rintro ⟨U, hU⟩
    rcases k4eInc_mem_cases hU with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hmem2 : ∀ y : Ctx (k4MinusEAcyclicScenario O₂),
      y = a2 ∨ y = b2 ∨ y = c2 ∨ y = d2 := by
    rintro ⟨U, hU⟩
    rcases k4eAcy_mem_cases hU with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have h1ab : a1 ≠ b1 := fun h => k4eInc_ne_AB (congrArg Subtype.val h)
  have h1ac : a1 ≠ c1 := fun h => k4eInc_ne_AC (congrArg Subtype.val h)
  have h1ad : a1 ≠ d1 := fun h => k4eInc_ne_AD (congrArg Subtype.val h)
  have h1bc : b1 ≠ c1 := fun h => k4eInc_ne_BC (congrArg Subtype.val h)
  have h1bd : b1 ≠ d1 := fun h => k4eInc_ne_BD (congrArg Subtype.val h)
  have h1cd : c1 ≠ d1 := fun h => k4eInc_ne_CD (congrArg Subtype.val h)
  have h2ab : a2 ≠ b2 := fun h => k4eAcy_ne_AB (congrArg Subtype.val h)
  have h2ac : a2 ≠ c2 := fun h => k4eAcy_ne_AC (congrArg Subtype.val h)
  have h2ad : a2 ≠ d2 := fun h => k4eAcy_ne_AD (congrArg Subtype.val h)
  have h2bc : b2 ≠ c2 := fun h => k4eAcy_ne_BC (congrArg Subtype.val h)
  have h2bd : b2 ≠ d2 := fun h => k4eAcy_ne_BD (congrArg Subtype.val h)
  have h2cd : c2 ≠ d2 := fun h => k4eAcy_ne_CD (congrArg Subtype.val h)
  have htoA : toF a1 = a2 := by simp [toF]
  have htoB : toF b1 = b2 := by simp [toF, h1ab.symm]
  have htoC : toF c1 = c2 := by simp [toF, h1ac.symm, h1bc.symm]
  have htoD : toF d1 = d2 := by simp [toF, h1ad.symm, h1bd.symm, h1cd.symm]
  have hinvA : invF a2 = a1 := by simp [invF]
  have hinvB : invF b2 = b1 := by simp [invF, h2ab.symm]
  have hinvC : invF c2 = c1 := by simp [invF, h2ac.symm, h2bc.symm]
  have hinvD : invF d2 = d1 := by simp [invF, h2ad.symm, h2bd.symm, h2cd.symm]
  have i1_ab : (k4eIncA ∩ k4eIncB).Nonempty := by decide
  have i1_ac : (k4eIncA ∩ k4eIncC).Nonempty := by decide
  have i1_bc : (k4eIncB ∩ k4eIncC).Nonempty := by decide
  have i1_bd : (k4eIncB ∩ k4eIncD).Nonempty := by decide
  have i1_cd : (k4eIncC ∩ k4eIncD).Nonempty := by decide
  have i1_ad : ¬ (k4eIncA ∩ k4eIncD).Nonempty := by decide
  have i2_ab : (k4eAcyA ∩ k4eAcyB).Nonempty := by decide
  have i2_ac : (k4eAcyA ∩ k4eAcyC).Nonempty := by decide
  have i2_bc : (k4eAcyB ∩ k4eAcyC).Nonempty := by decide
  have i2_bd : (k4eAcyB ∩ k4eAcyD).Nonempty := by decide
  have i2_cd : (k4eAcyC ∩ k4eAcyD).Nonempty := by decide
  have i2_ad : ¬ (k4eAcyA ∩ k4eAcyD).Nonempty := by decide
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := by
      intro x
      rcases hmem1 x with rfl | rfl | rfl | rfl
      · rw [htoA, hinvA]
      · rw [htoB, hinvB]
      · rw [htoC, hinvC]
      · rw [htoD, hinvD]
    right_inv := by
      intro y
      rcases hmem2 y with rfl | rfl | rfl | rfl
      · rw [hinvA, htoA]
      · rw [hinvB, htoB]
      · rw [hinvC, htoC]
      · rw [hinvD, htoD]
    map_rel_iff' := by
      intro x y
      rcases hmem1 x with rfl | rfl | rfl | rfl <;>
      rcases hmem1 y with rfl | rfl | rfl | rfl
      · change (intersectionGraph _).Adj (toF a1) (toF a1) ↔ (intersectionGraph _).Adj a1 a1
        rw [htoA]; exact iff_of_false (fun h => h.1 rfl) (fun h => h.1 rfl)
      · change (intersectionGraph _).Adj (toF a1) (toF b1) ↔ (intersectionGraph _).Adj a1 b1
        rw [htoA, htoB]; exact iff_of_true ⟨h2ab, i2_ab⟩ ⟨h1ab, i1_ab⟩
      · change (intersectionGraph _).Adj (toF a1) (toF c1) ↔ (intersectionGraph _).Adj a1 c1
        rw [htoA, htoC]; exact iff_of_true ⟨h2ac, i2_ac⟩ ⟨h1ac, i1_ac⟩
      · change (intersectionGraph _).Adj (toF a1) (toF d1) ↔ (intersectionGraph _).Adj a1 d1
        rw [htoA, htoD]; exact iff_of_false (fun h => i2_ad h.2) (fun h => i1_ad h.2)
      · change (intersectionGraph _).Adj (toF b1) (toF a1) ↔ (intersectionGraph _).Adj b1 a1
        rw [htoB, htoA]; exact iff_of_true ⟨h2ab.symm, by rw [Finset.inter_comm]; exact i2_ab⟩
          ⟨h1ab.symm, by rw [Finset.inter_comm]; exact i1_ab⟩
      · change (intersectionGraph _).Adj (toF b1) (toF b1) ↔ (intersectionGraph _).Adj b1 b1
        rw [htoB]; exact iff_of_false (fun h => h.1 rfl) (fun h => h.1 rfl)
      · change (intersectionGraph _).Adj (toF b1) (toF c1) ↔ (intersectionGraph _).Adj b1 c1
        rw [htoB, htoC]; exact iff_of_true ⟨h2bc, i2_bc⟩ ⟨h1bc, i1_bc⟩
      · change (intersectionGraph _).Adj (toF b1) (toF d1) ↔ (intersectionGraph _).Adj b1 d1
        rw [htoB, htoD]; exact iff_of_true ⟨h2bd, i2_bd⟩ ⟨h1bd, i1_bd⟩
      · change (intersectionGraph _).Adj (toF c1) (toF a1) ↔ (intersectionGraph _).Adj c1 a1
        rw [htoC, htoA]; exact iff_of_true ⟨h2ac.symm, by rw [Finset.inter_comm]; exact i2_ac⟩
          ⟨h1ac.symm, by rw [Finset.inter_comm]; exact i1_ac⟩
      · change (intersectionGraph _).Adj (toF c1) (toF b1) ↔ (intersectionGraph _).Adj c1 b1
        rw [htoC, htoB]; exact iff_of_true ⟨h2bc.symm, by rw [Finset.inter_comm]; exact i2_bc⟩
          ⟨h1bc.symm, by rw [Finset.inter_comm]; exact i1_bc⟩
      · change (intersectionGraph _).Adj (toF c1) (toF c1) ↔ (intersectionGraph _).Adj c1 c1
        rw [htoC]; exact iff_of_false (fun h => h.1 rfl) (fun h => h.1 rfl)
      · change (intersectionGraph _).Adj (toF c1) (toF d1) ↔ (intersectionGraph _).Adj c1 d1
        rw [htoC, htoD]; exact iff_of_true ⟨h2cd, i2_cd⟩ ⟨h1cd, i1_cd⟩
      · change (intersectionGraph _).Adj (toF d1) (toF a1) ↔ (intersectionGraph _).Adj d1 a1
        rw [htoD, htoA]; exact iff_of_false (fun h => i2_ad (by rw [Finset.inter_comm]; exact h.2))
          (fun h => i1_ad (by rw [Finset.inter_comm]; exact h.2))
      · change (intersectionGraph _).Adj (toF d1) (toF b1) ↔ (intersectionGraph _).Adj d1 b1
        rw [htoD, htoB]; exact iff_of_true ⟨h2bd.symm, by rw [Finset.inter_comm]; exact i2_bd⟩
          ⟨h1bd.symm, by rw [Finset.inter_comm]; exact i1_bd⟩
      · change (intersectionGraph _).Adj (toF d1) (toF c1) ↔ (intersectionGraph _).Adj d1 c1
        rw [htoD, htoC]; exact iff_of_true ⟨h2cd.symm, by rw [Finset.inter_comm]; exact i2_cd⟩
          ⟨h1cd.symm, by rw [Finset.inter_comm]; exact i1_cd⟩
      · change (intersectionGraph _).Adj (toF d1) (toF d1) ↔ (intersectionGraph _).Adj d1 d1
        rw [htoD]; exact iff_of_false (fun h => h.1 rfl) (fun h => h.1 rfl)
  }⟩

/-! ### Section 2: Universal depth-0 completeness of `k4MinusEAcyclicScenario` -/

private lemma k4eAcy_inter_AB {x : Fin 6} (hx : x ∈ k4eAcyA ∩ k4eAcyB) : x = 0 := by
  revert x hx; decide
private lemma k4eAcy_inter_AC {x : Fin 6} (hx : x ∈ k4eAcyA ∩ k4eAcyC) : x = 0 := by
  revert x hx; decide
private lemma k4eAcy_inter_AD {x : Fin 6} (hx : x ∈ k4eAcyA ∩ k4eAcyD) : False := by
  revert x hx; decide
private lemma k4eAcy_inter_BC {x : Fin 6} (hx : x ∈ k4eAcyB ∩ k4eAcyC) : x = 0 ∨ x = 1 := by
  revert x hx; decide
private lemma k4eAcy_inter_BD {x : Fin 6} (hx : x ∈ k4eAcyB ∩ k4eAcyD) : x = 1 := by
  revert x hx; decide
private lemma k4eAcy_inter_CD {x : Fin 6} (hx : x ∈ k4eAcyC ∩ k4eAcyD) : x = 1 := by
  revert x hx; decide

theorem k4MinusEAcyclic_extends
    (O : Fin 6 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
    (em : EmpiricalModel (k4MinusEAcyclicScenario O))
    (C₀ : Ctx (k4MinusEAcyclicScenario O))
    (s₀ : Section (k4MinusEAcyclicScenario O) C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) :
    ∃ f, IsCompatibleFamily (k4MinusEAcyclicScenario O) em f ∧ f C₀ = s₀ := by
  classical
  have hA : k4eAcyA ∈ (k4MinusEAcyclicScenario O).M := show k4eAcyA ∈ k4eAcyM by decide
  have hB : k4eAcyB ∈ (k4MinusEAcyclicScenario O).M := show k4eAcyB ∈ k4eAcyM by decide
  have hC : k4eAcyC ∈ (k4MinusEAcyclicScenario O).M := show k4eAcyC ∈ k4eAcyM by decide
  have hD : k4eAcyD ∈ (k4MinusEAcyclicScenario O).M := show k4eAcyD ∈ k4eAcyM by decide
  let cA : Ctx (k4MinusEAcyclicScenario O) := ⟨k4eAcyA, hA⟩
  let cB : Ctx (k4MinusEAcyclicScenario O) := ⟨k4eAcyB, hB⟩
  let cC : Ctx (k4MinusEAcyclicScenario O) := ⟨k4eAcyC, hC⟩
  let cD : Ctx (k4MinusEAcyclicScenario O) := ⟨k4eAcyD, hD⟩
  have hcases : ∀ C : Ctx (k4MinusEAcyclicScenario O), C = cA ∨ C = cB ∨ C = cC ∨ C = cD := by
    rintro ⟨U, hU⟩
    rcases k4eAcy_mem_cases hU with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have h0A : (0 : Fin 6) ∈ k4eAcyA := by decide
  have h0B : (0 : Fin 6) ∈ k4eAcyB := by decide
  have h0C : (0 : Fin 6) ∈ k4eAcyC := by decide
  have h1B : (1 : Fin 6) ∈ k4eAcyB := by decide
  have h1C : (1 : Fin 6) ∈ k4eAcyC := by decide
  have h1D : (1 : Fin 6) ∈ k4eAcyD := by decide
  have mkFam : ∀ (sA : Section (k4MinusEAcyclicScenario O) k4eAcyA) (hsA : sA ∈ em.S k4eAcyA)
      (sB : Section (k4MinusEAcyclicScenario O) k4eAcyB) (hsB : sB ∈ em.S k4eAcyB)
      (sC : Section (k4MinusEAcyclicScenario O) k4eAcyC) (hsC : sC ∈ em.S k4eAcyC)
      (sD : Section (k4MinusEAcyclicScenario O) k4eAcyD) (hsD : sD ∈ em.S k4eAcyD),
      sA ⟨(0 : Fin 6), h0A⟩ = sB ⟨(0 : Fin 6), h0B⟩ →
      sC ⟨(0 : Fin 6), h0C⟩ = sB ⟨(0 : Fin 6), h0B⟩ →
      sC ⟨(1 : Fin 6), h1C⟩ = sB ⟨(1 : Fin 6), h1B⟩ →
      sD ⟨(1 : Fin 6), h1D⟩ = sB ⟨(1 : Fin 6), h1B⟩ →
      ∃ f, IsCompatibleFamily (k4MinusEAcyclicScenario O) em f ∧
        f cA = sA ∧ f cB = sB ∧ f cC = sC ∧ f cD = sD := by
    intro sA hsA sB hsB sC hsC sD hsD hAB0 hCB0 hCB1 hDB1
    let f : (C : Ctx (k4MinusEAcyclicScenario O)) → Section (k4MinusEAcyclicScenario O) C.1 := fun C =>
      if h1 : C = cA then h1 ▸ sA
      else if h2 : C = cB then h2 ▸ sB
      else if h3 : C = cC then h3 ▸ sC
      else if h4 : C = cD then h4 ▸ sD
      else Classical.choose (em.nonempty_ctx C.1 C.2)
    have hBA : cB ≠ cA := fun h => k4eAcy_ne_AB.symm (congrArg Subtype.val h)
    have hCA : cC ≠ cA := fun h => k4eAcy_ne_AC.symm (congrArg Subtype.val h)
    have hCB : cC ≠ cB := fun h => k4eAcy_ne_BC.symm (congrArg Subtype.val h)
    have hDA : cD ≠ cA := fun h => k4eAcy_ne_AD.symm (congrArg Subtype.val h)
    have hDB : cD ≠ cB := fun h => k4eAcy_ne_BD.symm (congrArg Subtype.val h)
    have hDC : cD ≠ cC := fun h => k4eAcy_ne_CD.symm (congrArg Subtype.val h)
    have hfA : f cA = sA := by simp [f]
    have hfB : f cB = sB := by simp [f, hBA]
    have hfC : f cC = sC := by simp [f, hCA, hCB]
    have hfD : f cD = sD := by simp [f, hDA, hDB, hDC]
    refine ⟨f, ⟨?_, ?_⟩, hfA, hfB, hfC, hfD⟩
    · intro C
      rcases hcases C with rfl | rfl | rfl | rfl
      · rwa [hfA]
      · rwa [hfB]
      · rwa [hfC]
      · rwa [hfD]
    · intro C₁ C₂
      rcases hcases C₁ with rfl | rfl | rfl | rfl <;>
      rcases hcases C₂ with rfl | rfl | rfl | rfl
      · rfl
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfA, hfB]
        rcases k4eAcy_inter_AB hx with rfl; exact hAB0
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfA, hfC]
        rcases k4eAcy_inter_AC hx with rfl; exact hAB0.trans hCB0.symm
      · funext ⟨x, hx⟩; exact False.elim (k4eAcy_inter_AD hx)
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfB, hfA]
        rcases k4eAcy_inter_AB (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl
        exact hAB0.symm
      · rfl
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfB, hfC]
        rcases k4eAcy_inter_BC hx with rfl | rfl
        · exact hCB0.symm
        · exact hCB1.symm
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfB, hfD]
        rcases k4eAcy_inter_BD hx with rfl; exact hDB1.symm
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfC, hfA]
        rcases k4eAcy_inter_AC (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl
        exact hCB0.trans hAB0.symm
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfC, hfB]
        rcases k4eAcy_inter_BC (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl | rfl
        · exact hCB0
        · exact hCB1
      · rfl
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfC, hfD]
        rcases k4eAcy_inter_CD hx with rfl; exact hCB1.trans hDB1.symm
      · funext ⟨x, hx⟩
        exact False.elim (k4eAcy_inter_AD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩))
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfD, hfB]
        rcases k4eAcy_inter_BD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl
        exact hDB1
      · funext ⟨x, hx⟩; dsimp only [restrictSec]; rw [hfD, hfC]
        rcases k4eAcy_inter_CD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl
        exact hDB1.trans hCB1.symm
      · rfl
  have extFromB : ∀ (sB : Section (k4MinusEAcyclicScenario O) k4eAcyB) (hsB : sB ∈ em.S k4eAcyB),
      (∃ sA ∈ em.S k4eAcyA, sA ⟨(0 : Fin 6), h0A⟩ = sB ⟨(0 : Fin 6), h0B⟩) ∧
      (∃ sC ∈ em.S k4eAcyC, sC ⟨(0 : Fin 6), h0C⟩ = sB ⟨(0 : Fin 6), h0B⟩ ∧
        sC ⟨(1 : Fin 6), h1C⟩ = sB ⟨(1 : Fin 6), h1B⟩) ∧
      (∃ sD ∈ em.S k4eAcyD, sD ⟨(1 : Fin 6), h1D⟩ = sB ⟨(1 : Fin 6), h1B⟩) := by
    intro sB hsB
    have h0subB : ({0} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    have h0subA : ({0} : Finset (Fin 6)) ⊆ k4eAcyA := by decide
    have h01subB : ({0, 1} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    have h01subC : ({0, 1} : Finset (Fin 6)) ⊆ k4eAcyC := by decide
    have h1subB : ({1} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    have h1subD : ({1} : Finset (Fin 6)) ⊆ k4eAcyD := by decide
    obtain ⟨sA, hsA, hresA⟩ := em.flasque k4eAcyA hA h0subA (Finset.Subset.refl _)
      (restrictSec h0subB sB) (em.presheaf h0subB sB hsB)
    obtain ⟨sC, hsC, hresC⟩ := em.flasque k4eAcyC hC h01subC (Finset.Subset.refl _)
      (restrictSec h01subB sB) (em.presheaf h01subB sB hsB)
    obtain ⟨sD, hsD, hresD⟩ := em.flasque k4eAcyD hD h1subD (Finset.Subset.refl _)
      (restrictSec h1subB sB) (em.presheaf h1subB sB hsB)
    refine ⟨⟨sA, hsA, congrFun hresA ⟨(0 : Fin 6), Finset.mem_singleton_self _⟩⟩,
      ⟨sC, hsC, congrFun hresC ⟨(0 : Fin 6), Finset.mem_insert_self _ _⟩,
        congrFun hresC ⟨(1 : Fin 6), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩,
      ⟨sD, hsD, congrFun hresD ⟨(1 : Fin 6), Finset.mem_singleton_self _⟩⟩⟩
  rcases hcases C₀ with rfl | rfl | rfl | rfl
  · have h0subA : ({0} : Finset (Fin 6)) ⊆ k4eAcyA := by decide
    have h0subB : ({0} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    obtain ⟨sB, hsB, hresB⟩ := em.flasque k4eAcyB hB h0subB (Finset.Subset.refl _)
      (restrictSec h0subA s₀) (em.presheaf h0subA s₀ hs₀)
    obtain ⟨_, ⟨sC, hsC, hC0, hC1⟩, ⟨sD, hsD, hD1⟩⟩ := extFromB sB hsB
    obtain ⟨f, hf, hfA, _, _, _⟩ := mkFam s₀ hs₀ sB hsB sC hsC sD hsD
      (congrFun hresB ⟨(0 : Fin 6), Finset.mem_singleton_self _⟩).symm hC0 hC1 hD1
    exact ⟨f, hf, hfA⟩
  · obtain ⟨⟨sA, hsA, hA0⟩, ⟨sC, hsC, hC0, hC1⟩, ⟨sD, hsD, hD1⟩⟩ := extFromB s₀ hs₀
    obtain ⟨f, hf, _, hfB, _, _⟩ := mkFam sA hsA s₀ hs₀ sC hsC sD hsD hA0 hC0 hC1 hD1
    exact ⟨f, hf, hfB⟩
  · have h01subC : ({0, 1} : Finset (Fin 6)) ⊆ k4eAcyC := by decide
    have h01subB : ({0, 1} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    obtain ⟨sB, hsB, hresB⟩ := em.flasque k4eAcyB hB h01subB (Finset.Subset.refl _)
      (restrictSec h01subC s₀) (em.presheaf h01subC s₀ hs₀)
    obtain ⟨⟨sA, hsA, hA0⟩, _, ⟨sD, hsD, hD1⟩⟩ := extFromB sB hsB
    obtain ⟨f, hf, _, _, hfC, _⟩ := mkFam sA hsA sB hsB s₀ hs₀ sD hsD hA0
      (congrFun hresB ⟨(0 : Fin 6), Finset.mem_insert_self _ _⟩).symm
      (congrFun hresB ⟨(1 : Fin 6), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).symm hD1
    exact ⟨f, hf, hfC⟩
  · have h1subD : ({1} : Finset (Fin 6)) ⊆ k4eAcyD := by decide
    have h1subB : ({1} : Finset (Fin 6)) ⊆ k4eAcyB := by decide
    obtain ⟨sB, hsB, hresB⟩ := em.flasque k4eAcyB hB h1subB (Finset.Subset.refl _)
      (restrictSec h1subD s₀) (em.presheaf h1subD s₀ hs₀)
    obtain ⟨⟨sA, hsA, hA0⟩, ⟨sC, hsC, hC0, hC1⟩, _⟩ := extFromB sB hsB
    obtain ⟨f, hf, _, _, _, hfD⟩ := mkFam sA hsA sB hsB sC hsC s₀ hs₀ hA0 hC0 hC1
      (congrFun hresB ⟨(1 : Fin 6), Finset.mem_singleton_self _⟩).symm
    exact ⟨f, hf, hfD⟩

theorem k4MinusEAcyclic_complete_zero
    (O : Fin 6 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
    (em : EmpiricalModel (k4MinusEAcyclicScenario O))
    (R : Type) [CommRing R] [Nontrivial R] :
    (∀ (C₀ : Ctx (k4MinusEAcyclicScenario O))
       (s₀ : Section (k4MinusEAcyclicScenario O) C₀.1),
       s₀ ∈ em.S C₀.1 →
       (IsLC (k4MinusEAcyclicScenario O) em C₀ s₀ ↔
         IsCLCk R 0 (k4MinusEAcyclicScenario O) em C₀ s₀)) ∧
    (IsSC (k4MinusEAcyclicScenario O) em ↔
      IsCSC R (k4MinusEAcyclicScenario O) em) := by
  constructor
  · intro C₀ s₀ hs₀
    have hnotLC : ¬ IsLC (k4MinusEAcyclicScenario O) em C₀ s₀ :=
      fun h => h (k4MinusEAcyclic_extends O em C₀ s₀ hs₀)
    exact ⟨fun h => False.elim (hnotLC h),
      fun h => False.elim (hnotLC (isCLCk_implies_isLC R 0 h))⟩
  · constructor
    · intro hSC
      obtain ⟨C₀, hC₀⟩ := (k4MinusEAcyclicScenario O).nonempty_cover
      obtain ⟨s₀, hs₀⟩ := em.nonempty_ctx C₀ hC₀
      exact False.elim (hSC ⟨C₀, hC₀⟩ s₀ hs₀ (k4MinusEAcyclic_extends O em ⟨C₀, hC₀⟩ s₀ hs₀))
    · intro hCSC
      exact isCSC_iterJoint_implies_isSC R 0 hCSC

/-! ### Section 3: All-depth escape on `k4MinusEIncompleteScenario (fun _ => Fin 3)` -/

private lemma k4eInc_mem0A : (0 : Fin 5) ∈ k4eIncA := by decide
private lemma k4eInc_mem1A : (1 : Fin 5) ∈ k4eIncA := by decide
private lemma k4eInc_mem1B : (1 : Fin 5) ∈ k4eIncB := by decide
private lemma k4eInc_mem2B : (2 : Fin 5) ∈ k4eIncB := by decide
private lemma k4eInc_mem3B : (3 : Fin 5) ∈ k4eIncB := by decide
private lemma k4eInc_mem0C : (0 : Fin 5) ∈ k4eIncC := by decide
private lemma k4eInc_mem2C : (2 : Fin 5) ∈ k4eIncC := by decide
private lemma k4eInc_mem4C : (4 : Fin 5) ∈ k4eIncC := by decide
private lemma k4eInc_mem3D : (3 : Fin 5) ∈ k4eIncD := by decide
private lemma k4eInc_mem4D : (4 : Fin 5) ∈ k4eIncD := by decide
private lemma k4eInc_not3A : (3 : Fin 5) ∉ k4eIncA := by decide
private lemma k4eInc_not4B : (4 : Fin 5) ∉ k4eIncB := by decide
private lemma k4eInc_not3C : (3 : Fin 5) ∉ k4eIncC := by decide
private lemma k4eIncD_cases {x : Fin 5} (hx : x ∈ k4eIncD) : x = 3 ∨ x = 4 := by
  revert x hx; decide
private lemma pair34_eq : ({(3 : Fin 5), (4 : Fin 5)} : Finset (Fin 5)) = {3, 4} := rfl
private lemma pair43_eq : ({(4 : Fin 5), (3 : Fin 5)} : Finset (Fin 5)) = {3, 4} := by decide
private def fin3Succ (a : Fin 3) : Fin 3 := a + 1
private lemma fin3Succ_ne (a : Fin 3) : a ≠ fin3Succ a := by revert a; decide
private lemma fin3Succ_ne' (a : Fin 3) : fin3Succ a ≠ a := by revert a; decide
private def pick3 (a b : Fin 3) (x : Fin 5) : Fin 3 := if x = 3 then a else b
private def pick4 (a b : Fin 3) (x : Fin 5) : Fin 3 := if x = 4 then a else b
private lemma k4eInc_inter_AD {x : Fin 5} (hx : x ∈ k4eIncA ∩ k4eIncD) : False := by
  revert x hx; decide
private lemma k4eInc_inter_BD {x : Fin 5} (hx : x ∈ k4eIncB ∩ k4eIncD) : x = 3 := by
  revert x hx; decide
private lemma k4eInc_inter_CD {x : Fin 5} (hx : x ∈ k4eIncC ∩ k4eIncD) : x = 4 := by
  revert x hx; decide

private def k4eIncPred (U : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X)
    (s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U) : Prop :=
  (∀ x y : {x : (k4MinusEIncompleteScenario (fun _ => Fin 3)).X // x ∈ U},
    ({x.1, y.1} : Finset (Fin 5)) ≠ {3, 4} → s x = s y) ∧
  (∀ (h3 : (3 : Fin 5) ∈ U) (h4 : (4 : Fin 5) ∈ U),
    s ⟨(3 : Fin 5), h3⟩ ≠ s ⟨(4 : Fin 5), h4⟩)

private noncomputable def k4eIncModelS (U : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X) :
    Finset (Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U) := by
  classical
  exact Finset.univ.filter (fun s => k4eIncPred U s)

private lemma mem_k4eIncModelS {U : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X}
    {s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U} :
    s ∈ k4eIncModelS U ↔ k4eIncPred U s := by
  classical
  simp only [k4eIncModelS, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def k4eIncModel :
    EmpiricalModel (k4MinusEIncompleteScenario (fun _ => Fin 3)) where
  S U := k4eIncModelS U
  presheaf := by
    intro U V hUV s hs
    rw [mem_k4eIncModelS] at hs ⊢
    exact ⟨fun x y hne => hs.1 ⟨x.1, hUV x.2⟩ ⟨y.1, hUV y.2⟩ hne,
           fun h3 h4 => hs.2 (hUV h3) (hUV h4)⟩
  nonempty_ctx := by
    intro C hC
    rcases k4eInc_mem_cases hC with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => (0 : Fin 3), mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun h3 _ => False.elim (k4eInc_not3A h3)⟩⟩
    · exact ⟨fun _ => (0 : Fin 3), mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun _ h4 => False.elim (k4eInc_not4B h4)⟩⟩
    · exact ⟨fun _ => (0 : Fin 3), mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun h3 _ => False.elim (k4eInc_not3C h3)⟩⟩
    · refine ⟨fun x => pick3 0 1 x.1,
        mem_k4eIncModelS.mpr ⟨?_, ?_⟩⟩
      · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
        rcases k4eIncD_cases hx with rfl | rfl <;> rcases k4eIncD_cases hy with rfl | rfl
        · rfl
        · exact False.elim (hne pair34_eq)
        · exact False.elim (hne pair43_eq)
        · rfl
      · intro _ _; exact (by decide : (0 : Fin 3) ≠ 1)
  flasque := by
    classical
    intro C hC U V hUV hVC s hs
    rw [mem_k4eIncModelS] at hs
    have ext_const : ∀ (hnotboth : ¬ ((3 : Fin 5) ∈ V ∧ (4 : Fin 5) ∈ V)),
        ∃ t ∈ k4eIncModelS V, restrictSec (sc := k4MinusEIncompleteScenario (fun _ => Fin 3)) hUV t = s := by
      intro hnotboth
      by_cases hUne : U.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hUne
        refine ⟨fun _ => s ⟨x₀, hx₀⟩, mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl,
          fun h3 h4 => False.elim (hnotboth ⟨h3, h4⟩)⟩, ?_⟩
        funext ⟨x, hx⟩
        apply hs.1 ⟨x₀, hx₀⟩ ⟨x, hx⟩
        intro heq
        have h3 : (3 : Fin 5) ∈ ({x₀, x} : Finset (Fin 5)) := heq ▸ by decide
        have h4 : (4 : Fin 5) ∈ ({x₀, x} : Finset (Fin 5)) := heq ▸ by decide
        have h3V : (3 : Fin 5) ∈ V := by
          rcases Finset.mem_insert.mp h3 with h | h
          · exact hUV (h.symm ▸ hx₀)
          · exact hUV ((Finset.mem_singleton.mp h).symm ▸ hx)
        have h4V : (4 : Fin 5) ∈ V := by
          rcases Finset.mem_insert.mp h4 with h | h
          · exact hUV (h.symm ▸ hx₀)
          · exact hUV ((Finset.mem_singleton.mp h).symm ▸ hx)
        exact hnotboth ⟨h3V, h4V⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne; subst hUne
        refine ⟨fun _ => (0 : Fin 3), mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl,
          fun h3 h4 => False.elim (hnotboth ⟨h3, h4⟩)⟩, ?_⟩
        funext ⟨x, hx⟩; exact False.elim (Finset.notMem_empty x hx)
    rcases k4eInc_mem_cases hC with rfl | rfl | rfl | rfl
    · exact ext_const (fun ⟨h3, _⟩ => k4eInc_not3A (hVC h3))
    · exact ext_const (fun ⟨_, h4⟩ => k4eInc_not4B (hVC h4))
    · exact ext_const (fun ⟨h3, _⟩ => k4eInc_not3C (hVC h3))
    · by_cases h3U : (3 : Fin 5) ∈ U <;> by_cases h4U : (4 : Fin 5) ∈ U
      · have hUVeq : U = V := Finset.Subset.antisymm hUV (fun x hx => by
          rcases k4eIncD_cases (hVC hx) with rfl | rfl <;> assumption)
        subst hUVeq
        exact ⟨s, mem_k4eIncModelS.mpr hs, rfl⟩
      · refine ⟨fun x => pick3 (s ⟨(3 : Fin 5), h3U⟩) (fin3Succ (s ⟨(3 : Fin 5), h3U⟩)) x.1,
          mem_k4eIncModelS.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          rcases k4eIncD_cases (hVC hx) with rfl | rfl <;> rcases k4eIncD_cases (hVC hy) with rfl | rfl
          · rfl
          · exact False.elim (hne pair34_eq)
          · exact False.elim (hne pair43_eq)
          · rfl
        · intro _ _; exact fin3Succ_ne _
        · funext ⟨x, hx⟩
          rcases k4eIncD_cases (hVC (hUV hx)) with rfl | rfl
          · rfl
          · exact False.elim (h4U hx)
      · refine ⟨fun x => pick4 (s ⟨(4 : Fin 5), h4U⟩) (fin3Succ (s ⟨(4 : Fin 5), h4U⟩)) x.1,
          mem_k4eIncModelS.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          rcases k4eIncD_cases (hVC hx) with rfl | rfl <;> rcases k4eIncD_cases (hVC hy) with rfl | rfl
          · rfl
          · exact False.elim (hne pair34_eq)
          · exact False.elim (hne pair43_eq)
          · rfl
        · intro _ _; exact fin3Succ_ne' _
        · funext ⟨x, hx⟩
          rcases k4eIncD_cases (hVC (hUV hx)) with rfl | rfl
          · exact False.elim (h3U hx)
          · rfl
      · refine ⟨fun x => pick3 0 1 x.1,
          mem_k4eIncModelS.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          rcases k4eIncD_cases (hVC hx) with rfl | rfl <;> rcases k4eIncD_cases (hVC hy) with rfl | rfl
          · rfl
          · exact False.elim (hne pair34_eq)
          · exact False.elim (hne pair43_eq)
          · rfl
        · intro _ _; exact (by decide : (0 : Fin 3) ≠ 1)
        · funext ⟨x, hx⟩
          rcases k4eIncD_cases (hVC (hUV hx)) with rfl | rfl
          · exact False.elim (h3U hx)
          · exact False.elim (h4U hx)
  sheaf_global := by
    intro g hg
    have hA : k4eIncPred k4eIncA
        (restrictSec (sc := k4MinusEIncompleteScenario (fun _ => Fin 3)) (Finset.subset_univ k4eIncA) g) :=
      mem_k4eIncModelS.mp (hg k4eIncA (show k4eIncA ∈ k4eIncM by decide))
    have hB : k4eIncPred k4eIncB
        (restrictSec (sc := k4MinusEIncompleteScenario (fun _ => Fin 3)) (Finset.subset_univ k4eIncB) g) :=
      mem_k4eIncModelS.mp (hg k4eIncB (show k4eIncB ∈ k4eIncM by decide))
    have hC : k4eIncPred k4eIncC
        (restrictSec (sc := k4MinusEIncompleteScenario (fun _ => Fin 3)) (Finset.subset_univ k4eIncC) g) :=
      mem_k4eIncModelS.mp (hg k4eIncC (show k4eIncC ∈ k4eIncM by decide))
    have hD : k4eIncPred k4eIncD
        (restrictSec (sc := k4MinusEIncompleteScenario (fun _ => Fin 3)) (Finset.subset_univ k4eIncD) g) :=
      mem_k4eIncModelS.mp (hg k4eIncD (show k4eIncD ∈ k4eIncM by decide))
    have h01 : g ⟨(0 : Fin 5), Finset.mem_univ _⟩ = g ⟨(1 : Fin 5), Finset.mem_univ _⟩ :=
      hA.1 ⟨(0 : Fin 5), k4eInc_mem0A⟩ ⟨(1 : Fin 5), k4eInc_mem1A⟩ (by decide)
    have h13 : g ⟨(1 : Fin 5), Finset.mem_univ _⟩ = g ⟨(3 : Fin 5), Finset.mem_univ _⟩ :=
      hB.1 ⟨(1 : Fin 5), k4eInc_mem1B⟩ ⟨(3 : Fin 5), k4eInc_mem3B⟩ (by decide)
    have h04 : g ⟨(0 : Fin 5), Finset.mem_univ _⟩ = g ⟨(4 : Fin 5), Finset.mem_univ _⟩ :=
      hC.1 ⟨(0 : Fin 5), k4eInc_mem0C⟩ ⟨(4 : Fin 5), k4eInc_mem4C⟩ (by decide)
    have h34 : g ⟨(3 : Fin 5), Finset.mem_univ _⟩ ≠ g ⟨(4 : Fin 5), Finset.mem_univ _⟩ :=
      hD.2 k4eInc_mem3D k4eInc_mem4D
    exact False.elim (h34 ((h01.trans h13).symm.trans h04))

private lemma k4eIncModel_isSC :
    IsSC (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel := by
  intro C₀ s₀ _ ⟨f, hf, _⟩
  let A : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncA, show k4eIncA ∈ k4eIncM by decide⟩
  let B : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncB, show k4eIncB ∈ k4eIncM by decide⟩
  let C : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncC, show k4eIncC ∈ k4eIncM by decide⟩
  let D : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncD, show k4eIncD ∈ k4eIncM by decide⟩
  have hA := mem_k4eIncModelS.mp (hf.1 A)
  have hB := mem_k4eIncModelS.mp (hf.1 B)
  have hC := mem_k4eIncModelS.mp (hf.1 C)
  have hD := mem_k4eIncModelS.mp (hf.1 D)
  have eAB : f A ⟨(1 : Fin 5), k4eInc_mem1A⟩ = f B ⟨(1 : Fin 5), k4eInc_mem1B⟩ :=
    congrFun (hf.2 A B) ⟨(1 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem1A, k4eInc_mem1B⟩⟩
  have eAC : f A ⟨(0 : Fin 5), k4eInc_mem0A⟩ = f C ⟨(0 : Fin 5), k4eInc_mem0C⟩ :=
    congrFun (hf.2 A C) ⟨(0 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem0A, k4eInc_mem0C⟩⟩
  have eBD : f B ⟨(3 : Fin 5), k4eInc_mem3B⟩ = f D ⟨(3 : Fin 5), k4eInc_mem3D⟩ :=
    congrFun (hf.2 B D) ⟨(3 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem3B, k4eInc_mem3D⟩⟩
  have eCD : f C ⟨(4 : Fin 5), k4eInc_mem4C⟩ = f D ⟨(4 : Fin 5), k4eInc_mem4D⟩ :=
    congrFun (hf.2 C D) ⟨(4 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem4C, k4eInc_mem4D⟩⟩
  have h01 : f A ⟨(0 : Fin 5), k4eInc_mem0A⟩ = f A ⟨(1 : Fin 5), k4eInc_mem1A⟩ :=
    hA.1 ⟨(0 : Fin 5), k4eInc_mem0A⟩ ⟨(1 : Fin 5), k4eInc_mem1A⟩ (by decide)
  have h13 : f B ⟨(1 : Fin 5), k4eInc_mem1B⟩ = f B ⟨(3 : Fin 5), k4eInc_mem3B⟩ :=
    hB.1 ⟨(1 : Fin 5), k4eInc_mem1B⟩ ⟨(3 : Fin 5), k4eInc_mem3B⟩ (by decide)
  have h04 : f C ⟨(0 : Fin 5), k4eInc_mem0C⟩ = f C ⟨(4 : Fin 5), k4eInc_mem4C⟩ :=
    hC.1 ⟨(0 : Fin 5), k4eInc_mem0C⟩ ⟨(4 : Fin 5), k4eInc_mem4C⟩ (by decide)
  have h34 : f D ⟨(3 : Fin 5), k4eInc_mem3D⟩ ≠ f D ⟨(4 : Fin 5), k4eInc_mem4D⟩ :=
    hD.2 k4eInc_mem3D k4eInc_mem4D
  exact h34 (eBD.symm.trans (h13.symm.trans (eAB.symm.trans (h01.symm.trans (eAC.trans (h04.trans eCD))))))

theorem k4MinusEIncomplete_all_depth_escape :
    ∃ (em : EmpiricalModel (k4MinusEIncompleteScenario (fun _ => Fin 3)))
      (C₀ : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)))
      (s₀ : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) C₀.1),
      s₀ ∈ em.S C₀.1 ∧
      IsSC (k4MinusEIncompleteScenario (fun _ => Fin 3)) em ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ),
        ¬ IsCLCk R k (k4MinusEIncompleteScenario (fun _ => Fin 3)) em C₀ s₀ ∧
        ¬ IsCSC R (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).1
                  (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).2 := by
  classical
  let A : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncA, show k4eIncA ∈ k4eIncM by decide⟩
  let B : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncB, show k4eIncB ∈ k4eIncM by decide⟩
  let C : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncC, show k4eIncC ∈ k4eIncM by decide⟩
  let D : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) := ⟨k4eIncD, show k4eIncD ∈ k4eIncM by decide⟩
  let sA0 : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncA := fun _ => (0 : Fin 3)
  let sB0 : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncB := fun _ => (0 : Fin 3)
  let sC0 : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncC := fun _ => (0 : Fin 3)
  have hsA0 : sA0 ∈ k4eIncModel.S k4eIncA :=
    mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun h3 _ => False.elim (k4eInc_not3A h3)⟩
  have hsB0 : sB0 ∈ k4eIncModel.S k4eIncB :=
    mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun _ h4 => False.elim (k4eInc_not4B h4)⟩
  have hsC0 : sC0 ∈ k4eIncModel.S k4eIncC :=
    mem_k4eIncModelS.mpr ⟨fun _ _ _ => rfl, fun h3 _ => False.elim (k4eInc_not3C h3)⟩
  let mkD : Fin 3 → Fin 3 → Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) D.1 :=
    fun a b x => pick3 a b x.1
  have hmkD_mem : ∀ a b : Fin 3, a ≠ b → mkD a b ∈ k4eIncModel.S D.1 := by
    intro a b hab
    apply mem_k4eIncModelS.mpr
    refine ⟨?_, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
      rcases k4eIncD_cases hx with rfl | rfl <;> rcases k4eIncD_cases hy with rfl | rfl
      · rfl
      · exact False.elim (hne pair34_eq)
      · exact False.elim (hne pair43_eq)
      · rfl
    · intro _ _
      exact hab
  have hD01 : mkD 0 1 ∈ k4eIncModel.S D.1 := hmkD_mem 0 1 (by decide)
  have hD20 : mkD 2 0 ∈ k4eIncModel.S D.1 := hmkD_mem 2 0 (by decide)
  have hD21 : mkD 2 1 ∈ k4eIncModel.S D.1 := hmkD_mem 2 1 (by decide)
  refine ⟨k4eIncModel, A, sA0, hsA0, k4eIncModel_isSC, ?_⟩
  intro R _ _
  let F₀ : CechC0 R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel := fun X =>
    if h1 : X = A then h1 ▸ basis R ⟨sA0, hsA0⟩
    else if h2 : X = B then h2 ▸ basis R ⟨sB0, hsB0⟩
    else if h3 : X = C then h3 ▸ basis R ⟨sC0, hsC0⟩
    else if h4 : X = D then
      h4 ▸ (basis R ⟨mkD 0 1, hD01⟩ + basis R ⟨mkD 2 0, hD20⟩ - basis R ⟨mkD 2 1, hD21⟩)
    else 0
  have hBA : B ≠ A := fun h => k4eInc_ne_AB.symm (congrArg Subtype.val h)
  have hCA : C ≠ A := fun h => k4eInc_ne_AC.symm (congrArg Subtype.val h)
  have hCB : C ≠ B := fun h => k4eInc_ne_BC.symm (congrArg Subtype.val h)
  have hDA : D ≠ A := fun h => k4eInc_ne_AD.symm (congrArg Subtype.val h)
  have hDB : D ≠ B := fun h => k4eInc_ne_BD.symm (congrArg Subtype.val h)
  have hDC : D ≠ C := fun h => k4eInc_ne_CD.symm (congrArg Subtype.val h)
  have hFA : F₀ A = basis R ⟨sA0, hsA0⟩ := by simp [F₀]
  have hFB : F₀ B = basis R ⟨sB0, hsB0⟩ := by simp [F₀, hBA]
  have hFC : F₀ C = basis R ⟨sC0, hsC0⟩ := by simp [F₀, hCA, hCB]
  have hFD : F₀ D = basis R ⟨mkD 0 1, hD01⟩ + basis R ⟨mkD 2 0, hD20⟩ - basis R ⟨mkD 2 1, hD21⟩ := by
    simp [F₀, hDA, hDB, hDC]
  have hcases : ∀ X : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)), X = A ∨ X = B ∨ X = C ∨ X = D := by
    rintro ⟨U, hU⟩
    rcases k4eInc_mem_cases hU with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hF₀ker : delta0 R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel F₀ = 0 := by
    apply LinearMap.mem_ker.mp
    rw [mem_ker_delta0_iff]
    intro X Y _
    have res_eq : ∀ {U V W : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X}
        (h1 : W ⊆ U) (h2 : W ⊆ V)
        (s1 : {s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U // s ∈ k4eIncModel.S U})
        (s2 : {s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) V // s ∈ k4eIncModel.S V}),
        restrictSec h1 s1.1 = restrictSec h2 s2.1 →
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h1 (basis R s1) =
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h2 (basis R s2) := by
      intro U V W h1 h2 s1 s2 heq
      rw [resMap_basis, resMap_basis]
      congr 1; exact Subtype.ext heq
    have check_D_res : ∀ {U : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X}
        (h1 : U ∩ D.1 ⊆ U)
        (h2 : U ∩ D.1 ⊆ D.1)
        (sU : {s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U // s ∈ k4eIncModel.S U}),
        (restrictSec h2 (mkD 0 1) = restrictSec h1 sU.1 ∧
         restrictSec h2 (mkD 2 0) = restrictSec h2 (mkD 2 1)) ∨
        (restrictSec h2 (mkD 2 0) = restrictSec h1 sU.1 ∧
         restrictSec h2 (mkD 0 1) = restrictSec h2 (mkD 2 1)) →
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h1 (basis R sU) =
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h2
          (basis R ⟨mkD 0 1, hD01⟩ + basis R ⟨mkD 2 0, hD20⟩ - basis R ⟨mkD 2 1, hD21⟩) := by
      intro U h1 h2 sU hcond
      rw [map_sub, map_add, resMap_basis, resMap_basis, resMap_basis, resMap_basis]
      rcases hcond with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hA' : (⟨restrictSec h2 (mkD 0 1), k4eIncModel.presheaf h2 _ hD01⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h1 sU.1, k4eIncModel.presheaf h1 _ sU.2⟩ :=
          Subtype.ext ha
        have hB' : (⟨restrictSec h2 (mkD 2 0), k4eIncModel.presheaf h2 _ hD20⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h2 (mkD 2 1), k4eIncModel.presheaf h2 _ hD21⟩ :=
          Subtype.ext hb
        rw [hA', hB', add_sub_cancel_right]
      · have hA' : (⟨restrictSec h2 (mkD 2 0), k4eIncModel.presheaf h2 _ hD20⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h1 sU.1, k4eIncModel.presheaf h1 _ sU.2⟩ :=
          Subtype.ext ha
        have hB' : (⟨restrictSec h2 (mkD 0 1), k4eIncModel.presheaf h2 _ hD01⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h2 (mkD 2 1), k4eIncModel.presheaf h2 _ hD21⟩ :=
          Subtype.ext hb
        rw [hA', hB', add_comm, add_sub_cancel_right]
    have check_D_res_sym : ∀ {U : Finset (k4MinusEIncompleteScenario (fun _ => Fin 3)).X}
        (h1 : D.1 ∩ U ⊆ D.1)
        (h2 : D.1 ∩ U ⊆ U)
        (sU : {s : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) U // s ∈ k4eIncModel.S U}),
        (restrictSec h1 (mkD 0 1) = restrictSec h2 sU.1 ∧
         restrictSec h1 (mkD 2 0) = restrictSec h1 (mkD 2 1)) ∨
        (restrictSec h1 (mkD 2 0) = restrictSec h2 sU.1 ∧
         restrictSec h1 (mkD 0 1) = restrictSec h1 (mkD 2 1)) →
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h1
          (basis R ⟨mkD 0 1, hD01⟩ + basis R ⟨mkD 2 0, hD20⟩ - basis R ⟨mkD 2 1, hD21⟩) =
        resMap R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel h2 (basis R sU) := by
      intro U h1 h2 sU hcond
      rw [map_sub, map_add, resMap_basis, resMap_basis, resMap_basis, resMap_basis]
      rcases hcond with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hA' : (⟨restrictSec h1 (mkD 0 1), k4eIncModel.presheaf h1 _ hD01⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h2 sU.1, k4eIncModel.presheaf h2 _ sU.2⟩ :=
          Subtype.ext ha
        have hB' : (⟨restrictSec h1 (mkD 2 0), k4eIncModel.presheaf h1 _ hD20⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h1 (mkD 2 1), k4eIncModel.presheaf h1 _ hD21⟩ :=
          Subtype.ext hb
        rw [hA', hB', add_sub_cancel_right]
      · have hA' : (⟨restrictSec h1 (mkD 2 0), k4eIncModel.presheaf h1 _ hD20⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h2 sU.1, k4eIncModel.presheaf h2 _ sU.2⟩ :=
          Subtype.ext ha
        have hB' : (⟨restrictSec h1 (mkD 0 1), k4eIncModel.presheaf h1 _ hD01⟩ :
              {s // s ∈ k4eIncModel.S _}) = ⟨restrictSec h1 (mkD 2 1), k4eIncModel.presheaf h1 _ hD21⟩ :=
          Subtype.ext hb
        rw [hA', hB', add_comm, add_sub_cancel_right]
    rcases hcases X with rfl | rfl | rfl | rfl <;>
    rcases hcases Y with rfl | rfl | rfl | rfl
    · rw [hFA]
    · rw [hFA, hFB]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFA, hFC]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFA, hFD]
      exact check_D_res _ _ ⟨sA0, hsA0⟩ (Or.inl ⟨by funext ⟨x, hx⟩; exact False.elim (k4eInc_inter_AD hx),
        by funext ⟨x, hx⟩; exact False.elim (k4eInc_inter_AD hx)⟩)
    · rw [hFB, hFA]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFB]
    · rw [hFB, hFC]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFB, hFD]
      exact check_D_res _ _ ⟨sB0, hsB0⟩ (Or.inl ⟨by
        funext ⟨x, hx⟩; rcases k4eInc_inter_BD hx with rfl; rfl, by
        funext ⟨x, hx⟩; rcases k4eInc_inter_BD hx with rfl; rfl⟩)
    · rw [hFC, hFA]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFC, hFB]; exact res_eq _ _ _ _ (by funext ⟨_, _⟩; rfl)
    · rw [hFC]
    · rw [hFC, hFD]
      exact check_D_res _ _ ⟨sC0, hsC0⟩ (Or.inr ⟨by
        funext ⟨x, hx⟩; rcases k4eInc_inter_CD hx with rfl; rfl, by
        funext ⟨x, hx⟩; rcases k4eInc_inter_CD hx with rfl; rfl⟩)
    · rw [hFD, hFA]
      exact check_D_res_sym _ _ ⟨sA0, hsA0⟩ (Or.inl ⟨by
          funext ⟨x, hx⟩; exact False.elim (k4eInc_inter_AD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩)),
        by
          funext ⟨x, hx⟩; exact False.elim (k4eInc_inter_AD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩))⟩)
    · rw [hFD, hFB]
      exact check_D_res_sym _ _ ⟨sB0, hsB0⟩ (Or.inl ⟨by
        funext ⟨x, hx⟩; rcases k4eInc_inter_BD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl; rfl, by
        funext ⟨x, hx⟩; rcases k4eInc_inter_BD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl; rfl⟩)
    · rw [hFD, hFC]
      exact check_D_res_sym _ _ ⟨sC0, hsC0⟩ (Or.inr ⟨by
        funext ⟨x, hx⟩; rcases k4eInc_inter_CD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl; rfl, by
        funext ⟨x, hx⟩; rcases k4eInc_inter_CD (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩) with rfl; rfl⟩)
    · rw [hFD]
  let U : Finset (Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3))) := {A, B, C}
  have hAU : A ∈ U := by simp [U]
  have hBU : B ∈ U := by simp [U]
  have hCU : C ∈ U := by simp [U]
  have hAB : (inducedIntersectionGraph (k4MinusEIncompleteScenario (fun _ => Fin 3)) U).Adj ⟨A, hAU⟩ ⟨B, hBU⟩ :=
    ⟨hBA.symm, ⟨(1 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem1A, k4eInc_mem1B⟩⟩⟩
  have hBC : (inducedIntersectionGraph (k4MinusEIncompleteScenario (fun _ => Fin 3)) U).Adj ⟨B, hBU⟩ ⟨C, hCU⟩ :=
    ⟨hCB.symm, ⟨(2 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem2B, k4eInc_mem2C⟩⟩⟩
  have hCA : (inducedIntersectionGraph (k4MinusEIncompleteScenario (fun _ => Fin 3)) U).Adj ⟨C, hCU⟩ ⟨A, hAU⟩ :=
    ⟨hCA, ⟨(0 : Fin 5), Finset.mem_inter.mpr ⟨k4eInc_mem0C, k4eInc_mem0A⟩⟩⟩
  have hwit : HasDepth0PureNonPathWitness R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel A sA0 hsA0 := by
    refine ⟨F₀, U, hF₀ker, hFA, hAU, ?_, ?_, Or.inr ?_⟩
    · intro X hXU
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hXU
      rcases hXU with rfl | rfl | rfl
      · exact ⟨sA0, hsA0, hFA⟩
      · exact ⟨sB0, hsB0, hFB⟩
      · exact ⟨sC0, hsC0, hFC⟩
    · refine { preconnected := fun ⟨X, hX⟩ ⟨Y, hY⟩ => ?_, nonempty := ⟨⟨A, hAU⟩⟩ }
      have hX' : X = A ∨ X = B ∨ X = C := by simpa [U] using hX
      have hY' : Y = A ∨ Y = B ∨ Y = C := by simpa [U] using hY
      rcases hX' with rfl | rfl | rfl <;> rcases hY' with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hAB
      · exact SimpleGraph.Adj.reachable hCA.symm
      · exact SimpleGraph.Adj.reachable hAB.symm
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hBC
      · exact SimpleGraph.Adj.reachable hCA
      · exact SimpleGraph.Adj.reachable hBC.symm
      · exact SimpleGraph.Reachable.refl _
    · let tri := SimpleGraph.Walk.cons hAB (SimpleGraph.Walk.cons hBC
        (SimpleGraph.Walk.cons hCA SimpleGraph.Walk.nil))
      have hneAB : (⟨A, hAU⟩ : {X : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) // X ∈ U}) ≠ ⟨B, hBU⟩ :=
        fun h => hAB.1 (congrArg Subtype.val h)
      have hneBC : (⟨B, hBU⟩ : {X : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) // X ∈ U}) ≠ ⟨C, hCU⟩ :=
        fun h => hBC.1 (congrArg Subtype.val h)
      have hneCA : (⟨C, hCU⟩ : {X : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)) // X ∈ U}) ≠ ⟨A, hAU⟩ :=
        fun h => hCA.1 (congrArg Subtype.val h)
      have htr : tri.IsTrail := by
        simp [tri, SimpleGraph.Walk.isTrail_def, hneAB, hneBC, hneCA, hneAB.symm, hneCA.symm]
      exact not_acyclic_of_closed_trail tri htr (by simp [tri])
  intro k
  have hnotk := not_isCLCk_all_of_depth0_witness R (k4MinusEIncompleteScenario (fun _ => Fin 3)) k4eIncModel A sA0 hsA0 hwit k
  refine ⟨hnotk, fun hCSC => hnotk (fun P t ht _ => hCSC P t ht)⟩

/-- Part 4 of `CechCohomologyStabilization.statement`. -/
theorem part4_identical_intersection_graph_separation :
    (∀ (O₁ : Fin 5 → Type) (O₂ : Fin 6 → Type)
       [∀ x, Fintype (O₁ x)] [∀ x, DecidableEq (O₁ x)]
       [∀ x, Fintype (O₂ x)] [∀ x, DecidableEq (O₂ x)],
       Nonempty (intersectionGraph (k4MinusEIncompleteScenario O₁) ≃g
                 intersectionGraph (k4MinusEAcyclicScenario O₂))) ∧
    (∀ (O : Fin 6 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
       (em : EmpiricalModel (k4MinusEAcyclicScenario O))
       (R : Type) [CommRing R] [Nontrivial R],
       (∀ (C₀ : Ctx (k4MinusEAcyclicScenario O))
          (s₀ : Section (k4MinusEAcyclicScenario O) C₀.1),
          s₀ ∈ em.S C₀.1 →
          (IsLC (k4MinusEAcyclicScenario O) em C₀ s₀ ↔
            IsCLCk R 0 (k4MinusEAcyclicScenario O) em C₀ s₀)) ∧
       (IsSC (k4MinusEAcyclicScenario O) em ↔
         IsCSC R (k4MinusEAcyclicScenario O) em)) ∧
    (∃ (em : EmpiricalModel (k4MinusEIncompleteScenario (fun _ => Fin 3)))
       (C₀ : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)))
       (s₀ : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) C₀.1),
       s₀ ∈ em.S C₀.1 ∧
       IsSC (k4MinusEIncompleteScenario (fun _ => Fin 3)) em ∧
       ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ),
         ¬ IsCLCk R k (k4MinusEIncompleteScenario (fun _ => Fin 3)) em C₀ s₀ ∧
         ¬ IsCSC R (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).1
                   (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).2) :=
  ⟨k4MinusE_intersectionGraph_iso, k4MinusEAcyclic_complete_zero, k4MinusEIncomplete_all_depth_escape⟩

end CechCohomologyStabilization
