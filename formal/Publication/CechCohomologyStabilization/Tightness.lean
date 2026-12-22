import Publication.CechCohomologyStabilization.Stabilization

namespace CechCohomologyStabilization

open scoped BigOperators

/-!
# Exact Tightness of the `|M| - 1` Stabilization Bound for Every `m ≥ 3` (Part 3)

Proves Part 3 of `CechCohomologyStabilization.statement`: for every `m ≥ 3`, the `m`-cycle
scenario `cycleScenario m hm` with the `Fin 3` equality/inequality model `cycleEqIneqModel m hm`
has `sc.M.card = m`, is strongly contextual (`IsSC`), and for every nontrivial commutative ring
`R` escapes both `IsCLCk` and `IsCSC` at depth `m - 2` while being detected by both at depth
`m - 1`.
-/

/-! ### Section 1: The `m`-cycle scenario (`m ≥ 3`) -/

private def cycNext (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

private def cycPrev (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private lemma cycNext_ne (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : cycNext m hm i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [cycNext] at hval
  by_cases hi : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have : i.1 + 1 = m := by omega
    rw [this, Nat.mod_self] at hval; omega

private lemma cycNext_next_ne (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycNext m hm (cycNext m hm i) ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [cycNext] at hval
  by_cases h1 : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : i.1 + 1 + 1 < m
    · rw [Nat.mod_eq_of_lt h2] at hval; omega
    · have : i.1 + 1 + 1 = m := by omega
      rw [this, Nat.mod_self] at hval; omega
  · have h1' : i.1 + 1 = m := by omega
    rw [h1', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    omega

private lemma cycNext_inj (m : ℕ) (hm : 3 ≤ m) {i j : Fin m}
    (h : cycNext m hm i = cycNext m hm j) : i = j := by
  have hval := congrArg Fin.val h
  dsimp [cycNext] at hval
  apply Fin.ext
  by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
  · have hj' : j.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
  · have hi' : i.1 + 1 = m := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
  · omega

private lemma cycNext_prev (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycNext m hm (cycPrev m hm i) = i := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  by_cases hi : i.1 = 0
  · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    have : m - 1 + 1 = m := by omega
    rw [this, Nat.mod_self]
  · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
      have : i.1 + m - 1 = (i.1 - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : i.1 - 1 + 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt i.2]

private lemma cycPrev_next (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    cycPrev m hm (cycNext m hm i) = i := by
  apply cycNext_inj m hm
  rw [cycNext_prev]

private def cycEdge (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Finset (Fin m) :=
  {i, cycNext m hm i}

private lemma cycEdge_card (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    (cycEdge m hm i).card = 2 :=
  Finset.card_pair (cycNext_ne m hm i).symm

private lemma cycEdge_inj (m : ℕ) (hm : 3 ≤ m) : Function.Injective (cycEdge m hm) := by
  intro i j heq
  have hi : i ∈ cycEdge m hm j := heq ▸ Finset.mem_insert_self i _
  have hni : cycNext m hm i ∈ cycEdge m hm j :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [cycEdge, Finset.mem_insert, Finset.mem_singleton] at hi hni
  rcases hi with rfl | rfl
  · rfl
  · rcases hni with h1 | h2
    · exact False.elim (cycNext_next_ne m hm j h1)
    · exact False.elim (cycNext_ne m hm (cycNext m hm j) h2)

private lemma cycEdge_inter_iff (m : ℕ) (hm : 3 ≤ m) {i j : Fin m} (hne : i ≠ j) :
    (cycEdge m hm i ∩ cycEdge m hm j).Nonempty ↔ j = cycNext m hm i ∨ i = cycNext m hm j := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    simp only [cycEdge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.1 with rfl | rfl <;> rcases hx.2 with h2 | h2
    · exact False.elim (hne h2)
    · exact Or.inr h2
    · exact Or.inl h2.symm
    · exact False.elim (hne (cycNext_inj m hm h2))
  · rintro (rfl | rfl)
    · exact ⟨cycNext m hm i, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩
    · exact ⟨cycNext m hm j, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

private abbrev cycleScenario (m : ℕ) (hm : 3 ≤ m) : MeasScenario where
  X := Fin m
  M := Finset.univ.image (cycEdge m hm)
  O := fun _ => Fin 3
  nonempty_cover := ⟨cycEdge m hm ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  nonempty_ctx := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨i, Finset.mem_insert_self i _⟩
  antichain := by
    intro C hC C' hC' hsub
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC'
    apply Finset.eq_of_subset_of_card_le hsub
    rw [cycEdge_card, cycEdge_card]
  covers := by
    intro x
    exact ⟨cycEdge m hm x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      Finset.mem_insert_self x _⟩
  connected := by
    intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    have hstep : ∀ k : Fin m,
        Relation.ReflTransGen (fun U V => U ∈ Finset.univ.image (cycEdge m hm) ∧
          V ∈ Finset.univ.image (cycEdge m hm) ∧ (U ∩ V).Nonempty)
          (cycEdge m hm k) (cycEdge m hm (cycNext m hm k)) := by
      intro k
      refine Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨cycNext m hm k, Finset.mem_univ _, rfl⟩,
        ⟨cycNext m hm k, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩⟩
    have hstep_back : ∀ k : Fin m,
        Relation.ReflTransGen (fun U V => U ∈ Finset.univ.image (cycEdge m hm) ∧
          V ∈ Finset.univ.image (cycEdge m hm) ∧ (U ∩ V).Nonempty)
          (cycEdge m hm (cycNext m hm k)) (cycEdge m hm k) := by
      intro k
      refine Relation.ReflTransGen.single ⟨Finset.mem_image.mpr ⟨cycNext m hm k, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        ⟨cycNext m hm k, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩⟩
    have hfrom0 : ∀ n : ℕ, (hn : n < m) →
        Relation.ReflTransGen (fun U V => U ∈ Finset.univ.image (cycEdge m hm) ∧
          V ∈ Finset.univ.image (cycEdge m hm) ∧ (U ∩ V).Nonempty)
          (cycEdge m hm ⟨0, by omega⟩) (cycEdge m hm ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro hn
        have hn' : n < m := by omega
        have heq : cycNext m hm ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
          apply Fin.ext; dsimp [cycNext]; exact Nat.mod_eq_of_lt hn
        exact (ih hn').trans (heq ▸ hstep ⟨n, hn'⟩)
    have hto0 : ∀ n : ℕ, (hn : n < m) →
        Relation.ReflTransGen (fun U V => U ∈ Finset.univ.image (cycEdge m hm) ∧
          V ∈ Finset.univ.image (cycEdge m hm) ∧ (U ∩ V).Nonempty)
          (cycEdge m hm ⟨n, hn⟩) (cycEdge m hm ⟨0, by omega⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro hn
        have hn' : n < m := by omega
        have heq : cycNext m hm ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
          apply Fin.ext; dsimp [cycNext]; exact Nat.mod_eq_of_lt hn
        exact (heq ▸ hstep_back ⟨n, hn'⟩).trans (ih hn')
    exact (hto0 i.1 i.2).trans (hfrom0 j.1 j.2)

private lemma cycleScenario_card (m : ℕ) (hm : 3 ≤ m) : (cycleScenario m hm).M.card = m := by
  change (Finset.univ.image (cycEdge m hm)).card = m
  rw [Finset.card_image_of_injective _ (cycEdge_inj m hm), Finset.card_univ, Fintype.card_fin]

private abbrev cycCtx (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Ctx (cycleScenario m hm) :=
  ⟨cycEdge m hm i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private lemma cycCtx_inj (m : ℕ) (hm : 3 ≤ m) : Function.Injective (cycCtx m hm) :=
  fun _ _ h => cycEdge_inj m hm (congrArg Subtype.val h)

private lemma cycCtx_surj (m : ℕ) (hm : 3 ≤ m) (C : Ctx (cycleScenario m hm)) :
    ∃ i : Fin m, C = cycCtx m hm i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp C.2
  exact ⟨i, Subtype.ext hi.symm⟩

/-! ### Section 2: The strongly contextual `Fin 3` equality/inequality model on `C_m` -/

private def cycLast (m : ℕ) (hm : 3 ≤ m) : Fin m := ⟨m - 1, by omega⟩
private def cycZero (m : ℕ) (hm : 3 ≤ m) : Fin m := ⟨0, by omega⟩

private lemma cycNext_last (m : ℕ) (hm : 3 ≤ m) :
    cycNext m hm (cycLast m hm) = cycZero m hm := by
  apply Fin.ext; dsimp [cycNext, cycLast, cycZero]
  have : m - 1 + 1 = m := by omega
  rw [this, Nat.mod_self]

private def cycPred (m : ℕ) (hm : 3 ≤ m) {U : Finset (Fin m)}
    (s : Section (cycleScenario m hm) U) : Prop :=
  (∀ x y : {x : Fin m // x ∈ U},
    ({x.1, y.1} : Finset (Fin m)) ≠ cycEdge m hm (cycLast m hm) → s x = s y) ∧
  (∀ (hL : cycLast m hm ∈ U) (h0 : cycZero m hm ∈ U),
    s ⟨cycLast m hm, hL⟩ ≠ s ⟨cycZero m hm, h0⟩)

private noncomputable def cycleEqIneqS (m : ℕ) (hm : 3 ≤ m) (U : Finset (Fin m)) :
    Finset (Section (cycleScenario m hm) U) := by
  classical
  exact Finset.univ.filter (fun s => cycPred m hm s)

private lemma mem_cycleEqIneqS' {m : ℕ} {hm : 3 ≤ m} {U : Finset (Fin m)}
    {s : Section (cycleScenario m hm) U} :
    s ∈ cycleEqIneqS m hm U ↔ cycPred m hm s := by
  classical
  simp only [cycleEqIneqS, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def cycleEqIneqModel (m : ℕ) (hm : 3 ≤ m) :
    EmpiricalModel (cycleScenario m hm) where
  S U := cycleEqIneqS m hm U
  presheaf := by
    intro U V hUV s hs
    rw [mem_cycleEqIneqS'] at hs ⊢
    exact ⟨fun x y hne => hs.1 ⟨x.1, hUV x.2⟩ ⟨y.1, hUV y.2⟩ hne,
           fun hL h0 => hs.2 (hUV hL) (hUV h0)⟩
  nonempty_ctx := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    by_cases hi : i = cycLast m hm
    · subst hi
      refine ⟨fun x => if x.1 = cycLast m hm then 0 else 1, mem_cycleEqIneqS'.mpr ⟨?_, ?_⟩⟩
      · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
        simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact False.elim (hne (by simp [cycEdge, cycNext_last]))
        · exact False.elim (hne (by rw [Finset.pair_comm]; simp [cycEdge, cycNext_last]))
        · rfl
      · intro _ _
        have hne : cycZero m hm ≠ cycLast m hm := by
          intro h; have := congrArg Fin.val h; dsimp [cycZero, cycLast] at this; omega
        simp [hne]
    · refine ⟨fun _ => 0, mem_cycleEqIneqS'.mpr ⟨fun _ _ _ => rfl, ?_⟩⟩
      intro hL h0
      have hsub : cycEdge m hm (cycLast m hm) ⊆ cycEdge m hm i := by
        intro x hx
        simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq : cycEdge m hm (cycLast m hm) = cycEdge m hm i :=
        Finset.eq_of_subset_of_card_le hsub (by rw [cycEdge_card, cycEdge_card])
      exact False.elim (hi (cycEdge_inj m hm heq).symm)
  flasque := by
    intro C hC U V hUV hVC s hs
    rw [mem_cycleEqIneqS'] at hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    by_cases hi : i = cycLast m hm
    · subst hi
      have hLne0 : cycLast m hm ≠ cycZero m hm := by
        intro h; have := congrArg Fin.val h; dsimp [cycLast, cycZero] at this; omega
      by_cases hLU : cycLast m hm ∈ U <;> by_cases h0U : cycZero m hm ∈ U
      · have hUVeq : U = V := Finset.Subset.antisymm hUV (fun x hx => by
          have := hVC hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> assumption)
        subst hUVeq
        exact ⟨s, mem_cycleEqIneqS'.mpr hs, rfl⟩
      · refine ⟨fun x => if x.1 = cycLast m hm then s ⟨cycLast m hm, hLU⟩ else s ⟨cycLast m hm, hLU⟩ + 1,
          mem_cycleEqIneqS'.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          have hx' := hVC hx; have hy' := hVC hy
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · rfl
          · exact False.elim (hne (by simp [cycEdge, cycNext_last]))
          · exact False.elim (hne (by rw [Finset.pair_comm]; simp [cycEdge, cycNext_last]))
          · rfl
        · intro _ _
          simp only [↓reduceIte, hLne0.symm]
          have : ∀ a : Fin 3, a ≠ a + 1 := by decide
          exact this _
        · funext ⟨x, hx⟩
          have hx' := hVC (hUV hx)
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · simp [restrictSec]
          · exact False.elim (h0U hx)
      · refine ⟨fun x => if x.1 = cycZero m hm then s ⟨cycZero m hm, h0U⟩ else s ⟨cycZero m hm, h0U⟩ + 1,
          mem_cycleEqIneqS'.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          have hx' := hVC hx; have hy' := hVC hy
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · rfl
          · exact False.elim (hne (by simp [cycEdge, cycNext_last]))
          · exact False.elim (hne (by rw [Finset.pair_comm]; simp [cycEdge, cycNext_last]))
          · rfl
        · intro _ _
          simp only [↓reduceIte, hLne0]
          have : ∀ a : Fin 3, a + 1 ≠ a := by decide
          exact this _
        · funext ⟨x, hx⟩
          have hx' := hVC (hUV hx)
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hLU hx)
          · simp [restrictSec]
      · refine ⟨fun x => if x.1 = cycLast m hm then 0 else 1,
          mem_cycleEqIneqS'.mpr ⟨?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
          have hx' := hVC hx; have hy' := hVC hy
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · rfl
          · exact False.elim (hne (by simp [cycEdge, cycNext_last]))
          · exact False.elim (hne (by rw [Finset.pair_comm]; simp [cycEdge, cycNext_last]))
          · rfl
        · intro _ _; simp [hLne0.symm]
        · funext ⟨x, hx⟩
          have hx' := hVC (hUV hx)
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hLU hx)
          · exact False.elim (h0U hx)
    · have hnotboth : ¬ (cycLast m hm ∈ V ∧ cycZero m hm ∈ V) := by
        rintro ⟨hL, h0⟩
        have hsub : cycEdge m hm (cycLast m hm) ⊆ cycEdge m hm i := by
          intro x hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hVC hL
          · exact hVC h0
        have heq : cycEdge m hm (cycLast m hm) = cycEdge m hm i :=
          Finset.eq_of_subset_of_card_le hsub (by rw [cycEdge_card, cycEdge_card])
        exact hi (cycEdge_inj m hm heq).symm
      by_cases hUne : U.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hUne
        refine ⟨fun _ => s ⟨x₀, hx₀⟩, mem_cycleEqIneqS'.mpr ⟨fun _ _ _ => rfl,
          fun hL h0 => False.elim (hnotboth ⟨hL, h0⟩)⟩, ?_⟩
        funext ⟨x, hx⟩
        apply hs.1 ⟨x₀, hx₀⟩ ⟨x, hx⟩
        intro heq
        have hL : cycLast m hm ∈ ({x₀, x} : Finset (Fin m)) :=
          heq ▸ Finset.mem_insert_self _ _
        have h0 : cycZero m hm ∈ ({x₀, x} : Finset (Fin m)) :=
          heq ▸ (cycNext_last m hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hLV : cycLast m hm ∈ V := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact hUV hx₀
          · exact hUV hx
        have h0V : cycZero m hm ∈ V := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0
          rcases h0 with rfl | rfl
          · exact hUV hx₀
          · exact hUV hx
        exact hnotboth ⟨hLV, h0V⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne; subst hUne
        refine ⟨fun _ => 0, mem_cycleEqIneqS'.mpr ⟨fun _ _ _ => rfl,
          fun hL h0 => False.elim (hnotboth ⟨hL, h0⟩)⟩, ?_⟩
        funext ⟨x, hx⟩; exact False.elim (Finset.notMem_empty x hx)
  sheaf_global := by
    intro g hg
    have hstep : ∀ k : ℕ, (hk : k + 1 < m) →
        g ⟨⟨k, by omega⟩, Finset.mem_univ _⟩ = g ⟨⟨k + 1, hk⟩, Finset.mem_univ _⟩ := by
      intro k hk
      let i : Fin m := ⟨k, by omega⟩
      have hi_ne : i ≠ cycLast m hm := by
        intro h; have := congrArg Fin.val h; dsimp [i, cycLast] at this; omega
      have hmem := mem_cycleEqIneqS'.mp (hg (cycEdge m hm i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      have hne_edge : ({i, cycNext m hm i} : Finset (Fin m)) ≠ cycEdge m hm (cycLast m hm) :=
        fun h => hi_ne (cycEdge_inj m hm h)
      have heq := hmem.1 ⟨i, Finset.mem_insert_self _ _⟩
        ⟨cycNext m hm i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ hne_edge
      have hni : cycNext m hm i = ⟨k + 1, hk⟩ := by
        apply Fin.ext; dsimp [cycNext, i]; exact Nat.mod_eq_of_lt hk
      have hval : (⟨cycNext m hm i, Finset.mem_univ _⟩ : {x : Fin m // x ∈ Finset.univ}) =
          ⟨⟨k + 1, hk⟩, Finset.mem_univ _⟩ := Subtype.ext hni
      exact heq.trans (congrArg g hval)
    have hall : ∀ k : ℕ, (hk : k < m) →
        g ⟨cycZero m hm, Finset.mem_univ _⟩ = g ⟨⟨k, hk⟩, Finset.mem_univ _⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k hk)
    have hlast_eq : g ⟨cycZero m hm, Finset.mem_univ _⟩ = g ⟨cycLast m hm, Finset.mem_univ _⟩ :=
      hall (m - 1) (by omega)
    have hlast_mem := mem_cycleEqIneqS'.mp (hg (cycEdge m hm (cycLast m hm))
      (Finset.mem_image.mpr ⟨cycLast m hm, Finset.mem_univ _, rfl⟩))
    have hne := hlast_mem.2 (Finset.mem_insert_self _ _)
      (cycNext_last m hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact False.elim (hne hlast_eq.symm)

private lemma mem_cycleEqIneqS {m : ℕ} {hm : 3 ≤ m} {U : Finset (Fin m)}
    {s : Section (cycleScenario m hm) U} :
    s ∈ (cycleEqIneqModel m hm).S U ↔ cycPred m hm s :=
  mem_cycleEqIneqS'

private lemma cycleEqIneqModel_isSC (m : ℕ) (hm : 3 ≤ m) :
    IsSC (cycleScenario m hm) (cycleEqIneqModel m hm) := by
  intro C₀ s₀ _ ⟨f, hf, _⟩
  have hval_chain : ∀ k : ℕ, (hk : k + 1 < m) →
      f (cycCtx m hm ⟨k, by omega⟩) ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _⟩ =
      f (cycCtx m hm ⟨k + 1, hk⟩) ⟨⟨k + 1, hk⟩, Finset.mem_insert_self _ _⟩ := by
    intro k hk
    let i : Fin m := ⟨k, by omega⟩
    let j : Fin m := ⟨k + 1, hk⟩
    have hni : cycNext m hm i = j := by
      apply Fin.ext; dsimp [cycNext, i, j]; exact Nat.mod_eq_of_lt hk
    have hi_ne : i ≠ cycLast m hm := by
      intro h; have := congrArg Fin.val h; dsimp [i, cycLast] at this; omega
    have hfi := mem_cycleEqIneqS.mp (hf.1 (cycCtx m hm i))
    have hne_edge : ({i, j} : Finset (Fin m)) ≠ cycEdge m hm (cycLast m hm) := by
      rw [← hni]; exact fun h => hi_ne (cycEdge_inj m hm h)
    have h1 : f (cycCtx m hm i) ⟨i, Finset.mem_insert_self _ _⟩ =
        f (cycCtx m hm i) ⟨j, hni ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
      hfi.1 _ _ hne_edge
    have h2 : f (cycCtx m hm i) ⟨j, hni ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
        f (cycCtx m hm j) ⟨j, Finset.mem_insert_self _ _⟩ := by
      have hj_inter : j ∈ (cycCtx m hm i).1 ∩ (cycCtx m hm j).1 :=
        Finset.mem_inter.mpr ⟨hni ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _⟩
      exact congrFun (hf.2 (cycCtx m hm i) (cycCtx m hm j)) ⟨j, hj_inter⟩
    exact h1.trans h2
  have hreach : ∀ k : ℕ, (hk : k < m) →
      f (cycCtx m hm (cycZero m hm)) ⟨cycZero m hm, Finset.mem_insert_self _ _⟩ =
      f (cycCtx m hm ⟨k, hk⟩) ⟨⟨k, hk⟩, Finset.mem_insert_self _ _⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hval_chain k hk)
  have h0_eq_L : f (cycCtx m hm (cycZero m hm)) ⟨cycZero m hm, Finset.mem_insert_self _ _⟩ =
      f (cycCtx m hm (cycLast m hm)) ⟨cycLast m hm, Finset.mem_insert_self _ _⟩ :=
    hreach (m - 1) (by omega)
  have h0_on_L : f (cycCtx m hm (cycZero m hm)) ⟨cycZero m hm, Finset.mem_insert_self _ _⟩ =
      f (cycCtx m hm (cycLast m hm))
        ⟨cycZero m hm, cycNext_last m hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := by
    have h0_inter : cycZero m hm ∈ (cycCtx m hm (cycZero m hm)).1 ∩ (cycCtx m hm (cycLast m hm)).1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
        cycNext_last m hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact congrFun (hf.2 (cycCtx m hm (cycZero m hm)) (cycCtx m hm (cycLast m hm))) ⟨cycZero m hm, h0_inter⟩
  have hlast := mem_cycleEqIneqS.mp (hf.1 (cycCtx m hm (cycLast m hm)))
  exact hlast.2 (Finset.mem_insert_self _ _)
    (cycNext_last m hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (h0_eq_L.symm.trans h0_on_L)

/-! ### Section 3: Depth `m - 1` detection on `C_m` (via Part 1!) -/

/-- Every proper subset `U ⊂neq Ctx (cycleScenario m hm)` is acyclic with max degree ≤ 2. -/
private lemma cycle_proper_subset_is_path (m : ℕ) (hm : 3 ≤ m)
    {U : Finset (Ctx (cycleScenario m hm))} (hproper : U.card < m) :
    ¬ HasDegGeThree (inducedIntersectionGraph (cycleScenario m hm) U) ∧
    (inducedIntersectionGraph (cycleScenario m hm) U).IsAcyclic := by
  classical
  constructor
  · -- Every vertex `cycCtx i` has only 2 neighbors (`cycPrev i` and `cycNext i`).
    rintro ⟨v, w₁, w₂, w₃, h12, h13, h23, hv1, hv2, hv3⟩
    obtain ⟨i, hi⟩ := cycCtx_surj m hm v.1
    have nbr_eq : ∀ w : {C : Ctx (cycleScenario m hm) // C ∈ U},
        (inducedIntersectionGraph (cycleScenario m hm) U).Adj v w →
        w.1 = cycCtx m hm (cycNext m hm i) ∨ w.1 = cycCtx m hm (cycPrev m hm i) := by
      intro w hvw
      obtain ⟨j, hj⟩ := cycCtx_surj m hm w.1
      have hij : i ≠ j := fun h => hvw.1 (by rw [hi, hj, h])
      have hint : (cycEdge m hm i ∩ cycEdge m hm j).Nonempty := by
        have h2 := hvw.2
        rw [hi, hj] at h2
        exact h2
      rcases (cycEdge_inter_iff m hm hij).mp hint with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr (by rw [hj, cycPrev_next])
    rcases nbr_eq w₁ hv1 with h1 | h1 <;>
    rcases nbr_eq w₂ hv2 with h2 | h2 <;>
    rcases nbr_eq w₃ hv3 with h3 | h3
    · exact h12 (Subtype.ext (h1.trans h2.symm))
    · exact h12 (Subtype.ext (h1.trans h2.symm))
    · exact h13 (Subtype.ext (h1.trans h3.symm))
    · exact h23 (Subtype.ext (h2.trans h3.symm))
    · exact h23 (Subtype.ext (h2.trans h3.symm))
    · exact h13 (Subtype.ext (h1.trans h3.symm))
    · exact h12 (Subtype.ext (h1.trans h2.symm))
    · exact h12 (Subtype.ext (h1.trans h2.symm))
  · -- Missing vertex `i_miss ∉ U` induces a linear order `dist(j) ∈ {1, ..., m - 1}` where
    -- every edge changes `dist` by `±1`; a vertex of maximum `dist` on a cycle has only one
    -- neighbor in the cycle (`dist - 1`), contradicting distinct incident cycle edges!
    have hex_miss : ∃ i_miss : Fin m, cycCtx m hm i_miss ∉ U := by
      by_contra hall
      push Not at hall
      have hge : m ≤ U.card := by
        calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
          _ = (Finset.univ.image (cycCtx m hm)).card := by
              rw [Finset.card_image_of_injective _ (cycCtx_inj m hm), Finset.card_univ]
          _ ≤ U.card := Finset.card_le_card (fun x hx => by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hall j)
      omega
    obtain ⟨i_miss, hmiss⟩ := hex_miss
    let idxOf : {C : Ctx (cycleScenario m hm) // C ∈ U} → Fin m :=
      fun x => Classical.choose (cycCtx_surj m hm x.1)
    have hidxOf : ∀ x, x.1 = cycCtx m hm (idxOf x) :=
      fun x => Classical.choose_spec (cycCtx_surj m hm x.1)
    have hidx_ne_miss : ∀ x, idxOf x ≠ i_miss := fun x heq =>
      hmiss (heq ▸ (hidxOf x) ▸ x.2)
    let dist : {C : Ctx (cycleScenario m hm) // C ∈ U} → ℕ :=
      fun x => ((idxOf x).1 + m - i_miss.1) % m
    have hdist_pos : ∀ x, 1 ≤ dist x ∧ dist x ≤ m - 1 := by
      intro x
      have hlt : dist x < m := Nat.mod_lt _ (by omega)
      have hne0 : dist x ≠ 0 := by
        intro h0
        apply hidx_ne_miss x
        apply Fin.ext
        dsimp [dist] at h0
        by_cases hle : i_miss.1 ≤ (idxOf x).1
        · have h1 : (idxOf x).1 + m - i_miss.1 = ((idxOf x).1 - i_miss.1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      omega
    -- Any two adjacent vertices in `U` differ in `dist` by exactly 1.
    have hadj_dist : ∀ x y : {C : Ctx (cycleScenario m hm) // C ∈ U},
        (inducedIntersectionGraph (cycleScenario m hm) U).Adj x y →
        (dist y = dist x + 1 ∨ dist x = dist y + 1) := by
      intro x y hxy
      have hne : idxOf x ≠ idxOf y := fun h => hxy.1 (by rw [hidxOf x, hidxOf y, h])
      have hint : (cycEdge m hm (idxOf x) ∩ cycEdge m hm (idxOf y)).Nonempty := by
        have := hxy.2
        rwa [hidxOf x, hidxOf y] at this
      have hstep_dist : ∀ a b : {C : Ctx (cycleScenario m hm) // C ∈ U},
          idxOf b = cycNext m hm (idxOf a) → dist b = dist a + 1 := by
        intro a b hab
        have ha := hdist_pos a
        have hb := hdist_pos b
        have hbmod : (idxOf b).1 = ((idxOf a).1 + 1) % m := congrArg Fin.val hab
        dsimp [dist] at ha hb ⊢
        -- Check `((a + 1) % m + m - i_miss) % m = ((a + m - i_miss) % m) + 1`.
        have hmod_eq : ((idxOf b).1 + m - i_miss.1) % m = ((idxOf a).1 + m - i_miss.1 + 1) % m := by
          rw [hbmod]
          by_cases h1 : (idxOf a).1 + 1 < m
          · rw [Nat.mod_eq_of_lt h1]
            congr 1; omega
          · have h1' : (idxOf a).1 + 1 = m := by omega
            rw [h1', Nat.mod_self, Nat.zero_add]
            have h2 : (idxOf a).1 + m - i_miss.1 + 1 = (m - i_miss.1) + m := by omega
            rw [h2, Nat.add_mod_right]
        rw [hmod_eq]
        have hmod2 : ((idxOf a).1 + m - i_miss.1 + 1) % m =
            (((idxOf a).1 + m - i_miss.1) % m + 1) % m := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
        rw [hmod2]
        by_cases htop : ((idxOf a).1 + m - i_miss.1) % m + 1 < m
        · exact Nat.mod_eq_of_lt htop
        · have htop' : ((idxOf a).1 + m - i_miss.1) % m + 1 = m := by omega
          rw [htop', Nat.mod_self] at hmod2
          rw [hmod_eq, hmod2] at hb
          omega
      rcases (cycEdge_inter_iff m hm hne).mp hint with h1 | h2
      · exact Or.inl (hstep_dist x y h1)
      · exact Or.inr (hstep_dist y x h2)
    -- Now refute any cycle `p` in `U`: pick a vertex `v_max` maximizing `dist` along `p.support`,
    -- rotate `p` to start at `v_max`, and observe its two distinct neighbors in `p` must BOTH have
    -- `dist = dist v_max - 1` and hence equal `cycPrev (idxOf v_max)`!
    intro v p hp
    have hne_supp : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨v_max, hv_max_in, hmax⟩ := Finset.exists_max_image p.support.toFinset dist hne_supp
    have hv_max_supp : v_max ∈ p.support := List.mem_toFinset.mp hv_max_in
    let q := p.rotate v_max hv_max_supp
    have hqcyc : q.IsCycle := hp.rotate hv_max_supp
    have hqmax : ∀ w ∈ q.support, dist w ≤ dist v_max := by
      intro w hw
      have hw' : w ∈ p.support := by
        simpa [q, SimpleGraph.Walk.mem_support_rotate_iff] using hw
      exact hmax w (List.mem_toFinset.mpr hw')
    -- Extract the first vertex `u₁` and last vertex `u₂` of `q`: both are adjacent to `v_max` and distinct!
    cases hq : q with
    | nil => exact hqcyc.ne_nil hq
    | @cons _ u₁ _ hvu₁ rest =>
      cases hrev : rest.reverse with
      | nil =>
        have hlen0 : rest.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hrev; simpa using this
        have h3 := hqcyc.three_le_length
        rw [hq, SimpleGraph.Walk.length_cons, hlen0] at h3
        omega
      | @cons _ u₂ _ hvu₂ rest_rev' =>
        have hu₁_supp : u₁ ∈ q.support := by rw [hq]; simp [SimpleGraph.Walk.start_mem_support]
        have hu₂_supp : u₂ ∈ q.support := by
          rw [hq, SimpleGraph.Walk.support_cons]
          apply List.mem_cons_of_mem
          have : u₂ ∈ rest.reverse.support := by rw [hrev]; simp [SimpleGraph.Walk.start_mem_support]
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hdu₁ : dist u₁ + 1 = dist v_max := by
          rcases hadj_dist v_max u₁ hvu₁ with h1 | h2
          · have := hqmax u₁ hu₁_supp; omega
          · exact h2.symm
        have hdu₂ : dist u₂ + 1 = dist v_max := by
          rcases hadj_dist v_max u₂ hvu₂ with h1 | h2
          · have := hqmax u₂ hu₂_supp; omega
          · exact h2.symm
        -- `u₁` and `u₂` have the same `dist`, hence the same `idxOf`, hence `u₁ = u₂`!
        have hu₁_eq_u₂ : u₁ = u₂ := by
          have hdist_eq : dist u₁ = dist u₂ := by omega
          apply Subtype.ext
          rw [hidxOf u₁, hidxOf u₂]
          congr 1
          apply Fin.ext
          dsimp [dist] at hdist_eq
          by_cases h1 : i_miss.1 ≤ (idxOf u₁).1 <;> by_cases h2 : i_miss.1 ≤ (idxOf u₂).1
          · have e1 : (idxOf u₁).1 + m - i_miss.1 = ((idxOf u₁).1 - i_miss.1) + m := by omega
            have e2 : (idxOf u₂).1 + m - i_miss.1 = ((idxOf u₂).1 - i_miss.1) + m := by omega
            rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdist_eq
            omega
          · have e1 : (idxOf u₁).1 + m - i_miss.1 = ((idxOf u₁).1 - i_miss.1) + m := by omega
            rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hdist_eq
            omega
          · have e2 : (idxOf u₂).1 + m - i_miss.1 = ((idxOf u₂).1 - i_miss.1) + m := by omega
            rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hdist_eq
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdist_eq
            omega
        -- Yet in a cycle `q = cons hvu₁ rest`, `s(v_max, u₁) ∉ rest.edges`, while `s(v_max, u₂) ∈ rest.edges`!
        have hnotedge : s(v_max, u₁) ∉ rest.edges := by
          have htr := hqcyc.isTrail.edges_nodup
          rw [hq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at htr
          exact htr.1
        have hedge2 : s(v_max, u₂) ∈ rest.edges := by
          have : s(v_max, u₂) ∈ rest.reverse.edges := by rw [hrev]; simp
          rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
        exact hnotedge (hu₁_eq_u₂ ▸ hedge2)

/-! ### Section 4: Depth `m - 2` escape on `C_m` and Part 3 assembly -/

/-- Part 3 of `CechCohomologyStabilization.statement`. -/
theorem part3_tightness_all_cycles (m : ℕ) (hm : 3 ≤ m) :
    ∃ (sc : MeasScenario) (em : EmpiricalModel sc)
      (C₀ : Ctx sc) (s₀ : Section sc C₀.1),
      sc.M.card = m ∧ s₀ ∈ em.S C₀.1 ∧ IsSC sc em ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        ¬ IsCLCk R (m - 2) sc em C₀ s₀ ∧
        IsCLCk R (m - 1) sc em C₀ s₀ ∧
        ¬ IsCSC R (iterJoint (m - 2) ⟨sc, em⟩).1 (iterJoint (m - 2) ⟨sc, em⟩).2 ∧
        IsCSC R (iterJoint (m - 1) ⟨sc, em⟩).1 (iterJoint (m - 1) ⟨sc, em⟩).2 := by
  classical
  let C₀ : Ctx (cycleScenario m hm) := cycCtx m hm (cycZero m hm)
  let s₀ : Section (cycleScenario m hm) C₀.1 := fun _ => (0 : Fin 3)
  have hs_const : ∀ i : Fin m, i ≠ cycLast m hm →
      (fun _ => (0 : Fin 3) : Section (cycleScenario m hm) (cycEdge m hm i)) ∈
        (cycleEqIneqModel m hm).S (cycEdge m hm i) := by
    intro i hi
    apply mem_cycleEqIneqS.mpr
    refine ⟨fun _ _ _ => rfl, fun hL h0 => ?_⟩
    have hsub : cycEdge m hm (cycLast m hm) ⊆ cycEdge m hm i := by
      intro x hx
      simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [cycEdge_card, cycEdge_card])
    exact False.elim (hi (cycEdge_inj m hm heq).symm)
  have h0neL : cycZero m hm ≠ cycLast m hm := by
    intro h; have := congrArg Fin.val h; dsimp [cycZero, cycLast] at this; omega
  have hs₀ : s₀ ∈ (cycleEqIneqModel m hm).S C₀.1 := hs_const (cycZero m hm) h0neL
  have hSC : IsSC (cycleScenario m hm) (cycleEqIneqModel m hm) := cycleEqIneqModel_isSC m hm
  refine ⟨cycleScenario m hm, cycleEqIneqModel m hm, C₀, s₀, cycleScenario_card m hm, hs₀, hSC, ?_⟩
  intro R _ _
  have hall_det : ∀ (C : Ctx (cycleScenario m hm)) (s : Section (cycleScenario m hm) C.1)
      (hs : s ∈ (cycleEqIneqModel m hm).S C.1),
      IsCLCk R (m - 1) (cycleScenario m hm) (cycleEqIneqModel m hm) C s := by
    intro C s hs
    by_contra hnot
    have hcard_eq : (cycleScenario m hm).M.card = m := cycleScenario_card m hm
    have hnot' : ¬ IsCLCk R ((cycleScenario m hm).M.card - 1) (cycleScenario m hm) (cycleEqIneqModel m hm) C s := by
      rwa [hcard_eq]
    obtain ⟨F₀, U, hF₀ker, hF₀C, hCU, hUpure, _, hUnonpath⟩ :=
      depth0_witness_of_not_isCLCk_pred R (cycleScenario m hm) (cycleEqIneqModel m hm) C s hs (hSC C s hs) hnot'
    have hUlt : U.card < m := by
      have hle : U.card ≤ m := by
        calc U.card ≤ Fintype.card (Ctx (cycleScenario m hm)) := Finset.card_le_univ U
          _ = (cycleScenario m hm).M.card := Fintype.card_coe _
          _ = m := hcard_eq
      by_contra hge
      have heq : U.card = m := by omega
      have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by rw [Fintype.card_coe, hcard_eq]; exact heq)
      have hallpure : ∀ D : Ctx (cycleScenario m hm),
          ∃ (t : Section (cycleScenario m hm) D.1) (ht : t ∈ (cycleEqIneqModel m hm).S D.1), F₀ D = basis R ⟨t, ht⟩ :=
        fun D => hUpure D (by rw [hUuniv]; exact Finset.mem_univ D)
      let f : (D : Ctx (cycleScenario m hm)) → Section (cycleScenario m hm) D.1 :=
        fun D => Classical.choose (hallpure D)
      have hf : ∀ D : Ctx (cycleScenario m hm),
          ∃ ht : f D ∈ (cycleEqIneqModel m hm).S D.1, F₀ D = basis R ⟨f D, ht⟩ :=
        fun D => Classical.choose_spec (hallpure D)
      have hcomp : IsCompatibleFamily (cycleScenario m hm) (cycleEqIneqModel m hm) f := by
        refine ⟨fun D => (hf D).1, fun D₁ D₂ => ?_⟩
        obtain ⟨_, hF1⟩ := hf D₁; obtain ⟨_, hF2⟩ := hf D₂
        have hker := ker_delta0_inter_eq R (LinearMap.mem_ker.mpr hF₀ker) D₁ D₂
        rw [hF1, hF2, resMap_basis, resMap_basis] at hker
        exact congrArg Subtype.val (basis_injective R hker)
      exact hSC C (f C) (hf C).1 ⟨f, hcomp, rfl⟩
    have hpath := cycle_proper_subset_is_path m hm hUlt
    rcases hUnonpath with hdeg | hcyc
    · exact hpath.1 hdeg
    · exact hcyc hpath.2
  have hCLCk_m1 : IsCLCk R (m - 1) (cycleScenario m hm) (cycleEqIneqModel m hm) C₀ s₀ := hall_det C₀ s₀ hs₀
  have hCSC_m1 : IsCSC R (iterJoint (m - 1) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
      (iterJoint (m - 1) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2 := by
    intro P t ht
    obtain ⟨⟨⟨C, s⟩, hflat⟩, hmem⟩ := flatten_nonempty_and_mem (m - 1) P t ht
    exact hall_det C s (hmem ⟨C, s⟩ hflat) P t ht hflat
  let mkLast : Fin 3 → Fin 3 → Section (cycleScenario m hm) (cycEdge m hm (cycLast m hm)) :=
    fun a b x => if x.1 = cycLast m hm then a else b
  have hmkLast_mem : ∀ a b : Fin 3, a ≠ b → mkLast a b ∈ (cycleEqIneqModel m hm).S (cycEdge m hm (cycLast m hm)) := by
    intro a b hab
    apply mem_cycleEqIneqS.mpr
    refine ⟨?_, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hne
      simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact False.elim (hne (by simp [cycEdge, cycNext_last]))
      · exact False.elim (hne (by rw [Finset.pair_comm]; simp [cycEdge, cycNext_last]))
      · rfl
    · intro _ _
      dsimp [mkLast]
      simp [h0neL, hab]
  have hL01 := hmkLast_mem 0 1 (by decide)
  have hL20 := hmkLast_mem 2 0 (by decide)
  have hL21 := hmkLast_mem 2 1 (by decide)
  let F₀ : CechC0 R (cycleScenario m hm) (cycleEqIneqModel m hm) := fun X =>
    if hL : X = cycCtx m hm (cycLast m hm) then
      hL ▸ (basis R ⟨mkLast 0 1, hL01⟩ + basis R ⟨mkLast 2 0, hL20⟩ - basis R ⟨mkLast 2 1, hL21⟩)
    else
      let i := Classical.choose (cycCtx_surj m hm X)
      have hi : X = cycCtx m hm i := Classical.choose_spec (cycCtx_surj m hm X)
      have hine : i ≠ cycLast m hm := fun h => hL (hi.trans (congrArg (cycCtx m hm) h))
      hi ▸ basis R ⟨(fun _ => (0 : Fin 3) : Section (cycleScenario m hm) (cycEdge m hm i)), hs_const i hine⟩
  have hF₀_pure : ∀ (i : Fin m) (hi : i ≠ cycLast m hm),
      F₀ (cycCtx m hm i) = basis R ⟨(fun _ => (0 : Fin 3) : Section (cycleScenario m hm) (cycEdge m hm i)), hs_const i hi⟩ := by
    intro i hi
    have hne : cycCtx m hm i ≠ cycCtx m hm (cycLast m hm) := fun h => hi (cycCtx_inj m hm h)
    dsimp only [F₀]
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    generalize_proofs hsurj hne' hmem heq
    have hidx : Classical.choose hsurj = i := cycCtx_inj m hm heq
    revert heq hmem hne'
    rw [hidx]
    intro _ _ _ _
    rfl
  have hF₀_last : F₀ (cycCtx m hm (cycLast m hm)) =
      basis R ⟨mkLast 0 1, hL01⟩ + basis R ⟨mkLast 2 0, hL20⟩ - basis R ⟨mkLast 2 1, hL21⟩ := by
    dsimp only [F₀]; simp only [↓reduceDIte]
  have hF₀ker : F₀ ∈ LinearMap.ker (delta0 R (cycleScenario m hm) (cycleEqIneqModel m hm)) := by
    rw [mem_ker_delta0_iff]
    intro X Y _
    obtain ⟨i, rfl⟩ := cycCtx_surj m hm X
    obtain ⟨j, rfl⟩ := cycCtx_surj m hm Y
    have check_last : ∀ (k : Fin m) (hk : k ≠ cycLast m hm)
        (h1 : (cycEdge m hm k) ∩ (cycEdge m hm (cycLast m hm)) ⊆ cycEdge m hm k)
        (h2 : (cycEdge m hm k) ∩ (cycEdge m hm (cycLast m hm)) ⊆ cycEdge m hm (cycLast m hm)),
        resMap R (cycleScenario m hm) (cycleEqIneqModel m hm) h1
          (basis R ⟨(fun _ => (0 : Fin 3) : Section (cycleScenario m hm) (cycEdge m hm k)), hs_const k hk⟩) =
        resMap R (cycleScenario m hm) (cycleEqIneqModel m hm) h2
          (basis R ⟨mkLast 0 1, hL01⟩ + basis R ⟨mkLast 2 0, hL20⟩ - basis R ⟨mkLast 2 1, hL21⟩) := by
      intro k hk h1 h2
      rw [map_sub, map_add, resMap_basis, resMap_basis, resMap_basis, resMap_basis]
      by_cases hL_in : cycLast m hm ∈ cycEdge m hm k ∩ cycEdge m hm (cycLast m hm)
      · have h0_not : cycZero m hm ∉ cycEdge m hm k ∩ cycEdge m hm (cycLast m hm) := by
          intro h0_in
          have hsub : cycEdge m hm (cycLast m hm) ⊆ cycEdge m hm k := by
            intro x hx
            simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_inter.mp hL_in).1
            · exact (Finset.mem_inter.mp h0_in).1
          exact hk (cycEdge_inj m hm (Finset.eq_of_subset_of_card_le hsub (by rw [cycEdge_card, cycEdge_card]))).symm
        have hA' : (⟨restrictSec h2 (mkLast 0 1), (cycleEqIneqModel m hm).presheaf h2 _ hL01⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec h1 (fun _ => (0 : Fin 3)), (cycleEqIneqModel m hm).presheaf h1 _ (hs_const k hk)⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := h2 hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · simp [restrictSec, mkLast]
          · exact False.elim (h0_not hx)
        have hB' : (⟨restrictSec h2 (mkLast 2 0), (cycleEqIneqModel m hm).presheaf h2 _ hL20⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec h2 (mkLast 2 1), (cycleEqIneqModel m hm).presheaf h2 _ hL21⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := h2 hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · simp [restrictSec, mkLast]
          · exact False.elim (h0_not hx)
        rw [hA', hB', add_sub_cancel_right]
      · have hA' : (⟨restrictSec h2 (mkLast 2 0), (cycleEqIneqModel m hm).presheaf h2 _ hL20⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec h1 (fun _ => (0 : Fin 3)), (cycleEqIneqModel m hm).presheaf h1 _ (hs_const k hk)⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := h2 hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hL_in hx)
          · simp [restrictSec, mkLast, h0neL]
        have hB' : (⟨restrictSec h2 (mkLast 0 1), (cycleEqIneqModel m hm).presheaf h2 _ hL01⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec h2 (mkLast 2 1), (cycleEqIneqModel m hm).presheaf h2 _ hL21⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := h2 hx
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hL_in hx)
          · simp [restrictSec, mkLast, h0neL]
        rw [hA', hB', add_comm, add_sub_cancel_right]
    by_cases hi : i = cycLast m hm <;> by_cases hj : j = cycLast m hm
    · subst hi; subst hj; rfl
    · subst hi
      rw [hF₀_last, hF₀_pure j hj]
      let hLsub : cycEdge m hm (cycLast m hm) ∩ cycEdge m hm j ⊆ cycEdge m hm (cycLast m hm) :=
        Finset.inter_subset_left
      let hRsub : cycEdge m hm (cycLast m hm) ∩ cycEdge m hm j ⊆ cycEdge m hm j :=
        Finset.inter_subset_right
      change resMap R (cycleScenario m hm) (cycleEqIneqModel m hm) hLsub
          (basis R ⟨mkLast 0 1, hL01⟩ + basis R ⟨mkLast 2 0, hL20⟩ - basis R ⟨mkLast 2 1, hL21⟩) =
        resMap R (cycleScenario m hm) (cycleEqIneqModel m hm) hRsub
          (basis R ⟨(fun _ => (0 : Fin 3) : Section (cycleScenario m hm) (cycEdge m hm j)), hs_const j hj⟩)
      rw [map_sub, map_add, resMap_basis, resMap_basis, resMap_basis, resMap_basis]
      by_cases hL_in : cycLast m hm ∈ cycEdge m hm (cycLast m hm) ∩ cycEdge m hm j
      · have h0_not : cycZero m hm ∉ cycEdge m hm (cycLast m hm) ∩ cycEdge m hm j := by
          intro h0_in
          have hsub : cycEdge m hm (cycLast m hm) ⊆ cycEdge m hm j := by
            intro x hx
            simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_inter.mp hL_in).2
            · exact (Finset.mem_inter.mp h0_in).2
          exact hj (cycEdge_inj m hm (Finset.eq_of_subset_of_card_le hsub (by rw [cycEdge_card, cycEdge_card]))).symm
        have hA' : (⟨restrictSec hLsub (mkLast 0 1),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL01⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec hRsub (fun _ => (0 : Fin 3)),
              (cycleEqIneqModel m hm).presheaf hRsub _ (hs_const j hj)⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := (Finset.mem_inter.mp hx).1
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · simp [restrictSec, mkLast]
          · exact False.elim (h0_not hx)
        have hB' : (⟨restrictSec hLsub (mkLast 2 0),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL20⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec hLsub (mkLast 2 1),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL21⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := (Finset.mem_inter.mp hx).1
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · simp [restrictSec, mkLast]
          · exact False.elim (h0_not hx)
        rw [hA', hB', add_sub_cancel_right]
      · have hA' : (⟨restrictSec hLsub (mkLast 2 0),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL20⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec hRsub (fun _ => (0 : Fin 3)),
              (cycleEqIneqModel m hm).presheaf hRsub _ (hs_const j hj)⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := (Finset.mem_inter.mp hx).1
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hL_in hx)
          · simp [restrictSec, mkLast, h0neL]
        have hB' : (⟨restrictSec hLsub (mkLast 0 1),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL01⟩ :
              {s // s ∈ (cycleEqIneqModel m hm).S _}) =
            ⟨restrictSec hLsub (mkLast 2 1),
              (cycleEqIneqModel m hm).presheaf hLsub _ hL21⟩ := by
          apply Subtype.ext; funext ⟨x, hx⟩
          have hx' := (Finset.mem_inter.mp hx).1
          simp only [cycEdge, cycNext_last, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hL_in hx)
          · simp [restrictSec, mkLast, h0neL]
        rw [hA', hB', add_comm, add_sub_cancel_right]
    · subst hj
      rw [hF₀_pure i hi, hF₀_last]
      exact check_last i hi Finset.inter_subset_left Finset.inter_subset_right
    · rw [hF₀_pure i hi, hF₀_pure j hj, resMap_basis, resMap_basis]
      congr 1
  have hnotacyc_sc : ¬ (intersectionGraph (cycleScenario m hm)).IsAcyclic :=
    isLC_implies_not_acyclic hs₀ (hSC C₀ s₀ hs₀)
  have hpath_lift : ∀ (k : ℕ) (hk : k ≤ m - 2),
      ∃ (Fk : CechC0 R (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
                       (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2)
        (P : (i : ℕ) → i < m - 1 - k → Ctx (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1)
        (t : (i : ℕ) → (hi : i < m - 1 - k) →
          Section (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1 (P i hi).1)
        (ht : ∀ i hi, t i hi ∈ (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2.S (P i hi).1),
        Fk ∈ LinearMap.ker (delta0 R (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
                                     (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2) ∧
        (∀ i hi, Fk (P i hi) = basis R ⟨t i hi, ht i hi⟩) ∧
        (∀ i j hi hj, i ≠ j → P i hi ≠ P j hj) ∧
        (∀ i (hi : i + 1 < m - 1 - k), ((P i (by omega)).1 ∩ (P (i + 1) hi).1).Nonempty) ∧
        (⟨C₀, s₀⟩ : LocalSec (cycleScenario m hm)) ∈
          flatten k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩ (P 0 (by omega)) (t 0 (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro _
      let P : (i : ℕ) → i < m - 1 - 0 → Ctx (cycleScenario m hm) := fun i hi => cycCtx m hm ⟨i, by omega⟩
      let t : (i : ℕ) → (hi : i < m - 1 - 0) → Section (cycleScenario m hm) (P i hi).1 := fun _ _ _ => (0 : Fin 3)
      have ht : ∀ i hi, t i hi ∈ (cycleEqIneqModel m hm).S (P i hi).1 := fun i hi =>
        hs_const ⟨i, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp [cycLast] at this; omega)
      refine ⟨F₀, P, t, ht, hF₀ker, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact hF₀_pure ⟨i, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp [cycLast] at this; omega)
      · intro i j hi hj hne heq
        have := congrArg Fin.val (cycCtx_inj m hm heq)
        exact hne this
      · intro i hi
        have hni : cycNext m hm ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
          apply Fin.ext; dsimp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨⟨i + 1, by omega⟩, Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
        change (⟨i + 1, by omega⟩ : Fin m) ∈ cycEdge m hm ⟨i, by omega⟩
        rw [← hni]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Finset.mem_singleton_self _
    | succ k ih =>
      intro hk
      obtain ⟨Fk, P, t, ht, hFkker, hFkpure, hPinj, hPadj, hflat0⟩ := ih (by omega)
      have hne1 : (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1.M.card ≠ 1 :=
        iterJoint_card_ne_one_of_not_acyclic ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩ hnotacyc_sc k
      obtain ⟨Fk1, hFk1ker, _, hFk1pure⟩ :=
        part2_cocycle_lift R (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
          (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2 Fk hFkker
      let P1 : (i : ℕ) → i < m - 1 - (k + 1) →
          Ctx (jointScenario (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1) :=
        fun i hi =>
          ⟨{P i (by omega), P (i + 1) (by omega)},
           mk_jointCtx hne1 (hPinj i (i + 1) (by omega) (by omega) (by omega)) (hPadj i (by omega))⟩
      have hmk : ∀ (i : ℕ) (hi : i < m - 1 - (k + 1)),
          ∃ (s : Section (jointScenario (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1) (P1 i hi).1)
            (hs : s ∈ (jointModel (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
              (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2).S (P1 i hi).1),
            evalJoint s (P i (by omega)) (Finset.mem_insert_self _ _) = t i (by omega) ∧
            evalJoint s (P (i + 1) (by omega)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) =
              t (i + 1) (by omega) := by
        intro i hi
        have hagree : restrictSec Finset.inter_subset_left (t i (by omega)) =
            restrictSec Finset.inter_subset_right (t (i + 1) (by omega)) := by
          have hker := ker_delta0_inter_eq R hFkker (P i (by omega)) (P (i + 1) (by omega))
          rw [hFkpure i (by omega), hFkpure (i + 1) (by omega), resMap_basis, resMap_basis] at hker
          exact congrArg Subtype.val (basis_injective R hker)
        obtain ⟨s, hs, hs1, hs2⟩ := mk_pair_joint_mem (hPinj i (i + 1) (by omega) (by omega) (by omega))
          (t i (by omega)) (ht i (by omega)) (t (i + 1) (by omega)) (ht (i + 1) (by omega)) hagree.symm
        exact ⟨s, hs, hs1, hs2⟩
      let t1 : (i : ℕ) → (hi : i < m - 1 - (k + 1)) →
          Section (jointScenario (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1) (P1 i hi).1 :=
        fun i hi => Classical.choose (hmk i hi)
      have ht1_spec : ∀ i hi,
          ∃ hs : t1 i hi ∈ (jointModel (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
              (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2).S (P1 i hi).1,
            evalJoint (t1 i hi) (P i (by omega)) (Finset.mem_insert_self _ _) = t i (by omega) ∧
            evalJoint (t1 i hi) (P (i + 1) (by omega)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) =
              t (i + 1) (by omega) :=
        fun i hi => Classical.choose_spec (hmk i hi)
      refine ⟨Fk1, P1, t1, fun i hi => (ht1_spec i hi).1, hFk1ker, ?_, ?_, ?_, ?_⟩
      · intro i hi
        apply hFk1pure (P1 i hi) (t1 i hi) (ht1_spec i hi).1
        intro ⟨C, hC⟩
        have hCor : C = P i (by omega) ∨ C = P (i + 1) (by omega) := by
          have hC' : C ∈ ({P i (by omega), P (i + 1) (by omega)} :
              Finset (Ctx (iterJoint k ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1)) := hC
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hC'
        rcases hCor with rfl | rfl
        · convert hFkpure i (by omega) using 2
          exact Subtype.ext (by convert (ht1_spec i hi).2.1; rfl)
        · convert hFkpure (i + 1) (by omega) using 2
          exact Subtype.ext (by convert (ht1_spec i hi).2.2; rfl)
      · intro i j hi hj hne heq
        have hset : ({P i (by omega), P (i + 1) (by omega)} : Finset _) =
            {P j (by omega), P (j + 1) (by omega)} := congrArg Subtype.val heq
        have hi_in : P i (by omega) ∈ ({P j (by omega), P (j + 1) (by omega)} : Finset _) :=
          hset ▸ Finset.mem_insert_self _ _
        have hi1_in : P (i + 1) (by omega) ∈ ({P j (by omega), P (j + 1) (by omega)} : Finset _) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [Finset.mem_insert, Finset.mem_singleton] at hi_in hi1_in
        rcases hi_in with h1 | h2
        · exact hne (by by_contra h'; exact hPinj i j (by omega) (by omega) h' h1)
        · rcases hi1_in with h3 | h4
          · have hij1 : i = j + 1 := by by_contra h'; exact hPinj i (j + 1) (by omega) (by omega) h' h2
            have hi1j : i + 1 = j := by by_contra h'; exact hPinj (i + 1) j (by omega) (by omega) h' h3
            omega
          · exact hne (by
              have : i + 1 = j + 1 := by by_contra h'; exact hPinj (i + 1) (j + 1) (by omega) (by omega) h' h4
              omega)
      · intro i hi
        exact ⟨P (i + 1) (by omega), Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩
      · simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨P 0 (by omega), Finset.mem_insert_self _ _, ?_⟩
        have h0eq : t1 0 (by omega) ⟨P 0 (by omega), Finset.mem_insert_self _ _⟩ = t 0 (by omega) :=
          (ht1_spec 0 (by omega)).2.1
        exact h0eq.symm ▸ hflat0
  obtain ⟨F_m2, P_m2, t_m2, ht_m2, hker_m2, hpure_m2, _, _, hflat_m2⟩ := hpath_lift (m - 2) le_rfl
  have hnotCLCk_m2 : ¬ IsCLCk R (m - 2) (cycleScenario m hm) (cycleEqIneqModel m hm) C₀ s₀ := by
    intro hCLCk
    have h0lt : 0 < m - 1 - (m - 2) := by omega
    have hnotCLC : ¬ IsCLC R (iterJoint (m - 2) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
        (iterJoint (m - 2) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2
        (P_m2 0 h0lt) (t_m2 0 h0lt) (ht_m2 0 h0lt) :=
      (not_isCLC_iff R _ _ _ _ _).mpr ⟨F_m2, hker_m2, hpure_m2 0 h0lt⟩
    exact hnotCLC (hCLCk (P_m2 0 h0lt) (t_m2 0 h0lt) (ht_m2 0 h0lt) hflat_m2)
  have hnotCSC_m2 : ¬ IsCSC R (iterJoint (m - 2) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).1
      (iterJoint (m - 2) ⟨cycleScenario m hm, cycleEqIneqModel m hm⟩).2 :=
    fun hCSC => hnotCLCk_m2 (fun P t ht _ => hCSC P t ht)
  exact ⟨hnotCLCk_m2, hCLCk_m1, hnotCSC_m2, hCSC_m1⟩

end CechCohomologyStabilization
