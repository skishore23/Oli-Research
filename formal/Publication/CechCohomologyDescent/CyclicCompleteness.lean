import Publication.CechCohomologyDescent.Core

namespace CechCohomologyDescent

open scoped BigOperators

/-!
# Universal Ring-Independent Completeness on Cyclic Covers (Part 1)

Strengthens Carù (`arXiv:1807.04203`, Theorem 7.5) from `R = ℤ/2ℤ` to **every** nontrivial
commutative ring `R` (`[CommRing R] [Nontrivial R]`):
for any finite connected measurement scenario whose intersection graph `I(M)` is a chordless
cycle of length `m ≥ 3`,
  `∀ C₀ s₀ ∈ 𝒮(C₀), LC(𝒮, s₀) ↔ CLC_R^{(m - 1)}(𝒮, s₀)`
and
  `SC(𝒮) ↔ CSC_R(𝒮^{(m - 1)})`.
-/

/-! ### Cyclic indexing arithmetic on `Fin m` (`m ≥ 3`) -/

/-- Advance by `d` steps around `Fin m` (`m ≥ 3`). -/
def cycAdd {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (d : ℕ) : Fin m :=
  ⟨(i.1 + d) % m, Nat.mod_lt _ (by omega)⟩

/-- Next index `(i + 1) mod m` around `Fin m` (`m ≥ 3`). -/
def cycNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  cycAdd hm i 1

lemma cycAdd_zero {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycAdd hm i 0 = i := by
  apply Fin.ext; simp [cycAdd, Nat.mod_eq_of_lt i.2]

lemma cycAdd_succ {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (d : ℕ) :
    cycAdd hm i (d + 1) = cycNext hm (cycAdd hm i d) := by
  apply Fin.ext
  simp only [cycAdd, cycNext, Nat.add_assoc, Nat.mod_add_mod]

lemma cycAdd_add {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (a b : ℕ) :
    cycAdd hm (cycAdd hm i a) b = cycAdd hm i (a + b) := by
  apply Fin.ext
  simp only [cycAdd, Nat.mod_add_mod, Nat.add_assoc]

lemma cycAdd_m {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycAdd hm i m = i := by
  apply Fin.ext
  simp [cycAdd, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma cycAdd_pred_next {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {n : ℕ} (hn : 1 ≤ n) :
    cycNext hm (cycAdd hm i (n - 1)) = cycAdd hm i n := by
  rw [← cycAdd_succ, Nat.sub_add_cancel hn]

lemma cycNext_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : i ≠ cycNext hm i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycNext, cycAdd] at hv
  by_cases hlt : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hEq : i.1 + 1 = m := by omega
    rw [hEq, Nat.mod_self] at hv; omega

lemma cycNext_inj {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (h : cycNext hm i = cycNext hm j) : i = j := by
  have hv := congrArg Fin.val h
  dsimp [cycNext, cycAdd] at hv
  apply Fin.ext
  by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
  · have : j.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at hv; omega
  · have : i.1 + 1 = m := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
  · omega

private lemma mod_eq_sub_of_ge {x m : ℕ} (hge : m ≤ x) (hlt : x < 2 * m) : x % m = x - m := by
  have h1 : x - m < m := by omega
  have h2 : (x - m) + m = x := by omega
  conv_lhs => rw [← h2]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]

lemma cycAdd_inj {m : ℕ} (hm : 3 ≤ m) (start : Fin m) {a b : ℕ}
    (ha : a < m) (hb : b < m) (h : cycAdd hm start a = cycAdd hm start b) : a = b := by
  have hv := congrArg Fin.val h
  dsimp [cycAdd] at hv
  by_cases h1 : start.1 + a < m <;> by_cases h2 : start.1 + b < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_ge (by omega) (by omega)] at hv; omega
  · rw [mod_eq_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [mod_eq_sub_of_ge (by omega) (by omega), mod_eq_sub_of_ge (by omega) (by omega)] at hv; omega

lemma cyc_adj_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m) ↔ (j = cycNext hm i ∨ i = cycNext hm j) := by
  constructor <;> rintro (h | h)
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)
  · exact Or.inl (congrArg Fin.val h)
  · exact Or.inr (congrArg Fin.val h)

lemma cycNext_ne_prev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext hm (cycNext hm i) ≠ i := by
  intro h
  have := cycAdd_inj hm i (a := 2) (b := 0) (by omega) (by omega)
    (by simpa [cycAdd_succ, cycAdd_zero] using h)
  omega

/-- A bundled cyclic indexing of `sc.M` by `Fin m` (`m ≥ 3`). -/
structure CyclicIndexing (sc : MeasScenario) (m : ℕ) where
  hm : 3 ≤ m
  e : Fin m ≃ Ctx sc
  inter_iff : ∀ i j : Fin m, i ≠ j →
    (((e i).1 ∩ (e j).1).Nonempty ↔ (j = cycNext hm i ∨ i = cycNext hm j))

lemma CyclicIndexing.card_eq {sc : MeasScenario} {m : ℕ} (idx : CyclicIndexing sc m) :
    sc.M.card = m := by
  have := Fintype.card_congr idx.e
  simp only [Fintype.card_fin, Fintype.card_coe] at this
  exact this.symm

/-- Lift a cyclic indexing `idx` of `sc` to a cyclic indexing of `jointScenario sc`, sending
`i ↦ {e i, e (i + 1)}`. -/
noncomputable def CyclicIndexing.step {sc : MeasScenario} {m : ℕ}
    (idx : CyclicIndexing sc m) : CyclicIndexing (jointScenario sc) m where
  hm := idx.hm
  e :=
    have hne1 : sc.M.card ≠ 1 := by have := idx.card_eq; have := idx.hm; omega
    let toFun : Fin m → Ctx (jointScenario sc) := fun i =>
      ⟨{(idx.e i : (jointScenario sc).X), idx.e (cycNext idx.hm i)},
        (mem_jointScenario_M_of_card_ne_one hne1).mpr
          ⟨idx.e i, idx.e (cycNext idx.hm i),
           fun h => cycNext_ne idx.hm i (idx.e.injective h),
           (idx.inter_iff i (cycNext idx.hm i) (cycNext_ne idx.hm i)).mpr (Or.inl rfl),
           rfl⟩⟩
    have hinj : Function.Injective toFun := by
      intro i j hij
      by_contra hne
      have hset : ({(idx.e i : (jointScenario sc).X), idx.e (cycNext idx.hm i)} :
          Finset (jointScenario sc).X) =
          {(idx.e j : (jointScenario sc).X), idx.e (cycNext idx.hm j)} :=
        congrArg Subtype.val hij
      have hmi : (idx.e i : (jointScenario sc).X) ∈
          ({(idx.e j : (jointScenario sc).X), idx.e (cycNext idx.hm j)} :
            Finset (jointScenario sc).X) :=
        hset ▸ Finset.mem_insert_self _ _
      have hmni : (idx.e (cycNext idx.hm i) : (jointScenario sc).X) ∈
          ({(idx.e j : (jointScenario sc).X), idx.e (cycNext idx.hm j)} :
            Finset (jointScenario sc).X) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hmi with h1 | h1
      · exact hne (idx.e.injective h1)
      · have hi : i = cycNext idx.hm j := idx.e.injective (Finset.mem_singleton.mp h1)
        rcases Finset.mem_insert.mp hmni with h2 | h2
        · have hj : cycNext idx.hm i = j := idx.e.injective h2
          exact cycNext_ne_prev idx.hm j (hi ▸ hj)
        · have h2' : cycNext idx.hm i = cycNext idx.hm j :=
            idx.e.injective (Finset.mem_singleton.mp h2)
          exact hne (cycNext_inj idx.hm h2')
    have hsurj : Function.Surjective toFun := by
      intro P
      obtain ⟨A, B, hAB, hinter, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one hne1).mp P.2
      obtain ⟨i, hiA⟩ := idx.e.surjective A
      obtain ⟨j, hjB⟩ := idx.e.surjective B
      have hij : i ≠ j := fun h => hAB (by rw [← hiA, ← hjB, h])
      have hadj := (idx.inter_iff i j hij).mp (by rwa [hiA, hjB])
      rcases hadj with rfl | rfl
      · refine ⟨i, Subtype.ext ?_⟩
        change ({(idx.e i : (jointScenario sc).X), idx.e (cycNext idx.hm i)} :
          Finset (jointScenario sc).X) = P.1
        rw [hiA, hjB]; exact hPeq.symm
      · refine ⟨j, Subtype.ext ?_⟩
        change ({(idx.e j : (jointScenario sc).X), idx.e (cycNext idx.hm j)} :
          Finset (jointScenario sc).X) = P.1
        rw [hjB, hiA]
        exact (Finset.pair_comm B A).trans hPeq.symm
    Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  inter_iff := by
    intro i j hij
    change (({(idx.e i : (jointScenario sc).X), idx.e (cycNext idx.hm i)} :
        Finset (jointScenario sc).X) ∩
      {(idx.e j : (jointScenario sc).X), idx.e (cycNext idx.hm j)}).Nonempty ↔ _
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_insert.mp hx.1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp hx.2 with h2 | h2
      · exact False.elim (hij (idx.e.injective (h1.symm.trans h2)))
      · have h2' : x = idx.e (cycNext idx.hm j) := Finset.mem_singleton.mp h2
        exact Or.inr (idx.e.injective (h1.symm.trans h2'))
      · have h1' : x = idx.e (cycNext idx.hm i) := Finset.mem_singleton.mp h1
        exact Or.inl (idx.e.injective (h2.symm.trans h1'))
      · have h1' : x = idx.e (cycNext idx.hm i) := Finset.mem_singleton.mp h1
        have h2' : x = idx.e (cycNext idx.hm j) := Finset.mem_singleton.mp h2
        exact False.elim (hij (cycNext_inj idx.hm (idx.e.injective (h1'.symm.trans h2'))))
    · rintro (rfl | rfl)
      · exact ⟨idx.e (cycNext idx.hm i), Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩
      · exact ⟨idx.e (cycNext idx.hm j), Finset.mem_inter.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

/-- The `k`-th iterated cyclic indexing on `(iterJoint k p).1`. -/
noncomputable def CyclicIndexing.iter {p : ModelPair} {m : ℕ}
    (idx : CyclicIndexing p.1 m) : (k : ℕ) → CyclicIndexing (iterJoint k p).1 m
  | 0 => idx
  | k + 1 => (idx.iter k).step

lemma CyclicIndexing.step_e_val {sc : MeasScenario} {m : ℕ}
    (idx : CyclicIndexing sc m) (i : Fin m) :
    (idx.step.e i).1 = ({(idx.e i : (jointScenario sc).X), idx.e (cycNext idx.hm i)} :
      Finset (jointScenario sc).X) := rfl

lemma CyclicIndexing.mem_step_left {sc : MeasScenario} {m : ℕ} (idx : CyclicIndexing sc m) (i : Fin m) :
    (idx.e i : (jointScenario sc).X) ∈ (idx.step.e i).1 :=
  Finset.mem_insert_self _ _

lemma CyclicIndexing.mem_step_right {sc : MeasScenario} {m : ℕ} (idx : CyclicIndexing sc m) (i : Fin m) :
    (idx.e (cycNext idx.hm i) : (jointScenario sc).X) ∈ (idx.step.e i).1 :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma CyclicIndexing.mem_step_right_of_eq {sc : MeasScenario} {m : ℕ}
    (idx : CyclicIndexing sc m) {j w : Fin m} (h : cycNext idx.hm j = w) :
    (idx.e w : (jointScenario sc).X) ∈ (idx.step.e j).1 :=
  h ▸ idx.mem_step_right j

/-- Key intersection identity: `e_{k+1}(i) ∩ e_{k+1}(i + 1) = {e_k(i + 1)}`. -/
lemma CyclicIndexing.mem_step_inter_next {sc : MeasScenario} {m : ℕ}
    (idx : CyclicIndexing sc m) (i : Fin m) {x : (jointScenario sc).X}
    (hx : x ∈ (idx.step.e i).1 ∩ (idx.step.e (cycNext idx.hm i)).1) :
    x = idx.e (cycNext idx.hm i) := by
  rw [Finset.mem_inter, idx.step_e_val i, idx.step_e_val (cycNext idx.hm i)] at hx
  rcases Finset.mem_insert.mp hx.1 with rfl | h1'
  · rcases Finset.mem_insert.mp hx.2 with h2' | h2'
    · exact False.elim (cycNext_ne idx.hm i (idx.e.injective h2'))
    · have h2'' : idx.e i = idx.e (cycNext idx.hm (cycNext idx.hm i)) :=
        Finset.mem_singleton.mp h2'
      exact False.elim (cycNext_ne_prev idx.hm i (idx.e.injective h2'').symm)
  · exact Finset.mem_singleton.mp h1'

lemma CyclicIndexing.mem_iter_succ_inter {p : ModelPair} {m : ℕ}
    (idx : CyclicIndexing p.1 m) (k : ℕ) (i : Fin m) {x : (iterJoint (k + 1) p).1.X}
    (hx : x ∈ ((idx.iter (k + 1)).e i).1 ∩ ((idx.iter (k + 1)).e (cycNext idx.hm i)).1) :
    x = (idx.iter k).e (cycNext idx.hm i) :=
  (idx.iter k).mem_step_inter_next i hx

/-- One-line consequence of `project_cocycle` on a cyclic indexing:
for any 0-cocycle `F` on `jointScenario sc`, its projection from `e_{k+1}(i)` to `e_k(i + 1)`
equals its projection from `e_{k+1}(i + 1)` to `e_k(i + 1)`. -/
lemma CyclicIndexing.proj_cycNext_eq (R : Type) [CommRing R] {sc : MeasScenario}
    {em : EmpiricalModel sc} {m : ℕ} (idx : CyclicIndexing sc m)
    {F : CechC0 R (jointScenario sc) (jointModel sc em)}
    (hF : F ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em))) (i : Fin m) :
    projJointFreeMod R sc em (idx.e (cycNext idx.hm i)) (idx.mem_step_right i) (F (idx.step.e i)) =
    projJointFreeMod R sc em (idx.e (cycNext idx.hm i)) (idx.mem_step_left (cycNext idx.hm i))
      (F (idx.step.e (cycNext idx.hm i))) := by
  obtain ⟨F₀, _, hmatch⟩ := project_cocycle R sc em hF
  rw [hmatch (idx.step.e i) (idx.e (cycNext idx.hm i)) (idx.mem_step_right i),
      hmatch (idx.step.e (cycNext idx.hm i)) (idx.e (cycNext idx.hm i))
        (idx.mem_step_left (cycNext idx.hm i))]

lemma CyclicIndexing.proj_of_eq (R : Type) [CommRing R] {sc : MeasScenario}
    {em : EmpiricalModel sc} {m : ℕ} (idx : CyclicIndexing sc m)
    {F : CechC0 R (jointScenario sc) (jointModel sc em)}
    (hF : F ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em)))
    {i w : Fin m} (hw : cycNext idx.hm i = w) :
    projJointFreeMod R sc em (idx.e w) (idx.mem_step_right_of_eq hw) (F (idx.step.e i)) =
    projJointFreeMod R sc em (idx.e w) (idx.mem_step_left w) (F (idx.step.e w)) := by
  subst hw
  exact idx.proj_cycNext_eq R hF i

lemma CyclicIndexing.iter_proj_cycNext_eq (R : Type) [CommRing R] {p : ModelPair}
    {m : ℕ} (idx : CyclicIndexing p.1 m) (k : ℕ)
    {F : CechC0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2}
    (hF : F ∈ LinearMap.ker (delta0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2)) (i : Fin m) :
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
      ((idx.iter k).e (cycNext idx.hm i)) ((idx.iter k).mem_step_right i)
      (F ((idx.iter (k + 1)).e i)) =
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
      ((idx.iter k).e (cycNext idx.hm i)) ((idx.iter k).mem_step_left (cycNext idx.hm i))
      (F ((idx.iter (k + 1)).e (cycNext idx.hm i))) :=
  (idx.iter k).proj_cycNext_eq R hF i

lemma CyclicIndexing.iter_proj_of_eq (R : Type) [CommRing R] {p : ModelPair}
    {m : ℕ} (idx : CyclicIndexing p.1 m) (k : ℕ)
    {F : CechC0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2}
    (hF : F ∈ LinearMap.ker (delta0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2))
    {i w : Fin m} (hw : cycNext idx.hm i = w) :
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
      ((idx.iter k).e w) ((idx.iter k).mem_step_right_of_eq hw)
      (F ((idx.iter (k + 1)).e i)) =
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
      ((idx.iter k).e w) ((idx.iter k).mem_step_left w)
      (F ((idx.iter (k + 1)).e w)) :=
  (idx.iter k).proj_of_eq R hF hw

private lemma iter_projJointFreeMod_eq_basis (R : Type) [CommRing R] {p : ModelPair} {k : ℕ}
    {P : Ctx (iterJoint (k + 1) p).1} {C : Ctx (iterJoint k p).1}
    (hC : (C : (iterJoint (k + 1) p).1.X) ∈ P.1)
    {v : FreeMod R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2 P.1}
    (t : {s : Section (iterJoint (k + 1) p).1 P.1 // s ∈ (iterJoint (k + 1) p).2.S P.1})
    (hv : v = basis R t) :
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2 C hC v =
    basis R ⟨evalJoint t.1 C hC, (mem_jointModel_S_X.mp t.2).1 ⟨C, hC⟩⟩ := by
  subst hv
  exact projJointFreeMod_basis R (iterJoint k p).1 (iterJoint k p).2 C hC t

private lemma cyclic_compatible_of_next {p : ModelPair} {m : ℕ}
    (idx : CyclicIndexing p.1 m) (k' : ℕ)
    (fk_idx : (i : Fin m) → Section (iterJoint (k' + 1) p).1 ((idx.iter (k' + 1)).e i).1)
    (hfk_mem : ∀ i : Fin m, fk_idx i ∈ (iterJoint (k' + 1) p).2.S ((idx.iter (k' + 1)).e i).1)
    (hfk_next : ∀ i : Fin m,
      evalJoint (fk_idx i) ((idx.iter k').e (cycNext idx.hm i)) ((idx.iter k').mem_step_right i) =
      evalJoint (fk_idx (cycNext idx.hm i)) ((idx.iter k').e (cycNext idx.hm i))
        ((idx.iter k').mem_step_left (cycNext idx.hm i))) :
    ∃ fk : (Q : Ctx (iterJoint (k' + 1) p).1) → Section (iterJoint (k' + 1) p).1 Q.1,
      IsCompatibleFamily (iterJoint (k' + 1) p).1 (iterJoint (k' + 1) p).2 fk ∧
      ∀ i : Fin m, fk ((idx.iter (k' + 1)).e i) = fk_idx i := by
  let e1 := (idx.iter (k' + 1)).e
  let fk : (Q : Ctx (iterJoint (k' + 1) p).1) → Section (iterJoint (k' + 1) p).1 Q.1 := fun Q =>
    (e1.apply_symm_apply Q) ▸ fk_idx (e1.symm Q)
  have hfk_e : ∀ i : Fin m, fk (e1 i) = fk_idx i := by
    intro i; dsimp [fk]
    have hsymm : e1.symm (e1 i) = i := e1.symm_apply_apply i
    generalize_proofs hp; revert hp; rw [hsymm]; intro _; rfl
  refine ⟨fk, ⟨fun Q => ?_, fun Q₁ Q₂ => ?_⟩, hfk_e⟩
  · obtain ⟨i, rfl⟩ := e1.surjective Q
    rw [hfk_e]; exact hfk_mem i
  · by_cases hEq : Q₁ = Q₂
    · subst hEq; rfl
    · by_cases hinter : (Q₁.1 ∩ Q₂.1).Nonempty
      · obtain ⟨i₁, rfl⟩ := e1.surjective Q₁
        obtain ⟨i₂, rfl⟩ := e1.surjective Q₂
        have hi12 : i₁ ≠ i₂ := fun h => hEq (congrArg e1 h)
        have hadj := ((idx.iter (k' + 1)).inter_iff i₁ i₂ hi12).mp hinter
        rcases hadj with rfl | rfl
        · funext x; rcases x with ⟨vx, hvx⟩
          have hvx_eq : vx = (idx.iter k').e (cycNext idx.hm i₁) :=
            idx.mem_iter_succ_inter k' i₁ hvx
          subst hvx_eq
          change evalJoint (fk (e1 i₁)) ((idx.iter k').e (cycNext idx.hm i₁)) _ =
            evalJoint (fk (e1 (cycNext idx.hm i₁))) ((idx.iter k').e (cycNext idx.hm i₁)) _
          rw [hfk_e, hfk_e]; exact hfk_next i₁
        · funext x; rcases x with ⟨vx, hvx⟩
          have hvx' : vx ∈ (e1 i₂).1 ∩ (e1 (cycNext idx.hm i₂)).1 :=
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvx).2, (Finset.mem_inter.mp hvx).1⟩
          have hvx_eq : vx = (idx.iter k').e (cycNext idx.hm i₂) :=
            idx.mem_iter_succ_inter k' i₂ hvx'
          subst hvx_eq
          change evalJoint (fk (e1 (cycNext idx.hm i₂))) ((idx.iter k').e (cycNext idx.hm i₂)) _ =
            evalJoint (fk (e1 i₂)) ((idx.iter k').e (cycNext idx.hm i₂)) _
          rw [hfk_e, hfk_e]; exact (hfk_next i₂).symm
      · funext x; exact False.elim (hinter ⟨x.1, x.2⟩)

/-! ### Main induction: arbitrary-ring `n`-partial families are standard -/

/-- For every nontrivial commutative ring `R`, every `n` with `1 ≤ n < m` and `n ≤ k + 1`,
every `n`-partial family from `start` to `w = start + n` is standard, witnessed by a total
family `g : (i : Fin m) → Section ... (e_{k+1} i)` (zero dependent casts on `sR`). -/
theorem cyclic_path_standard (R : Type) [CommRing R] [Nontrivial R]
    {p : ModelPair} {m : ℕ} (idx : CyclicIndexing p.1 m) :
    ∀ (n : ℕ) (hn1 : 1 ≤ n) (_ : n < m) (k : ℕ) (_ : n ≤ k + 1)
      (start w : Fin m) (hw : cycAdd idx.hm start n = w)
      (F : CechC0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2)
      (_ : F ∈ LinearMap.ker (delta0 R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2))
      (sL : {s : Section (iterJoint k p).1 ((idx.iter k).e start).1 //
              s ∈ (iterJoint k p).2.S ((idx.iter k).e start).1})
      (sR : {s : Section (iterJoint k p).1 ((idx.iter k).e w).1 //
              s ∈ (iterJoint k p).2.S ((idx.iter k).e w).1}),
      projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
        ((idx.iter k).e start) ((idx.iter k).mem_step_left start)
        (F ((idx.iter (k + 1)).e start)) = basis R sL →
      projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
        ((idx.iter k).e w)
        ((idx.iter k).mem_step_right_of_eq ((cycAdd_pred_next idx.hm start hn1).trans hw))
        (F ((idx.iter (k + 1)).e (cycAdd idx.hm start (n - 1)))) = basis R sR →
      ∃ g : (i : Fin m) → Section (iterJoint (k + 1) p).1 ((idx.iter (k + 1)).e i).1,
        (∀ r : ℕ, r < n →
          g (cycAdd idx.hm start r) ∈
            (iterJoint (k + 1) p).2.S ((idx.iter (k + 1)).e (cycAdd idx.hm start r)).1) ∧
        evalJoint (g start) ((idx.iter k).e start) ((idx.iter k).mem_step_left start) = sL.1 ∧
        evalJoint (g (cycAdd idx.hm start (n - 1))) ((idx.iter k).e w)
          ((idx.iter k).mem_step_right_of_eq ((cycAdd_pred_next idx.hm start hn1).trans hw)) = sR.1 ∧
        (∀ r : ℕ, r + 1 < n →
          evalJoint (g (cycAdd idx.hm start r))
            ((idx.iter k).e (cycNext idx.hm (cycAdd idx.hm start r)))
            ((idx.iter k).mem_step_right (cycAdd idx.hm start r)) =
          evalJoint (g (cycNext idx.hm (cycAdd idx.hm start r)))
            ((idx.iter k).e (cycNext idx.hm (cycAdd idx.hm start r)))
            ((idx.iter k).mem_step_left (cycNext idx.hm (cycAdd idx.hm start r)))) := by
  intro n
  induction n with
  | zero => intro h1; omega
  | succ n' ih =>
    intro hn1 hnlt k hnk start w hw F hFker sL sR hFL hFR
    by_cases hn0 : n' = 0
    · -- Base case: n = 1. Apply 3-line functoriality lemma `one_partial_standard`!
      subst hn0
      have hws : cycNext idx.hm start = w := by
        simpa [cycNext] using hw
      subst hws
      have hFR' : projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
          ((idx.iter k).e (cycNext idx.hm start)) ((idx.iter k).mem_step_right start)
          (F ((idx.iter (k + 1)).e start)) = basis R sR := by
        have hstep : ∀ (v : Fin m) (hv : v = start)
            (hmem : ((idx.iter k).e (cycNext idx.hm start) : (iterJoint (k + 1) p).1.X) ∈
              ((idx.iter (k + 1)).e v).1),
            projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
              ((idx.iter k).e (cycNext idx.hm start)) hmem (F ((idx.iter (k + 1)).e v)) = basis R sR →
            projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2
              ((idx.iter k).e (cycNext idx.hm start)) ((idx.iter k).mem_step_right start)
              (F ((idx.iter (k + 1)).e start)) = basis R sR := by
          intro v hv hmem h; subst hv; exact h
        exact hstep (cycAdd idx.hm start (0 + 1 - 1)) (cycAdd_zero idx.hm start) _ hFR
      have hagree := one_partial_standard R (iterJoint k p).1 (iterJoint k p).2
        ((idx.iter k).mem_step_left start) ((idx.iter k).mem_step_right start)
        (F ((idx.iter (k + 1)).e start)) sL sR hFL hFR'
      have hne : (idx.iter k).e start ≠ (idx.iter k).e (cycNext idx.hm start) :=
        fun h => cycNext_ne idx.hm start ((idx.iter k).e.injective h)
      obtain ⟨t, ht_mem, htL, htR⟩ := mk_pair_joint_mem hne sL.1 sL.2 sR.1 sR.2 hagree.symm
      let t' : Section (iterJoint (k + 1) p).1 ((idx.iter (k + 1)).e start).1 := t
      let g : (i : Fin m) → Section (iterJoint (k + 1) p).1 ((idx.iter (k + 1)).e i).1 := fun i =>
        if h : i = start then h.symm ▸ t'
        else Classical.choose ((iterJoint (k + 1) p).2.nonempty_ctx _ ((idx.iter (k + 1)).e i).2)
      have hg_start : g start = t' := dite_eq_left_iff.mpr fun h => False.elim (h rfl)
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hr0 : r = 0 := by omega
        subst hr0; rw [cycAdd_zero, hg_start]; exact ht_mem
      · rw [hg_start]; exact htL
      · have hstep : ∀ (v : Fin m) (hv : v = start)
            (hmem : ((idx.iter k).e (cycNext idx.hm start) : (iterJoint (k + 1) p).1.X) ∈
              ((idx.iter (k + 1)).e v).1),
            evalJoint (g v) ((idx.iter k).e (cycNext idx.hm start)) hmem = sR.1 := by
          intro v hv hmem; subst hv; rw [hg_start]; exact htR
        exact hstep (cycAdd idx.hm start (0 + 1 - 1)) (cycAdd_zero idx.hm start) _
      · intro r hr; omega
    · -- Inductive step: n = n' + 1 ≥ 2, so k ≥ 1 (write k = k' + 1).
      have hn'pos : 1 ≤ n' := by omega
      cases k with
      | zero => omega
      | succ k' =>
        let idxK := idx.iter (p := p) k'
        let idxK1 := idx.iter (p := p) (k' + 1)
        let idxK2 := idx.iter (p := p) (k' + 2)
        obtain ⟨F', hF'ker, hF'match⟩ :=
          project_cocycle R (iterJoint (k' + 1) p).1 (iterJoint (k' + 1) p).2 hFker
        have hF'_start : F' (idxK1.e start) = basis R sL := by
          rw [← hF'match (idxK2.e start) (idxK1.e start) (idxK1.mem_step_left start)]
          exact hFL
        have hw_last : cycNext idx.hm (cycAdd idx.hm start n') = w :=
          (cycAdd_pred_next idx.hm start hn1).trans hw
        have hF'_w : F' (idxK1.e w) = basis R sR := by
          rw [← hF'match (idxK2.e (cycAdd idx.hm start n')) (idxK1.e w)
                (idxK1.mem_step_right_of_eq hw_last)]
          exact hFR
        let start1 : Fin m := cycNext idx.hm start
        have hw1 : cycAdd idx.hm start1 n' = w := by
          rw [← hw]; dsimp [start1, cycNext]; rw [cycAdd_add]; congr 1; omega
        -- Boundary sections sL' at start1 and sR' at w (zero casts!).
        let sL' : {s : Section (iterJoint k' p).1 (idxK.e start1).1 //
            s ∈ (iterJoint k' p).2.S (idxK.e start1).1} :=
          ⟨evalJoint sL.1 (idxK.e start1) (idxK.mem_step_right start),
           (mem_jointModel_S_X.mp sL.2).1 ⟨idxK.e start1, idxK.mem_step_right start⟩⟩
        let sR' : {s : Section (iterJoint k' p).1 (idxK.e w).1 //
            s ∈ (iterJoint k' p).2.S (idxK.e w).1} :=
          ⟨evalJoint sR.1 (idxK.e w) (idxK.mem_step_left w),
           (mem_jointModel_S_X.mp sR.2).1 ⟨idxK.e w, idxK.mem_step_left w⟩⟩
        have hF'L : projJointFreeMod R (iterJoint k' p).1 (iterJoint k' p).2
            (idxK.e start1) (idxK.mem_step_left start1) (F' (idxK1.e start1)) = basis R sL' :=
          (idx.iter_proj_cycNext_eq R k' hF'ker start).symm.trans
            (iter_projJointFreeMod_eq_basis R (p := p) (k := k')
              (idxK.mem_step_right start) sL hF'_start)
        have hF'R : projJointFreeMod R (iterJoint k' p).1 (iterJoint k' p).2
            (idxK.e w)
            (idxK.mem_step_right_of_eq ((cycAdd_pred_next idx.hm start1 hn'pos).trans hw1))
            (F' (idxK1.e (cycAdd idx.hm start1 (n' - 1)))) = basis R sR' :=
          (idx.iter_proj_of_eq R k' hF'ker ((cycAdd_pred_next idx.hm start1 hn'pos).trans hw1)).trans
            (iter_projJointFreeMod_eq_basis R (p := p) (k := k')
              (idxK.mem_step_left w) sR hF'_w)
        -- Apply IH at length n' and depth k' + 1!
        obtain ⟨u, hu_mem, huL, huR, huCompat⟩ :=
          ih hn'pos (by omega) k' (by omega) start1 w hw1 F' hF'ker sL' sR' hF'L hF'R
        -- Total level-(k'+1) sequence: start ↦ sL, w ↦ sR, interior ↦ u!
        have hstart_ne_w : start ≠ w := by
          intro h
          have := cycAdd_inj idx.hm start (a := 0) (b := n' + 1) (by omega) hnlt
            ((cycAdd_zero idx.hm start).trans (h.trans hw.symm))
          omega
        let seq : (i : Fin m) → Section (iterJoint (k' + 1) p).1 (idxK1.e i).1 := fun i =>
          if h0 : i = start then h0.symm ▸ sL.1
          else if hlast : i = w then hlast.symm ▸ sR.1
          else u i
        have hseq_start : seq start = sL.1 := by simp [seq]
        have hseq_w : seq w = sR.1 := by simp [seq, hstart_ne_w.symm]
        have hseq_mid : ∀ r : ℕ, r < n' →
            seq (cycAdd idx.hm start (r + 1)) = u (cycAdd idx.hm start (r + 1)) := by
          intro r hr
          have hne0 : cycAdd idx.hm start (r + 1) ≠ start := by
            intro h
            have := cycAdd_inj idx.hm start (a := r + 1) (b := 0) (by omega) (by omega)
              (h.trans (cycAdd_zero idx.hm start).symm)
            omega
          have hne1 : cycAdd idx.hm start (r + 1) ≠ w := by
            intro h
            have := cycAdd_inj idx.hm start (a := r + 1) (b := n' + 1) (by omega) hnlt
              (h.trans hw.symm)
            omega
          simp [seq, hne0, hne1]
        have hseq_mem : ∀ r : ℕ, r ≤ n' + 1 →
            seq (cycAdd idx.hm start r) ∈ (iterJoint (k' + 1) p).2.S (idxK1.e (cycAdd idx.hm start r)).1 := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0; rw [cycAdd_zero, hseq_start]; exact sL.2
          · by_cases hrl : r = n' + 1
            · rw [hrl, hw, hseq_w]; exact sR.2
            · have hr' : r = (r - 1) + 1 := by omega
              rw [hr', hseq_mid (r - 1) (by omega)]
              have hEq : cycAdd idx.hm start ((r - 1) + 1) = cycAdd idx.hm start1 (r - 1) := by
                dsimp [start1, cycNext]; rw [cycAdd_add]; congr 1; omega
              rw [hEq]
              exact hu_mem (r - 1) (by omega)
        have hseq_compat : ∀ r : ℕ, r < n' + 1 →
            evalJoint (seq (cycAdd idx.hm start r))
              (idxK.e (cycNext idx.hm (cycAdd idx.hm start r)))
              (idxK.mem_step_right (cycAdd idx.hm start r)) =
            evalJoint (seq (cycNext idx.hm (cycAdd idx.hm start r)))
              (idxK.e (cycNext idx.hm (cycAdd idx.hm start r)))
              (idxK.mem_step_left (cycNext idx.hm (cycAdd idx.hm start r))) := by
          intro r hr
          by_cases hr0 : r = 0
          · subst hr0
            rw [cycAdd_zero, hseq_start]
            change evalJoint sL.1 (idxK.e start1) (idxK.mem_step_right start) =
              evalJoint (seq (cycAdd idx.hm start 1)) (idxK.e start1) (idxK.mem_step_left start1)
            rw [hseq_mid 0 (by omega)]
            exact huL.symm
          · by_cases hrl : r = n'
            · rw [hrl]
              have hmid : seq (cycAdd idx.hm start n') = u (cycAdd idx.hm start n') := by
                have := hseq_mid (n' - 1) (by omega)
                rwa [show n' - 1 + 1 = n' by omega] at this
              have hEq_n' : cycAdd idx.hm start n' = cycAdd idx.hm start1 (n' - 1) := by
                dsimp [start1, cycNext]; rw [cycAdd_add]; congr 1; omega
              rw [hmid]
              have hgoal : ∀ (v : Fin m) (hv : cycNext idx.hm (cycAdd idx.hm start n') = v),
                  evalJoint (u (cycAdd idx.hm start n')) (idxK.e v) (idxK.mem_step_right_of_eq hv) =
                  evalJoint (seq v) (idxK.e v) (idxK.mem_step_left v) := by
                intro v hv
                have hvw : v = w := hv.symm.trans hw_last
                revert hv
                rw [hvw]
                intro _
                rw [hseq_w]
                dsimp only [idxK, sR'] at huR ⊢
                have hstep : ∀ (a b : Fin m) (hab : a = b)
                    (ha : ((idx.iter k').e w : (iterJoint (k' + 1) p).1.X) ∈
                      ((idx.iter (k' + 1)).e a).1)
                    (hb : ((idx.iter k').e w : (iterJoint (k' + 1) p).1.X) ∈
                      ((idx.iter (k' + 1)).e b).1),
                    evalJoint (u a) ((idx.iter k').e w) ha = evalJoint (u b) ((idx.iter k').e w) hb := by
                  intro a b hab ha hb; subst hab; rfl
                exact (hstep _ _ hEq_n' _ _).trans huR
              exact hgoal _ rfl
            · have h1 : seq (cycAdd idx.hm start r) = u (cycAdd idx.hm start r) := by
                have := hseq_mid (r - 1) (by omega)
                rwa [show r - 1 + 1 = r by omega] at this
              have h2 : seq (cycNext idx.hm (cycAdd idx.hm start r)) =
                  u (cycNext idx.hm (cycAdd idx.hm start r)) := by
                rw [← cycAdd_succ]
                exact hseq_mid r (by omega)
              rw [h1, h2]
              have hEq : cycAdd idx.hm start r = cycAdd idx.hm start1 (r - 1) := by
                dsimp [start1, cycNext]; rw [cycAdd_add]; congr 1; omega
              rw [hEq]
              exact huCompat (r - 1) (by omega)
        -- Glue consecutive pairs (seq (start + r), seq (start + r + 1)) into g!
        have hpair : ∀ r : ℕ, r < n' + 1 →
            ∃ t : Section (iterJoint (k' + 2) p).1 (idxK2.e (cycAdd idx.hm start r)).1,
              t ∈ (iterJoint (k' + 2) p).2.S (idxK2.e (cycAdd idx.hm start r)).1 ∧
              evalJoint t (idxK1.e (cycAdd idx.hm start r))
                (idxK1.mem_step_left (cycAdd idx.hm start r)) = seq (cycAdd idx.hm start r) ∧
              evalJoint t (idxK1.e (cycNext idx.hm (cycAdd idx.hm start r)))
                (idxK1.mem_step_right (cycAdd idx.hm start r)) =
                seq (cycNext idx.hm (cycAdd idx.hm start r)) := by
          intro r hr
          let i := cycAdd idx.hm start r
          have hne : idxK1.e i ≠ idxK1.e (cycNext idx.hm i) :=
            fun h => cycNext_ne idx.hm i (idxK1.e.injective h)
          have hmi : seq i ∈ (iterJoint (k' + 1) p).2.S (idxK1.e i).1 := hseq_mem r (by omega)
          have hmni : seq (cycNext idx.hm i) ∈
              (iterJoint (k' + 1) p).2.S (idxK1.e (cycNext idx.hm i)).1 := by
            rw [show cycNext idx.hm i = cycAdd idx.hm start (r + 1) from (cycAdd_succ idx.hm start r).symm]
            exact hseq_mem (r + 1) (by omega)
          have hag : restrictSec Finset.inter_subset_right (seq (cycNext idx.hm i)) =
              restrictSec Finset.inter_subset_left (seq i) := by
            funext z
            rcases z with ⟨vz, hvz⟩
            have hvz_eq : vz = idxK.e (cycNext idx.hm i) :=
              idx.mem_iter_succ_inter k' i hvz
            subst hvz_eq
            exact (hseq_compat r hr).symm
          exact mk_pair_joint_mem hne (seq i) hmi (seq (cycNext idx.hm i)) hmni hag
        -- Total function g : (i : Fin m) → Section ... (idxK2.e i).1.
        let dist (i : Fin m) : ℕ := (i.1 + m - start.1) % m
        have hdist_lt : ∀ i : Fin m, dist i < m := fun i => Nat.mod_lt _ (by omega)
        have hadd_dist : ∀ i : Fin m, cycAdd idx.hm start (dist i) = i := by
          intro i; apply Fin.ext; dsimp [cycAdd, dist]
          rw [Nat.add_mod_mod, show start.1 + (i.1 + m - start.1) = i.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hdist_add : ∀ r : ℕ, r < m → dist (cycAdd idx.hm start r) = r := by
          intro r hr
          exact cycAdd_inj idx.hm start (hdist_lt _) hr (hadd_dist _)
        let g : (i : Fin m) → Section (iterJoint (k' + 2) p).1 (idxK2.e i).1 := fun i =>
          if h : dist i < n' + 1 then
            (hadd_dist i) ▸ Classical.choose (hpair (dist i) h)
          else
            Classical.choose ((iterJoint (k' + 2) p).2.nonempty_ctx _ (idxK2.e i).2)
        have hg_at : ∀ (r : ℕ) (hr : r < n' + 1),
            g (cycAdd idx.hm start r) = Classical.choose (hpair r hr) := by
          intro r hr
          have hd : dist (cycAdd idx.hm start r) = r := hdist_add r (by omega)
          have hlt' : dist (cycAdd idx.hm start r) < n' + 1 := by omega
          dsimp [g]
          simp only [hlt', ↓reduceDIte]
          have hstep : ∀ (a : ℕ) (ha : a = r) (halt : a < n' + 1)
              (heq : cycAdd idx.hm start a = cycAdd idx.hm start r),
              heq ▸ Classical.choose (hpair a halt) = Classical.choose (hpair r hr) := by
            intro a ha halt heq; subst a; rfl
          exact hstep _ hd hlt' _
        refine ⟨g, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rw [hg_at r hr]
          exact (Classical.choose_spec (hpair r hr)).1
        · have h0 := (Classical.choose_spec (hpair 0 (by omega))).2.1
          have hstep : ∀ (v : Fin m) (hv : cycAdd idx.hm start 0 = v),
              evalJoint (g v) (idxK1.e v) (idxK1.mem_step_left v) = seq v := by
            intro v hv; subst v; rw [hg_at 0 (by omega)]; exact h0
          exact (hstep start (cycAdd_zero idx.hm start)).trans hseq_start
        · have hstep : ∀ (r : ℕ) (hr : r = n') (v : Fin m)
              (hv : cycNext idx.hm (cycAdd idx.hm start r) = v)
              (hmem : (idxK1.e v : (iterJoint (k' + 2) p).1.X) ∈ (idxK2.e (cycAdd idx.hm start r)).1),
              evalJoint (g (cycAdd idx.hm start r)) (idxK1.e v) hmem = seq v := by
            intro r hr v hv hmem
            subst r; subst v
            rw [hg_at n' (by omega)]
            exact (Classical.choose_spec (hpair n' (by omega))).2.2
          exact (hstep (n' + 1 - 1) (Nat.add_sub_cancel n' 1) w
            ((cycAdd_pred_next idx.hm start hn1).trans hw) _).trans hseq_w
        · intro r hr
          rw [hg_at r (by omega)]
          have h1 := (Classical.choose_spec (hpair r (by omega))).2.2
          have h2 := (Classical.choose_spec (hpair (r + 1) hr)).2.1
          have hnext : cycNext idx.hm (cycAdd idx.hm start r) = cycAdd idx.hm start (r + 1) :=
            (cycAdd_succ idx.hm start r).symm
          have hstep : ∀ (v : Fin m) (hv : cycAdd idx.hm start (r + 1) = v),
              evalJoint (g v) (idxK1.e v) (idxK1.mem_step_left v) = seq v := by
            intro v hv; subst v; rw [hg_at (r + 1) hr]; exact h2
          exact h1.trans (hstep (cycNext idx.hm (cycAdd idx.hm start r)) hnext.symm).symm

/-! ### Part 1: Universal Ring-Independent Completeness on Cyclic Covers -/

/-- **Part 1 — Universal Ring-Independent Completeness on Cyclic Covers**
(generalizing Carù `arXiv:1807.04203`, Theorem 7.5 from `ℤ/2ℤ` to every nontrivial commutative ring `R`). -/
theorem part1_cyclic_completeness (R : Type) [CommRing R] [Nontrivial R]
    (sc : MeasScenario) (em : EmpiricalModel sc) (hcyc : IsCyclicScenario sc) :
    (∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 →
      (IsLC sc em C₀ s₀ ↔ IsCLCk R (sc.M.card - 1) sc em C₀ s₀)) ∧
    (IsSC sc em ↔
     IsCSC R (iterJoint (sc.M.card - 1) ⟨sc, em⟩).1
             (iterJoint (sc.M.card - 1) ⟨sc, em⟩).2) := by
  obtain ⟨m, hm, e, he⟩ := hcyc
  let idx : CyclicIndexing sc m :=
    ⟨hm, e, fun i j hij => (he i j hij).trans (cyc_adj_iff hm i j)⟩
  have hcard : sc.M.card = m := idx.card_eq
  -- Main completeness step at k' + 1 = m - 1 (where k' = m - 2):
  have hcomplete : ∀ (k' : ℕ), k' + 1 = m - 1 →
      ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1),
        ¬ IsCLCk R (k' + 1) sc em C₀ s₀ → ¬ IsLC sc em C₀ s₀ := by
    intro k' hk' C₀ s₀ hnot
    unfold IsCLCk at hnot
    push Not at hnot
    obtain ⟨P, t, ht, hflat, hnotCLC⟩ := hnot
    rw [not_isCLC_iff] at hnotCLC
    obtain ⟨F, hFker, hFP⟩ := hnotCLC
    let idxK := idx.iter (p := ⟨sc, em⟩) k'
    let idxK1 := idx.iter (p := ⟨sc, em⟩) (k' + 1)
    obtain ⟨j, rfl⟩ := idxK1.e.surjective P
    let start : Fin m := cycNext idx.hm j
    let sL : {s : Section (iterJoint k' ⟨sc, em⟩).1 (idxK.e start).1 //
        s ∈ (iterJoint k' ⟨sc, em⟩).2.S (idxK.e start).1} :=
      ⟨evalJoint t (idxK.e start) (idxK.mem_step_right j),
       (mem_jointModel_S_X.mp ht).1 ⟨idxK.e start, idxK.mem_step_right j⟩⟩
    have hadd_end : cycAdd idx.hm start (m - 1) = j := by
      dsimp [start, cycNext]; rw [cycAdd_add, show 1 + (m - 1) = m by omega, cycAdd_m]
    let sR : {s : Section (iterJoint k' ⟨sc, em⟩).1 (idxK.e j).1 //
        s ∈ (iterJoint k' ⟨sc, em⟩).2.S (idxK.e j).1} :=
      ⟨evalJoint t (idxK.e j) (idxK.mem_step_left j),
       (mem_jointModel_S_X.mp ht).1 ⟨idxK.e j, idxK.mem_step_left j⟩⟩
    have hFL : projJointFreeMod R (iterJoint k' ⟨sc, em⟩).1 (iterJoint k' ⟨sc, em⟩).2
        (idxK.e start) (idxK.mem_step_left start) (F (idxK1.e start)) = basis R sL :=
      (idx.iter_proj_cycNext_eq R (p := ⟨sc, em⟩) k' hFker j).symm.trans
        (iter_projJointFreeMod_eq_basis R (p := ⟨sc, em⟩) (k := k')
          (idxK.mem_step_right j) ⟨t, ht⟩ hFP)
    have hFR : projJointFreeMod R (iterJoint k' ⟨sc, em⟩).1 (iterJoint k' ⟨sc, em⟩).2
        (idxK.e j)
        (idxK.mem_step_right_of_eq ((cycAdd_pred_next idx.hm start (by omega)).trans hadd_end))
        (F (idxK1.e (cycAdd idx.hm start (m - 1 - 1)))) = basis R sR :=
      (idx.iter_proj_of_eq R (p := ⟨sc, em⟩) k' hFker
          ((cycAdd_pred_next idx.hm start (by omega)).trans hadd_end)).trans
        (iter_projJointFreeMod_eq_basis R (p := ⟨sc, em⟩) (k := k')
          (idxK.mem_step_left j) ⟨t, ht⟩ hFP)
    obtain ⟨g, hg_mem, hgL, hgR, hgCompat⟩ :=
      cyclic_path_standard R (p := ⟨sc, em⟩) idx (m - 1) (by omega) (by omega)
        k' (by omega) start j hadd_end F hFker sL sR hFL hFR
    -- Glue g on Fin m \ {j} with t at j to form a full compatible family fk!
    let fk_idx : (i : Fin m) → Section (iterJoint (k' + 1) ⟨sc, em⟩).1 (idxK1.e i).1 := fun i =>
      if h : i = j then h.symm ▸ t else g i
    have hfk_j : fk_idx j = t := by simp [fk_idx]
    have hfk_ne : ∀ i : Fin m, i ≠ j → fk_idx i = g i := fun i hi => by simp [fk_idx, hi]
    let dist (i : Fin m) : ℕ := (i.1 + m - start.1) % m
    have hdist_lt : ∀ i : Fin m, dist i < m := fun i => Nat.mod_lt _ (by omega)
    have hadd_dist : ∀ i : Fin m, cycAdd idx.hm start (dist i) = i := by
      intro i; apply Fin.ext; dsimp [cycAdd, dist]
      rw [Nat.add_mod_mod, show start.1 + (i.1 + m - start.1) = i.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hdist_j : ∀ i : Fin m, dist i = m - 1 ↔ i = j := by
      intro i; constructor
      · intro hd; rw [← hadd_dist i, hd, hadd_end]
      · intro hij; subst i
        exact cycAdd_inj idx.hm start (hdist_lt j) (by omega) ((hadd_dist j).trans hadd_end.symm)
    have hfk_mem : ∀ i : Fin m, fk_idx i ∈ (iterJoint (k' + 1) ⟨sc, em⟩).2.S (idxK1.e i).1 := by
      intro i
      by_cases hij : i = j
      · subst i; rw [hfk_j]; exact ht
      · rw [hfk_ne i hij, ← hadd_dist i]
        have hd : dist i < m - 1 := by
          have h1 := hdist_lt i
          have h2 : dist i ≠ m - 1 := fun h => hij ((hdist_j i).mp h)
          omega
        exact hg_mem (dist i) hd
    have hfk_next : ∀ i : Fin m,
        evalJoint (fk_idx i) (idxK.e (cycNext idx.hm i)) (idxK.mem_step_right i) =
        evalJoint (fk_idx (cycNext idx.hm i)) (idxK.e (cycNext idx.hm i))
          (idxK.mem_step_left (cycNext idx.hm i)) := by
      intro i
      by_cases hij : i = j
      · subst i
        rw [hfk_j, hfk_ne start (cycNext_ne idx.hm j).symm]
        exact hgL.symm
      · rw [hfk_ne i hij]
        by_cases hnij : cycNext idx.hm i = j
        · have hi_eq : i = cycAdd idx.hm start (m - 1 - 1) :=
            cycNext_inj idx.hm (hnij.trans ((cycAdd_pred_next idx.hm start (by omega)).trans hadd_end).symm)
          have hgoal : ∀ (v : Fin m) (hv : cycNext idx.hm i = v),
              evalJoint (g i) (idxK.e v) (idxK.mem_step_right_of_eq hv) =
              evalJoint (fk_idx v) (idxK.e v) (idxK.mem_step_left v) := by
            intro v hv
            have hvj : v = j := hv.symm.trans hnij
            subst hvj
            rw [hfk_j]
            subst hi_eq
            exact hgR
          exact hgoal _ rfl
        · rw [hfk_ne (cycNext idx.hm i) hnij]
          have hd_lt : dist i + 1 < m - 1 := by
            have h1 := hdist_lt i
            have h2 : dist i ≠ m - 1 := fun h => hij ((hdist_j i).mp h)
            have h3 : dist i ≠ m - 2 := by
              intro h
              apply hnij
              rw [← hadd_dist i, h, ← cycAdd_succ, show m - 2 + 1 = m - 1 by omega, hadd_end]
            omega
          have hc := hgCompat (dist i) hd_lt
          rwa [hadd_dist i] at hc
    -- Transport fk_idx across idxK1.e : Fin m ≃ Ctx (iterJoint (k' + 1) ⟨sc, em⟩).1.
    obtain ⟨fk, hfk_compat, hfk_e⟩ :=
      cyclic_compatible_of_next (p := ⟨sc, em⟩) idx k' fk_idx hfk_mem hfk_next
    have hfkP : fk (idxK1.e j) = t := by rw [hfk_e, hfk_j]
    obtain ⟨f, hf_compat, hf_flat⟩ := compatible_descend_iter (k' + 1) hfk_compat
    refine not_not.mpr ⟨f, hf_compat, ?_⟩
    rw [← hfkP] at hflat
    exact hf_flat (idxK1.e j) ⟨C₀, s₀⟩ hflat
  have hLC : ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 →
      (IsLC sc em C₀ s₀ ↔ IsCLCk R (sc.M.card - 1) sc em C₀ s₀) := by
    intro C₀ s₀ _
    have hm1 : sc.M.card - 1 = (m - 2) + 1 := by omega
    rw [hm1]
    exact ⟨fun h => by_contra fun hnot => hcomplete (m - 2) (by omega) C₀ s₀ hnot h,
      isCLCk_implies_isLC R ((m - 2) + 1)⟩
  refine ⟨hLC, ?_⟩
  constructor
  · intro hSC P t ht
    by_contra hnotCLC
    obtain ⟨⟨x, hx⟩, hmem⟩ := flatten_nonempty_and_mem (sc.M.card - 1) P t ht
    have hnotCLCk : ¬ IsCLCk R (sc.M.card - 1) sc em x.1 x.2 :=
      fun h => hnotCLC (h P t ht hx)
    have hnotLC : ¬ IsLC sc em x.1 x.2 :=
      fun h => hnotCLCk ((hLC x.1 x.2 (hmem x hx)).mp h)
    exact hnotLC (hSC x.1 x.2 (hmem x hx))
  · exact isCSC_iterJoint_implies_isSC R (sc.M.card - 1)

end CechCohomologyDescent
