import Publication.CechCohomologyDescent.Core

namespace CechCohomologyDescent

open scoped BigOperators

/-!
# Higher-Dimensional Sharpness Witness `M_paw` (Part 5)

Proves Part 5 of `CechCohomologyDescent.statement`:
on the 4-context paw-intersection hypergraph
  `M_paw = {{0, 1, 3}, {1, 2}, {2, 0}, {3, 4}}`
over `X = Fin 5`:
1. `M_paw` is **not** cyclic (`I(M_paw)` is the paw graph, since `{0, 1, 3}` meets all 3 other
   contexts).
2. `M_paw` admits a strongly contextual empirical model (with `O = fun _ => Fin 3`), hence is not
   Vorob'ev-acyclic.
3. Nevertheless, for **every** nontrivial commutative ring `R`, every finite outcome assignment `O`,
   and every empirical model `em` on `M_paw`, iterated Čech cohomology is complete at depth `k = 3`:
     `∀ C₀ s₀ ∈ em.S C₀, LC(em, s₀) ↔ CLC_R^{(3)}(em, s₀)`
   and
     `SC(em) ↔ CSC_R(em^{(3)})`.
-/

/-! ### Abstract pigeonhole lemmas on iterated joint scenarios (zero `whnf` unfolding!) -/

private lemma card_ne_one_of_two_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : s.card ≠ 1 := by
  intro hcard
  have hle : ({a, b} : Finset α).card ≤ s.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']; exact hb
  rw [Finset.card_pair hne, hcard] at hle
  omega

/-- Abstract depth-2 `card ≠ 1` lemma (takes `S1` as an opaque variable so `jointScenario` is never
unfolded during `DecidableEq` synthesis). -/
private lemma abstract_joint_card_ne_one (S1 : MeasScenario) (hcard1 : S1.M.card ≠ 1)
    {a b c : Ctx S1} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : (a.1 ∩ b.1).Nonempty) (h2 : (b.1 ∩ c.1).Nonempty) :
    (jointScenario S1).M.card ≠ 1 := by
  let Q1 : Finset (jointScenario S1).X := {a, b}
  let Q2 : Finset (jointScenario S1).X := {b, c}
  have hQ1 : Q1 ∈ (jointScenario S1).M :=
    (mem_jointScenario_M_of_card_ne_one hcard1).mpr ⟨a, b, hab, h1, rfl⟩
  have hQ2 : Q2 ∈ (jointScenario S1).M :=
    (mem_jointScenario_M_of_card_ne_one hcard1).mpr ⟨b, c, hbc, h2, rfl⟩
  have hne : Q1 ≠ Q2 := by
    intro h
    have hm : (a : (jointScenario S1).X) ∈ Q2 := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h' | h'
    · exact hab h'
    · exact hac (Finset.mem_singleton.mp h')
  exact card_ne_one_of_two_mem hQ1 hQ2 hne

/-- Abstract depth-3 union-card-3 lemma: any context `P ∈ (jointScenario (jointScenario S1)).M`
splits as `P = {Q₁, Q₂}` with `(Q₁ ∪ Q₂).card = 3` in `S1.M`. -/
private lemma abstract_depth3_union_card_three (S1 : MeasScenario)
    (hcard1 : S1.M.card ≠ 1) (hcard2 : (jointScenario S1).M.card ≠ 1)
    (P : Ctx (jointScenario (jointScenario S1))) :
    ∃ (Q₁ Q₂ : Ctx (jointScenario S1)),
      (Q₁ : (jointScenario (jointScenario S1)).X) ∈ P.1 ∧
      (Q₂ : (jointScenario (jointScenario S1)).X) ∈ P.1 ∧
      (Q₁.1 ∪ Q₂.1).card = 3 := by
  obtain ⟨Q₁, Q₂, hQne, ⟨E₀, hE₀⟩, hPeq⟩ :=
    (mem_jointScenario_M_of_card_ne_one hcard2).mp P.2
  have hQ₁P : (Q₁ : (jointScenario (jointScenario S1)).X) ∈ P.1 := by
    rw [hPeq]; exact Finset.mem_insert_self _ _
  have hQ₂P : (Q₂ : (jointScenario (jointScenario S1)).X) ∈ P.1 := by
    rw [hPeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨A₁, B₁, hAB₁, _, hQ₁eq⟩ := (mem_jointScenario_M_of_card_ne_one hcard1).mp Q₁.2
  obtain ⟨A₂, B₂, hAB₂, _, hQ₂eq⟩ := (mem_jointScenario_M_of_card_ne_one hcard1).mp Q₂.2
  have hcardQ1 : Q₁.1.card = 2 := by
    have h1 : Q₁.1 = ({A₁, B₁} : Finset (Ctx S1)) := hQ₁eq
    exact (congrArg Finset.card h1).trans (Finset.card_pair hAB₁)
  have hcardQ2 : Q₂.1.card = 2 := by
    have h2 : Q₂.1 = ({A₂, B₂} : Finset (Ctx S1)) := hQ₂eq
    exact (congrArg Finset.card h2).trans (Finset.card_pair hAB₂)
  have hinter_le : (Q₁.1 ∩ Q₂.1).card ≤ 1 := by
    by_contra hgt
    have heq1 : Q₁.1 ∩ Q₂.1 = Q₁.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : Q₁.1 ∩ Q₂.1 = Q₂.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hQne (Subtype.ext (heq1.symm.trans heq2))
  have hinter_ge : 1 ≤ (Q₁.1 ∩ Q₂.1).card := Finset.one_le_card.mpr ⟨E₀, hE₀⟩
  have hunion : (Q₁.1 ∪ Q₂.1).card = 3 := by
    have := Finset.card_union_add_card_inter Q₁.1 Q₂.1
    omega
  exact ⟨Q₁, Q₂, hQ₁P, hQ₂P, hunion⟩

private lemma iter_projJointFreeMod_eq_basis' (R : Type) [CommRing R] {p : ModelPair} {k : ℕ}
    {P : Ctx (iterJoint (k + 1) p).1} {C : Ctx (iterJoint k p).1}
    (hC : (C : (iterJoint (k + 1) p).1.X) ∈ P.1)
    {v : FreeMod R (iterJoint (k + 1) p).1 (iterJoint (k + 1) p).2 P.1}
    (t : {s : Section (iterJoint (k + 1) p).1 P.1 // s ∈ (iterJoint (k + 1) p).2.S P.1})
    (hv : v = basis R t) :
    projJointFreeMod R (iterJoint k p).1 (iterJoint k p).2 C hC v =
    basis R ⟨evalJoint t.1 C hC, (mem_jointModel_S_X.mp t.2).1 ⟨C, hC⟩⟩ := by
  subst hv
  exact projJointFreeMod_basis R (iterJoint k p).1 (iterJoint k p).2 C hC t

section PawSetup

variable {O : Fin 5 → Type} [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]

private def pawC1 : Ctx (pawHypergraphScenario O) :=
  ⟨({0, 1, 3} : Finset (Fin 5)), Finset.mem_insert_self _ _⟩

private def pawC2 : Ctx (pawHypergraphScenario O) :=
  ⟨({1, 2} : Finset (Fin 5)), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

private def pawC3 : Ctx (pawHypergraphScenario O) :=
  ⟨({2, 0} : Finset (Fin 5)),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩

private def pawC4 : Ctx (pawHypergraphScenario O) :=
  ⟨({3, 4} : Finset (Fin 5)),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

private lemma pawC1_ne_pawC2 : (pawC1 (O := O)) ≠ pawC2 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({0, 1, 3} : Finset (Fin 5)) ≠ {1, 2})
private lemma pawC1_ne_pawC3 : (pawC1 (O := O)) ≠ pawC3 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({0, 1, 3} : Finset (Fin 5)) ≠ {2, 0})
private lemma pawC1_ne_pawC4 : (pawC1 (O := O)) ≠ pawC4 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({0, 1, 3} : Finset (Fin 5)) ≠ {3, 4})
private lemma pawC2_ne_pawC3 : (pawC2 (O := O)) ≠ pawC3 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({1, 2} : Finset (Fin 5)) ≠ {2, 0})
private lemma pawC2_ne_pawC4 : (pawC2 (O := O)) ≠ pawC4 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({1, 2} : Finset (Fin 5)) ≠ {3, 4})
private lemma pawC3_ne_pawC4 : (pawC3 (O := O)) ≠ pawC4 :=
  fun h => absurd (congrArg Subtype.val h) (by decide : ({2, 0} : Finset (Fin 5)) ≠ {3, 4})

private lemma paw_ctx_cases (C : Ctx (pawHypergraphScenario O)) :
    C = pawC1 ∨ C = pawC2 ∨ C = pawC3 ∨ C = pawC4 := by
  have h : C.1 ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))) := C.2
  rcases Finset.mem_insert.mp h with h1 | h1
  · exact Or.inl (Subtype.ext h1)
  · rcases Finset.mem_insert.mp h1 with h2 | h2
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · rcases Finset.mem_insert.mp h2 with h3 | h3
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext h3)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp h3))))

private lemma paw_card_ne_one : (pawHypergraphScenario O).M.card ≠ 1 := by
  change ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))).card ≠ 1
  decide

private noncomputable def pawE12 : Ctx (jointScenario (pawHypergraphScenario O)) :=
  ⟨{(pawC1 : (jointScenario (pawHypergraphScenario O)).X), pawC2},
    (mem_jointScenario_M_of_card_ne_one paw_card_ne_one).mpr
      ⟨pawC1, pawC2, pawC1_ne_pawC2,
       ⟨(1 : Fin 5), (by decide : (1 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)) ∩ {1, 2})⟩, rfl⟩⟩

private noncomputable def pawE23 : Ctx (jointScenario (pawHypergraphScenario O)) :=
  ⟨{(pawC2 : (jointScenario (pawHypergraphScenario O)).X), pawC3},
    (mem_jointScenario_M_of_card_ne_one paw_card_ne_one).mpr
      ⟨pawC2, pawC3, pawC2_ne_pawC3,
       ⟨(2 : Fin 5), (by decide : (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) ∩ {2, 0})⟩, rfl⟩⟩

private noncomputable def pawE31 : Ctx (jointScenario (pawHypergraphScenario O)) :=
  ⟨{(pawC3 : (jointScenario (pawHypergraphScenario O)).X), pawC1},
    (mem_jointScenario_M_of_card_ne_one paw_card_ne_one).mpr
      ⟨pawC3, pawC1, pawC1_ne_pawC3.symm,
       ⟨(0 : Fin 5), (by decide : (0 : Fin 5) ∈ ({2, 0} : Finset (Fin 5)) ∩ {0, 1, 3})⟩, rfl⟩⟩

private noncomputable def pawE14 : Ctx (jointScenario (pawHypergraphScenario O)) :=
  ⟨{(pawC1 : (jointScenario (pawHypergraphScenario O)).X), pawC4},
    (mem_jointScenario_M_of_card_ne_one paw_card_ne_one).mpr
      ⟨pawC1, pawC4, pawC1_ne_pawC4,
       ⟨(3 : Fin 5), (by decide : (3 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)) ∩ {3, 4})⟩, rfl⟩⟩

private lemma pawC2_C4_disj : ¬ (({1, 2} : Finset (Fin 5)) ∩ {3, 4}).Nonempty := by decide
private lemma pawC3_C4_disj : ¬ (({2, 0} : Finset (Fin 5)) ∩ {3, 4}).Nonempty := by decide
private lemma pawC4_C2_disj : ¬ (({3, 4} : Finset (Fin 5)) ∩ {1, 2}).Nonempty := by decide
private lemma pawC4_C3_disj : ¬ (({3, 4} : Finset (Fin 5)) ∩ {2, 0}).Nonempty := by decide

private lemma paw_edge_cases (E : Ctx (jointScenario (pawHypergraphScenario O))) :
    E = pawE12 ∨ E = pawE23 ∨ E = pawE31 ∨ E = pawE14 := by
  obtain ⟨A, B, hAB, hinter, hEeq⟩ := (mem_jointScenario_M_of_card_ne_one paw_card_ne_one).mp E.2
  rcases paw_ctx_cases A with rfl | rfl | rfl | rfl <;>
  rcases paw_ctx_cases B with rfl | rfl | rfl | rfl
  · exact absurd rfl hAB
  · exact Or.inl (Subtype.ext hEeq)
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hEeq.trans (Finset.pair_comm _ _)))))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext hEeq)))
  · exact Or.inl (Subtype.ext (hEeq.trans (Finset.pair_comm _ _)))
  · exact absurd rfl hAB
  · exact Or.inr (Or.inl (Subtype.ext hEeq))
  · exact False.elim (pawC2_C4_disj hinter)
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext hEeq)))
  · exact Or.inr (Or.inl (Subtype.ext (hEeq.trans (Finset.pair_comm _ _))))
  · exact absurd rfl hAB
  · exact False.elim (pawC3_C4_disj hinter)
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (hEeq.trans (Finset.pair_comm _ _)))))
  · exact False.elim (pawC4_C2_disj hinter)
  · exact False.elim (pawC4_C3_disj hinter)
  · exact absurd rfl hAB

private lemma pawE12_ne_pawE23 : (pawE12 (O := O)) ≠ pawE23 := by
  intro h
  have h1 : (pawC1 : (jointScenario (pawHypergraphScenario O)).X) ∈ (pawE23 (O := O)).1 :=
    (congrArg Subtype.val h) ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp h1 with h2 | h2
  · exact pawC1_ne_pawC2 h2
  · exact pawC1_ne_pawC3 (Finset.mem_singleton.mp h2)

private lemma pawE12_ne_pawE31 : (pawE12 (O := O)) ≠ pawE31 := by
  intro h
  have h1 : (pawC2 : (jointScenario (pawHypergraphScenario O)).X) ∈ (pawE31 (O := O)).1 :=
    (congrArg Subtype.val h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp h1 with h2 | h2
  · exact pawC2_ne_pawC3 h2
  · exact pawC1_ne_pawC2.symm (Finset.mem_singleton.mp h2)

private lemma pawE23_ne_pawE31 : (pawE23 (O := O)) ≠ pawE31 := by
  intro h
  have h1 : (pawC2 : (jointScenario (pawHypergraphScenario O)).X) ∈ (pawE31 (O := O)).1 :=
    (congrArg Subtype.val h) ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp h1 with h2 | h2
  · exact pawC2_ne_pawC3 h2
  · exact pawC1_ne_pawC2.symm (Finset.mem_singleton.mp h2)

private lemma paw_joint1_card_ne_one : (jointScenario (pawHypergraphScenario O)).M.card ≠ 1 :=
  card_ne_one_of_two_mem (pawE12 (O := O)).2 (pawE23 (O := O)).2
    (fun h => pawE12_ne_pawE23 (Subtype.ext h))

private lemma paw_joint2_card_ne_one :
    (jointScenario (jointScenario (pawHypergraphScenario O))).M.card ≠ 1 :=
  abstract_joint_card_ne_one (jointScenario (pawHypergraphScenario O)) paw_joint1_card_ne_one
    pawE12_ne_pawE23 pawE23_ne_pawE31 pawE12_ne_pawE31
    ⟨pawC2, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩
    ⟨pawC3, Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩⟩

/-- Every depth-3 context `P ∈ M_paw^{(3)}` covers all three triangle contexts `C₁, C₂, C₃`. -/
private lemma paw_depth3_covers_triangle
    (P : Ctx (jointScenario (jointScenario (jointScenario (pawHypergraphScenario O))))) :
    ∀ C : Ctx (pawHypergraphScenario O),
      C = pawC1 ∨ C = pawC2 ∨ C = pawC3 →
      ∃ (Q : Ctx (jointScenario (jointScenario (pawHypergraphScenario O))))
        (_ : (Q : (jointScenario (jointScenario (jointScenario (pawHypergraphScenario O)))).X) ∈ P.1)
        (E : Ctx (jointScenario (pawHypergraphScenario O)))
        (_ : (E : (jointScenario (jointScenario (pawHypergraphScenario O))).X) ∈ Q.1),
        (C : (jointScenario (pawHypergraphScenario O)).X) ∈ E.1 := by
  obtain ⟨Q₁, Q₂, hQ₁P, hQ₂P, hunion_card⟩ :=
    abstract_depth3_union_card_three (jointScenario (pawHypergraphScenario O))
      paw_joint1_card_ne_one paw_joint2_card_ne_one P
  have mem_union_witness : ∀ (E : Ctx (jointScenario (pawHypergraphScenario O))),
      (E : (jointScenario (jointScenario (pawHypergraphScenario O))).X) ∈ Q₁.1 ∪ Q₂.1 →
      ∀ (C : Ctx (pawHypergraphScenario O)),
        (C : (jointScenario (pawHypergraphScenario O)).X) ∈ E.1 →
        ∃ (Q : Ctx (jointScenario (jointScenario (pawHypergraphScenario O))))
          (_ : (Q : (jointScenario (jointScenario (jointScenario (pawHypergraphScenario O)))).X) ∈ P.1)
          (E' : Ctx (jointScenario (pawHypergraphScenario O)))
          (_ : (E' : (jointScenario (jointScenario (pawHypergraphScenario O))).X) ∈ Q.1),
          (C : (jointScenario (pawHypergraphScenario O)).X) ∈ E'.1 := by
    intro E hEU C hCE
    rcases Finset.mem_union.mp hEU with h1 | h2
    · exact ⟨Q₁, hQ₁P, E, h1, hCE⟩
    · exact ⟨Q₂, hQ₂P, E, h2, hCE⟩
  rintro C (rfl | rfl | rfl)
  · by_contra hnone
    let S : Finset (jointScenario (jointScenario (pawHypergraphScenario O))).X :=
      {(pawE23 (O := O) : (jointScenario (jointScenario (pawHypergraphScenario O))).X)}
    have hsub : Q₁.1 ∪ Q₂.1 ⊆ S := by
      intro E hE
      rcases paw_edge_cases E with rfl | rfl | rfl | rfl
      · exact False.elim (hnone (mem_union_witness pawE12 hE pawC1 (Finset.mem_insert_self _ _)))
      · exact Finset.mem_singleton_self _
      · exact False.elim (hnone (mem_union_witness pawE31 hE pawC1
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact False.elim (hnone (mem_union_witness pawE14 hE pawC1 (Finset.mem_insert_self _ _)))
    have hle : (Q₁.1 ∪ Q₂.1).card ≤ S.card := Finset.card_le_card hsub
    have hS : S.card = 1 := Finset.card_singleton _
    omega
  · by_contra hnone
    let S : Finset (jointScenario (jointScenario (pawHypergraphScenario O))).X :=
      {(pawE31 (O := O) : (jointScenario (jointScenario (pawHypergraphScenario O))).X), pawE14}
    have hsub : Q₁.1 ∪ Q₂.1 ⊆ S := by
      intro E hE
      rcases paw_edge_cases E with rfl | rfl | rfl | rfl
      · exact False.elim (hnone (mem_union_witness pawE12 hE pawC2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact False.elim (hnone (mem_union_witness pawE23 hE pawC2 (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle : (Q₁.1 ∪ Q₂.1).card ≤ S.card := Finset.card_le_card hsub
    have hS : S.card ≤ 2 := Finset.card_le_two
    omega
  · by_contra hnone
    let S : Finset (jointScenario (jointScenario (pawHypergraphScenario O))).X :=
      {(pawE12 (O := O) : (jointScenario (jointScenario (pawHypergraphScenario O))).X), pawE14}
    have hsub : Q₁.1 ∪ Q₂.1 ⊆ S := by
      intro E hE
      rcases paw_edge_cases E with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact False.elim (hnone (mem_union_witness pawE23 hE pawC3
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact False.elim (hnone (mem_union_witness pawE31 hE pawC3 (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle : (Q₁.1 ∪ Q₂.1).card ≤ S.card := Finset.card_le_card hsub
    have hS : S.card ≤ 2 := Finset.card_le_two
    omega

end PawSetup

/-! ### Part 5a: `M_paw` is not cyclic -/

theorem paw_not_cyclic : ¬ IsCyclicScenario (pawHypergraphScenario (fun _ => Fin 3)) := by
  rintro ⟨m, hm, e, he⟩
  have hcard : m = 4 := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 : (pawHypergraphScenario (fun _ => Fin 3)).M.card = 4 := by decide
    omega
  subst hcard
  let i₀ : Fin 4 := e.symm (pawC1 (O := fun _ => Fin 3))
  let j₀ : Fin 4 := ⟨(i₀.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
  have hne : i₀ ≠ j₀ := by
    intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
  have hnotadj : ¬ (j₀.1 = (i₀.1 + 1) % 4 ∨ i₀.1 = (j₀.1 + 1) % 4) := by
    dsimp [j₀]; omega
  have hdisj : ¬ ((e i₀).1 ∩ (e j₀).1).Nonempty := by
    rw [he i₀ j₀ hne]; exact hnotadj
  have hi₀ : e i₀ = pawC1 (O := fun _ => Fin 3) := e.apply_symm_apply _
  have hne_ctx : e j₀ ≠ pawC1 (O := fun _ => Fin 3) :=
    fun h => hne (e.injective (hi₀.trans h.symm))
  rcases paw_ctx_cases (e j₀) with h | h | h | h
  · exact hne_ctx h
  · exact hdisj (by
      rw [hi₀, h]; exact ⟨(1 : Fin 5), (by decide : (1 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)) ∩ {1, 2})⟩)
  · exact hdisj (by
      rw [hi₀, h]; exact ⟨(0 : Fin 5), (by decide : (0 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)) ∩ {2, 0})⟩)
  · exact hdisj (by
      rw [hi₀, h]; exact ⟨(3 : Fin 5), (by decide : (3 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)) ∩ {3, 4})⟩)

/-! ### Part 5b: `M_paw` admits a strongly contextual empirical model -/

private def pawValid (U : Finset (Fin 5))
    (s : Section (pawHypergraphScenario (fun _ => Fin 3)) U) : Prop :=
  (∀ (h1 : (1 : Fin 5) ∈ U) (h2 : (2 : Fin 5) ∈ U),
    s ⟨(1 : Fin 5), h1⟩ ≠ s ⟨(2 : Fin 5), h2⟩) ∧
  (∀ C ∈ (pawHypergraphScenario (fun _ => Fin 3)).M, C ≠ ({1, 2} : Finset (Fin 5)) →
    ∀ x y : {x : Fin 5 // x ∈ U}, x.1 ∈ C → y.1 ∈ C → s x = s y)

private lemma mem_pair12 {z : Fin 5} (hz : z ∈ ({1, 2} : Finset (Fin 5))) :
    z = (1 : Fin 5) ∨ z = (2 : Fin 5) := by
  rcases Finset.mem_insert.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_singleton.mp h)

private lemma paw_mem_M_cases {C : Finset (Fin 5)}
    (hC : C ∈ (pawHypergraphScenario (fun _ => Fin 3)).M) :
    C = ({0, 1, 3} : Finset (Fin 5)) ∨ C = {1, 2} ∨ C = {2, 0} ∨ C = {3, 4} := by
  have h : C ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))) := hC
  rcases Finset.mem_insert.mp h with h1 | h1
  · exact Or.inl h1
  · rcases Finset.mem_insert.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · rcases Finset.mem_insert.mp h2 with h3 | h3
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h3)))

private lemma paw_inter_12_unique {C' : Finset (Fin 5)}
    (hC'M : C' ∈ (pawHypergraphScenario (fun _ => Fin 3)).M)
    (hC'ne : C' ≠ ({1, 2} : Finset (Fin 5)))
    {a b : Fin 5} (ha12 : a ∈ ({1, 2} : Finset (Fin 5))) (hb12 : b ∈ ({1, 2} : Finset (Fin 5)))
    (haC' : a ∈ C') (hbC' : b ∈ C') : a = b := by
  rcases paw_mem_M_cases hC'M with rfl | rfl | rfl | rfl
  · revert a b ha12 hb12 haC' hbC'; decide
  · exact absurd rfl hC'ne
  · revert a b ha12 hb12 haC' hbC'; decide
  · revert a b ha12 hb12 haC' hbC'; decide

private noncomputable def pawS (U : Finset (Fin 5)) :
    Finset (Section (pawHypergraphScenario (fun _ => Fin 3)) U) :=
  @Finset.filter ((x : {x : Fin 5 // x ∈ U}) → Fin 3) (pawValid U) (Classical.decPred _)
    (@Finset.univ ((x : {x : Fin 5 // x ∈ U}) → Fin 3) _)

private lemma mem_pawS_iff {U : Finset (Fin 5)}
    {s : Section (pawHypergraphScenario (fun _ => Fin 3)) U} :
    s ∈ pawS U ↔ pawValid U s := by
  let s' : (x : {x : Fin 5 // x ∈ U}) → Fin 3 := s
  exact (@Finset.mem_filter ((x : {x : Fin 5 // x ∈ U}) → Fin 3) (pawValid U)
    (Classical.decPred _) Finset.univ s').trans
    ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private noncomputable def pawSCModel : EmpiricalModel (pawHypergraphScenario (fun _ => Fin 3)) where
  S := pawS
  presheaf := by
    intro U V hUV s hs
    obtain ⟨hneq, hconst⟩ := mem_pawS_iff.mp hs
    refine mem_pawS_iff.mpr ⟨?_, ?_⟩
    · intro h1 h2; exact hneq (hUV h1) (hUV h2)
    · intro C hCM hCne x y hxC hyC
      exact hconst C hCM hCne ⟨x.1, hUV x.2⟩ ⟨y.1, hUV y.2⟩ hxC hyC
  nonempty_ctx := by
    intro C hC
    rcases paw_mem_M_cases hC with rfl | rfl | rfl | rfl
    · refine ⟨fun _ => (0 : Fin 3), mem_pawS_iff.mpr ⟨?_, ?_⟩⟩
      · intro _ h2; exact absurd h2 (by decide)
      · intro _ _ _ _ _ _ _; rfl
    · refine ⟨fun x => let v : Fin 5 := x.1; if v = (1 : Fin 5) then (0 : Fin 3) else (1 : Fin 3),
        mem_pawS_iff.mpr ⟨?_, ?_⟩⟩
      · intro _ _; simp only [↓reduceIte, (by decide : (2 : Fin 5) ≠ (1 : Fin 5))]
        exact (by decide : (0 : Fin 3) ≠ 1)
      · intro C' hC'M hC'ne x y hxC' hyC'
        have hxy : x = y := Subtype.ext (paw_inter_12_unique hC'M hC'ne x.2 y.2 hxC' hyC')
        subst hxy; rfl
    · refine ⟨fun _ => (0 : Fin 3), mem_pawS_iff.mpr ⟨?_, ?_⟩⟩
      · intro h1 _; exact absurd h1 (by decide)
      · intro _ _ _ _ _ _ _; rfl
    · refine ⟨fun _ => (0 : Fin 3), mem_pawS_iff.mpr ⟨?_, ?_⟩⟩
      · intro h1 _; exact absurd h1 (by decide)
      · intro _ _ _ _ _ _ _; rfl
  flasque := by
    intro C hCM U V hUV hVC s hs
    obtain ⟨hneq, hconst⟩ := mem_pawS_iff.mp hs
    by_cases hC12 : C = ({1, 2} : Finset (Fin 5))
    · subst hC12
      by_cases h1U : (1 : Fin 5) ∈ U
      · by_cases h2U : (2 : Fin 5) ∈ U
        · have hUVeq : U = V := by
            apply Finset.Subset.antisymm hUV
            intro z hz
            rcases mem_pair12 (hVC hz) with rfl | rfl <;> assumption
          subst hUVeq; exact ⟨s, hs, rfl⟩
        · let c : Fin 3 := s ⟨(1 : Fin 5), h1U⟩
          let t : Section (pawHypergraphScenario (fun _ => Fin 3)) V :=
            fun x => let v : Fin 5 := x.1; if v = (1 : Fin 5) then c else c + 1
          refine ⟨t, mem_pawS_iff.mpr ⟨?_, ?_⟩, ?_⟩
          · intro h1V h2V
            dsimp only [t]
            simp only [↓reduceIte, (by decide : (2 : Fin 5) ≠ (1 : Fin 5))]
            exact (by decide : ∀ x : Fin 3, x ≠ x + 1) c
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y :=
              Subtype.ext (paw_inter_12_unique hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            have hx1 : x.1 = (1 : Fin 5) := by
              rcases mem_pair12 (hVC (hUV x.2)) with h | h
              · exact h
              · exact False.elim (h2U (h ▸ x.2))
            have hxeq : x = ⟨(1 : Fin 5), h1U⟩ := Subtype.ext hx1
            subst hxeq; dsimp only [restrictSec, t, c]; simp only [↓reduceIte]
      · by_cases h2U : (2 : Fin 5) ∈ U
        · let c : Fin 3 := s ⟨(2 : Fin 5), h2U⟩
          let t : Section (pawHypergraphScenario (fun _ => Fin 3)) V :=
            fun x => let v : Fin 5 := x.1; if v = (2 : Fin 5) then c else c + 1
          refine ⟨t, mem_pawS_iff.mpr ⟨?_, ?_⟩, ?_⟩
          · intro h1V h2V
            dsimp only [t]
            simp only [↓reduceIte, (by decide : (1 : Fin 5) ≠ (2 : Fin 5))]
            exact ((by decide : ∀ x : Fin 3, x ≠ x + 1) c).symm
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y :=
              Subtype.ext (paw_inter_12_unique hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            have hx2 : x.1 = (2 : Fin 5) := by
              rcases mem_pair12 (hVC (hUV x.2)) with h | h
              · exact False.elim (h1U (h ▸ x.2))
              · exact h
            have hxeq : x = ⟨(2 : Fin 5), h2U⟩ := Subtype.ext hx2
            subst hxeq; dsimp only [restrictSec, t, c]; simp only [↓reduceIte]
        · let t : Section (pawHypergraphScenario (fun _ => Fin 3)) V :=
            fun x => let v : Fin 5 := x.1; if v = (1 : Fin 5) then (0 : Fin 3) else (1 : Fin 3)
          refine ⟨t, mem_pawS_iff.mpr ⟨?_, ?_⟩, ?_⟩
          · intro _ _
            dsimp only [t]; simp only [↓reduceIte, (by decide : (2 : Fin 5) ≠ (1 : Fin 5))]
            exact (by decide : (0 : Fin 3) ≠ 1)
          · intro C' hC'M hC'ne x y hxC' hyC'
            have hxy : x = y :=
              Subtype.ext (paw_inter_12_unique hC'M hC'ne (hVC x.2) (hVC y.2) hxC' hyC')
            subst hxy; rfl
          · funext x
            rcases mem_pair12 (hVC (hUV x.2)) with h | h
            · exact False.elim (h1U (h ▸ x.2))
            · exact False.elim (h2U (h ▸ x.2))
    · have hnot12 : ¬ ((1 : Fin 5) ∈ V ∧ (2 : Fin 5) ∈ V) := by
        rintro ⟨h1V, h2V⟩
        have hsub : ({1, 2} : Finset (Fin 5)) ⊆ C := by
          intro z hz
          rcases mem_pair12 hz with rfl | rfl
          · exact hVC h1V
          · exact hVC h2V
        exact hC12 ((pawHypergraphScenario (fun _ => Fin 3)).antichain
          ({(1 : Fin 5), (2 : Fin 5)} : Finset (Fin 5))
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) C hCM hsub).symm
      by_cases hU : U.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hU
        refine ⟨fun _ => s ⟨u₀, hu₀⟩, mem_pawS_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro h1V h2V; exact False.elim (hnot12 ⟨h1V, h2V⟩)
        · intro _ _ _ _ _ _ _; rfl
        · funext x
          exact hconst C hCM hC12 ⟨u₀, hu₀⟩ x (hVC (hUV hu₀)) (hVC (hUV x.2))
      · refine ⟨fun _ => (0 : Fin 3), mem_pawS_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro h1V h2V; exact False.elim (hnot12 ⟨h1V, h2V⟩)
        · intro _ _ _ _ _ _ _; rfl
        · funext x; exact False.elim (hU ⟨x.1, x.2⟩)
  sheaf_global := by
    intro g hg
    refine mem_pawS_iff.mpr ⟨?_, ?_⟩
    · intro _ _
      have h12 := (mem_pawS_iff.mp
        (hg ({1, 2} : Finset (Fin 5))
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).1
      exact h12 (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro C hCM hCne x y hxC hyC
      exact (mem_pawS_iff.mp (hg C hCM)).2 C hCM hCne
        ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ hxC hyC

private lemma mem_pawSCModel_S {U : Finset (Fin 5)}
    {s : Section (pawHypergraphScenario (fun _ => Fin 3)) U} (hs : s ∈ pawSCModel.S U) :
    pawValid U s :=
  mem_pawS_iff.mp hs

theorem paw_exists_SC :
    ∃ em : EmpiricalModel (pawHypergraphScenario (fun _ => Fin 3)),
      IsSC (pawHypergraphScenario (fun _ => Fin 3)) em := by
  refine ⟨pawSCModel, ?_⟩
  intro C₀ s₀ _ ⟨f, ⟨hf_mem, hf_compat⟩, _⟩
  let c1 := pawC1 (O := fun _ => Fin 3)
  let c2 := pawC2 (O := fun _ => Fin 3)
  let c3 := pawC3 (O := fun _ => Fin 3)
  have h0_c1 : (0 : Fin 5) ∈ c1.1 := by change (0 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)); decide
  have h1_c1 : (1 : Fin 5) ∈ c1.1 := by change (1 : Fin 5) ∈ ({0, 1, 3} : Finset (Fin 5)); decide
  have h1_c2 : (1 : Fin 5) ∈ c2.1 := by change (1 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)); decide
  have h2_c2 : (2 : Fin 5) ∈ c2.1 := by change (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)); decide
  have h2_c3 : (2 : Fin 5) ∈ c3.1 := by change (2 : Fin 5) ∈ ({2, 0} : Finset (Fin 5)); decide
  have h0_c3 : (0 : Fin 5) ∈ c3.1 := by change (0 : Fin 5) ∈ ({2, 0} : Finset (Fin 5)); decide
  have h1 := (mem_pawSCModel_S (hf_mem c1)).2 c1.1 c1.2
    (by decide : ({0, 1, 3} : Finset (Fin 5)) ≠ {1, 2})
  have h2 := (mem_pawSCModel_S (hf_mem c2)).1 h1_c2 h2_c2
  have h3 := (mem_pawSCModel_S (hf_mem c3)).2 c3.1 c3.2
    (by decide : ({2, 0} : Finset (Fin 5)) ≠ {1, 2})
  have h12 : f c1 ⟨(1 : Fin 5), h1_c1⟩ = f c2 ⟨(1 : Fin 5), h1_c2⟩ :=
    congrFun (hf_compat c1 c2) ⟨(1 : Fin 5), Finset.mem_inter.mpr ⟨h1_c1, h1_c2⟩⟩
  have h23 : f c2 ⟨(2 : Fin 5), h2_c2⟩ = f c3 ⟨(2 : Fin 5), h2_c3⟩ :=
    congrFun (hf_compat c2 c3) ⟨(2 : Fin 5), Finset.mem_inter.mpr ⟨h2_c2, h2_c3⟩⟩
  have h31 : f c3 ⟨(0 : Fin 5), h0_c3⟩ = f c1 ⟨(0 : Fin 5), h0_c1⟩ :=
    congrFun (hf_compat c3 c1) ⟨(0 : Fin 5), Finset.mem_inter.mpr ⟨h0_c3, h0_c1⟩⟩
  have h1_eq : f c1 ⟨(0 : Fin 5), h0_c1⟩ = f c1 ⟨(1 : Fin 5), h1_c1⟩ :=
    h1 ⟨(0 : Fin 5), h0_c1⟩ ⟨(1 : Fin 5), h1_c1⟩ h0_c1 h1_c1
  have h3_eq : f c3 ⟨(2 : Fin 5), h2_c3⟩ = f c3 ⟨(0 : Fin 5), h0_c3⟩ :=
    h3 ⟨(2 : Fin 5), h2_c3⟩ ⟨(0 : Fin 5), h0_c3⟩ h2_c3 h0_c3
  exact h2 (h12.symm.trans (h1_eq.symm.trans (h31.symm.trans (h3_eq.symm.trans h23.symm))))

/-! ### Part 5c: Universal ring-independent completeness of `M_paw` at `k = 3` -/

theorem paw_complete_at_3 (R : Type) [CommRing R] [Nontrivial R]
    (O : Fin 5 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
    (em : EmpiricalModel (pawHypergraphScenario O)) :
    (∀ (C₀ : Ctx (pawHypergraphScenario O))
       (s₀ : Section (pawHypergraphScenario O) C₀.1),
      s₀ ∈ em.S C₀.1 →
      (IsLC (pawHypergraphScenario O) em C₀ s₀ ↔
       IsCLCk R 3 (pawHypergraphScenario O) em C₀ s₀)) ∧
    (IsSC (pawHypergraphScenario O) em ↔
     IsCSC R (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).1
             (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).2) := by
  let sc := pawHypergraphScenario O
  let p0 : ModelPair := ⟨sc, em⟩
  have hcomplete : ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1),
      ¬ IsCLCk R 3 sc em C₀ s₀ → ¬ IsLC sc em C₀ s₀ := by
    intro C₀ s₀ hnot
    unfold IsCLCk at hnot
    push Not at hnot
    obtain ⟨P, t, ht, hflat, hnotCLC⟩ := hnot
    rw [not_isCLC_iff] at hnotCLC
    obtain ⟨F3, hF3ker, hF3P⟩ := hnotCLC
    -- Project F3 ↦ F2 ↦ F1 ↦ F0 via `project_cocycle`.
    obtain ⟨F2, hF2ker, hF2m⟩ :=
      project_cocycle R (iterJoint 2 p0).1 (iterJoint 2 p0).2 hF3ker
    obtain ⟨F1, hF1ker, hF1m⟩ :=
      project_cocycle R (iterJoint 1 p0).1 (iterJoint 1 p0).2 hF2ker
    obtain ⟨F0, hF0ker, hF0m⟩ :=
      project_cocycle R (iterJoint 0 p0).1 (iterJoint 0 p0).2 hF1ker
    -- Every context C covered by P gets a pure basis element in F0.
    have hF0_pure_of_cover :
        ∀ (Q : Ctx (iterJoint 2 p0).1) (hQP : (Q : (iterJoint 3 p0).1.X) ∈ P.1)
          (E : Ctx (iterJoint 1 p0).1) (hEQ : (E : (iterJoint 2 p0).1.X) ∈ Q.1)
          (C : Ctx sc) (hCE : (C : (iterJoint 1 p0).1.X) ∈ E.1),
          ∃ (s : Section sc C.1) (hs : s ∈ em.S C.1),
            s = evalJoint (evalJoint (evalJoint t Q hQP) E hEQ) C hCE ∧
            F0 C = basis R ⟨s, hs⟩ := by
      intro Q hQP E hEQ C hCE
      have htQ_mem : evalJoint t Q hQP ∈ (iterJoint 2 p0).2.S Q.1 :=
        (mem_jointModel_S_X.mp ht).1 ⟨Q, hQP⟩
      have hF2Q : F2 Q = basis R ⟨evalJoint t Q hQP, htQ_mem⟩ :=
        (hF2m P Q hQP).symm.trans
          (iter_projJointFreeMod_eq_basis' R (p := p0) (k := 2) hQP ⟨t, ht⟩ hF3P)
      have htE_mem : evalJoint (evalJoint t Q hQP) E hEQ ∈ (iterJoint 1 p0).2.S E.1 :=
        (mem_jointModel_S_X.mp htQ_mem).1 ⟨E, hEQ⟩
      have hF1E : F1 E = basis R ⟨evalJoint (evalJoint t Q hQP) E hEQ, htE_mem⟩ :=
        (hF1m Q E hEQ).symm.trans
          (iter_projJointFreeMod_eq_basis' R (p := p0) (k := 1) hEQ ⟨_, htQ_mem⟩ hF2Q)
      have htC_mem : evalJoint (evalJoint (evalJoint t Q hQP) E hEQ) C hCE ∈ em.S C.1 :=
        (mem_jointModel_S_X.mp htE_mem).1 ⟨C, hCE⟩
      have hF0C : F0 C = basis R ⟨evalJoint (evalJoint (evalJoint t Q hQP) E hEQ) C hCE, htC_mem⟩ :=
        (hF0m E C hCE).symm.trans
          (iter_projJointFreeMod_eq_basis' R (p := p0) (k := 0) hCE ⟨_, htE_mem⟩ hF1E)
      exact ⟨_, htC_mem, rfl, hF0C⟩
    -- Unpack `⟨C₀, s₀⟩ ∈ flatten 3 p0 P t`: therefore F0 C₀ = basis R ⟨s₀, hs₀⟩!
    have hF0_flat : ∃ hs₀ : s₀ ∈ em.S C₀.1, F0 C₀ = basis R ⟨s₀, hs₀⟩ := by
      simp only [flatten, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_singleton] at hflat
      obtain ⟨Q, hQP, E, hEQ, C, hCE, hEq⟩ := hflat
      obtain ⟨s, hs, hseq, hF0C⟩ := hF0_pure_of_cover Q hQP E hEQ C hCE
      have hCeq : C = C₀ := (congrArg Sigma.fst hEq).symm
      subst hCeq
      have hseq' : s = s₀ := by
        have h1 := eq_of_heq (Sigma.mk.inj hEq).2
        exact hseq.trans h1.symm
      subst hseq'
      exact ⟨hs, hF0C⟩
    -- By pigeonhole, C₁, C₂, C₃ are all covered by P, hence carry pure basis elements in F0!
    have hpure1 : ∃ s1 : {s : Section sc (pawC1 (O := O)).1 // s ∈ em.S (pawC1 (O := O)).1},
        F0 pawC1 = basis R s1 := by
      obtain ⟨Q, hQP, E, hEQ, hCE⟩ := paw_depth3_covers_triangle P pawC1 (Or.inl rfl)
      obtain ⟨s, hs, _, hF0⟩ := hF0_pure_of_cover Q hQP E hEQ pawC1 hCE
      exact ⟨⟨s, hs⟩, hF0⟩
    have hpure2 : ∃ s2 : {s : Section sc (pawC2 (O := O)).1 // s ∈ em.S (pawC2 (O := O)).1},
        F0 pawC2 = basis R s2 := by
      obtain ⟨Q, hQP, E, hEQ, hCE⟩ := paw_depth3_covers_triangle P pawC2 (Or.inr (Or.inl rfl))
      obtain ⟨s, hs, _, hF0⟩ := hF0_pure_of_cover Q hQP E hEQ pawC2 hCE
      exact ⟨⟨s, hs⟩, hF0⟩
    have hpure3 : ∃ s3 : {s : Section sc (pawC3 (O := O)).1 // s ∈ em.S (pawC3 (O := O)).1},
        F0 pawC3 = basis R s3 := by
      obtain ⟨Q, hQP, E, hEQ, hCE⟩ := paw_depth3_covers_triangle P pawC3 (Or.inr (Or.inr rfl))
      obtain ⟨s, hs, _, hF0⟩ := hF0_pure_of_cover Q hQP E hEQ pawC3 hCE
      exact ⟨⟨s, hs⟩, hF0⟩
    obtain ⟨s1, hs1⟩ := hpure1
    obtain ⟨s2, hs2⟩ := hpure2
    obtain ⟨s3, hs3⟩ := hpure3
    -- `one_partial_standard` on F1 immediately gives compatibility along the 3-cycle!
    have hcompat_edge : ∀ (E : Ctx (iterJoint 1 p0).1) (A B : Ctx sc)
        (hAE : (A : (iterJoint 1 p0).1.X) ∈ E.1) (hBE : (B : (iterJoint 1 p0).1.X) ∈ E.1)
        (sA : {s : Section sc A.1 // s ∈ em.S A.1})
        (sB : {s : Section sc B.1 // s ∈ em.S B.1}),
        F0 A = basis R sA → F0 B = basis R sB →
        restrictSec Finset.inter_subset_left sA.1 = restrictSec Finset.inter_subset_right sB.1 := by
      intro E A B hAE hBE sA sB hA hB
      exact one_partial_standard R sc em hAE hBE (F1 E) sA sB
        ((hF0m E A hAE).trans hA) ((hF0m E B hBE).trans hB)
    have h12 : restrictSec Finset.inter_subset_left s1.1 =
        restrictSec Finset.inter_subset_right s2.1 :=
      hcompat_edge pawE12 pawC1 pawC2 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) s1 s2 hs1 hs2
    have h23 : restrictSec Finset.inter_subset_left s2.1 =
        restrictSec Finset.inter_subset_right s3.1 :=
      hcompat_edge pawE23 pawC2 pawC3 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) s2 s3 hs2 hs3
    have h31 : restrictSec Finset.inter_subset_left s3.1 =
        restrictSec Finset.inter_subset_right s1.1 :=
      hcompat_edge pawE31 pawC3 pawC1 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) s3 s1 hs3 hs1
    -- For C₄: if F0 C₄ is pure, use `one_partial_standard` on pawE14; else extend s1 by flasqueness!
    have hex4 : ∃ (s4 : {s : Section sc (pawC4 (O := O)).1 // s ∈ em.S (pawC4 (O := O)).1}),
        restrictSec Finset.inter_subset_left s1.1 = restrictSec Finset.inter_subset_right s4.1 ∧
        (∀ hC4 : C₀ = pawC4, s4.1 = hC4 ▸ s₀) := by
      by_cases hpure4 : ∃ s4 : {s : Section sc (pawC4 (O := O)).1 // s ∈ em.S (pawC4 (O := O)).1},
          F0 pawC4 = basis R s4
      · obtain ⟨s4, hs4⟩ := hpure4
        refine ⟨s4, ?_, ?_⟩
        · exact hcompat_edge pawE14 pawC1 pawC4 (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) s1 s4 hs1 hs4
        · intro hC4
          subst hC4
          obtain ⟨hs₀, hF0s₀⟩ := hF0_flat
          exact congrArg Subtype.val (basis_injective R (hs4.symm.trans hF0s₀))
      · have hsub14 : (pawC1 (O := O)).1 ∩ (pawC4 (O := O)).1 ⊆ (pawC1 (O := O)).1 :=
          Finset.inter_subset_left
        have hsub41 : (pawC1 (O := O)).1 ∩ (pawC4 (O := O)).1 ⊆ (pawC4 (O := O)).1 :=
          Finset.inter_subset_right
        have hres : restrictSec hsub14 s1.1 ∈ em.S ((pawC1 (O := O)).1 ∩ (pawC4 (O := O)).1) :=
          em.presheaf hsub14 s1.1 s1.2
        obtain ⟨s4, hs4_mem, hs4_eq⟩ :=
          em.flasque (pawC4 (O := O)).1 (pawC4 (O := O)).2 hsub41 Finset.Subset.rfl _ hres
        refine ⟨⟨s4, hs4_mem⟩, hs4_eq.symm, ?_⟩
        intro hC4
        subst hC4
        obtain ⟨hs₀, hF0s₀⟩ := hF0_flat
        exact False.elim (hpure4 ⟨⟨s₀, hs₀⟩, hF0s₀⟩)
    obtain ⟨s4, h14, h4_match⟩ := hex4
    -- Assemble full compatible family f on M_paw!
    let f : (C : Ctx sc) → Section sc C.1 := fun C =>
      if h1 : C = pawC1 then h1.symm ▸ s1.1
      else if h2 : C = pawC2 then h2.symm ▸ s2.1
      else if h3 : C = pawC3 then h3.symm ▸ s3.1
      else if h4 : C = pawC4 then h4.symm ▸ s4.1
      else Classical.choose (em.nonempty_ctx C.1 C.2)
    have hf1 : f pawC1 = s1.1 := by simp [f]
    have hf2 : f pawC2 = s2.1 := by simp [f, pawC1_ne_pawC2.symm]
    have hf3 : f pawC3 = s3.1 := by simp [f, pawC1_ne_pawC3.symm, pawC2_ne_pawC3.symm]
    have hf4 : f pawC4 = s4.1 := by
      simp [f, pawC1_ne_pawC4.symm, pawC2_ne_pawC4.symm, pawC3_ne_pawC4.symm]
    have hf_compat : IsCompatibleFamily sc em f := by
      refine ⟨fun C => ?_, fun A B => ?_⟩
      · rcases paw_ctx_cases C with rfl | rfl | rfl | rfl
        · rw [hf1]; exact s1.2
        · rw [hf2]; exact s2.2
        · rw [hf3]; exact s3.2
        · rw [hf4]; exact s4.2
      · rcases paw_ctx_cases A with rfl | rfl | rfl | rfl <;>
        rcases paw_ctx_cases B with rfl | rfl | rfl | rfl
        · rfl
        · rw [hf1, hf2]; exact h12
        · rw [hf1, hf3]
          funext x
          exact (congrFun h31 ⟨x.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp x.2).2, (Finset.mem_inter.mp x.2).1⟩⟩).symm
        · rw [hf1, hf4]; exact h14
        · rw [hf2, hf1]
          funext x
          exact (congrFun h12 ⟨x.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp x.2).2, (Finset.mem_inter.mp x.2).1⟩⟩).symm
        · rfl
        · rw [hf2, hf3]; exact h23
        · funext x; exact False.elim (pawC2_C4_disj ⟨x.1, x.2⟩)
        · rw [hf3, hf1]; exact h31
        · rw [hf3, hf2]
          funext x
          exact (congrFun h23 ⟨x.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp x.2).2, (Finset.mem_inter.mp x.2).1⟩⟩).symm
        · rfl
        · funext x; exact False.elim (pawC3_C4_disj ⟨x.1, x.2⟩)
        · rw [hf4, hf1]
          funext x
          exact (congrFun h14 ⟨x.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp x.2).2, (Finset.mem_inter.mp x.2).1⟩⟩).symm
        · funext x; exact False.elim (pawC4_C2_disj ⟨x.1, x.2⟩)
        · funext x; exact False.elim (pawC4_C3_disj ⟨x.1, x.2⟩)
        · rfl
    have hfC₀ : f C₀ = s₀ := by
      obtain ⟨hs₀, hF0s₀⟩ := hF0_flat
      rcases paw_ctx_cases C₀ with rfl | rfl | rfl | rfl
      · rw [hf1]; exact congrArg Subtype.val (basis_injective R (hs1.symm.trans hF0s₀))
      · rw [hf2]; exact congrArg Subtype.val (basis_injective R (hs2.symm.trans hF0s₀))
      · rw [hf3]; exact congrArg Subtype.val (basis_injective R (hs3.symm.trans hF0s₀))
      · rw [hf4]; exact h4_match rfl
    exact not_not.mpr ⟨f, hf_compat, hfC₀⟩
  have hLC : ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 →
      (IsLC sc em C₀ s₀ ↔ IsCLCk R 3 sc em C₀ s₀) := fun C₀ s₀ _ =>
    ⟨fun h => by_contra fun hnot => hcomplete C₀ s₀ hnot h, isCLCk_implies_isLC R 3⟩
  refine ⟨hLC, ?_⟩
  constructor
  · intro hSC P t ht
    by_contra hnotCLC
    obtain ⟨⟨x, hx⟩, hmem⟩ := flatten_nonempty_and_mem 3 P t ht
    have hnotCLCk : ¬ IsCLCk R 3 sc em x.1 x.2 := fun h => hnotCLC (h P t ht hx)
    have hnotLC : ¬ IsLC sc em x.1 x.2 := fun h => hnotCLCk ((hLC x.1 x.2 (hmem x hx)).mp h)
    exact hnotLC (hSC x.1 x.2 (hmem x hx))
  · exact isCSC_iterJoint_implies_isSC R 3

theorem part5_paw_witness :
    ¬ IsCyclicScenario (pawHypergraphScenario (fun _ => Fin 3)) ∧
    (∃ em : EmpiricalModel (pawHypergraphScenario (fun _ => Fin 3)),
      IsSC (pawHypergraphScenario (fun _ => Fin 3)) em) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R]
      (O : Fin 5 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
      (em : EmpiricalModel (pawHypergraphScenario O)),
      (∀ (C₀ : Ctx (pawHypergraphScenario O))
         (s₀ : Section (pawHypergraphScenario O) C₀.1),
        s₀ ∈ em.S C₀.1 →
        (IsLC (pawHypergraphScenario O) em C₀ s₀ ↔
         IsCLCk R 3 (pawHypergraphScenario O) em C₀ s₀)) ∧
      (IsSC (pawHypergraphScenario O) em ↔
       IsCSC R (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).1
               (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).2) :=
  ⟨paw_not_cyclic, paw_exists_SC, paw_complete_at_3⟩

end CechCohomologyDescent
