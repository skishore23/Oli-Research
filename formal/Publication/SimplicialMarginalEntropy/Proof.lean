import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Publication.ChordalPairEntropy.BinaryRealization
import Publication.GraphMinorPairEntropy.MinorStructure
import Publication.GraphMinorPairEntropy.PrismRealization
import Publication.SimplicialMarginalEntropy.Spec
import Publication.SimplicialMarginalEntropy.ForbiddenMinors
import Publication.SimplicialMarginalEntropy.SimplicialRealization

namespace SimplicialMarginalEntropy

open scoped BigOperators
open GraphMinorPairEntropy

/-! ### Section 1: Simplicial minor transitivity, downward-closure witnesses, and graph-minor bridges -/

private lemma walk_mem_support_append {n : Nat} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (p : G.Walk a b) (q : G.Walk b c) {z : Fin n} (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil => exact Or.inr hz
  | @cons x y _ hadj p' ih =>
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
    · rcases ih q hz' with h1 | h2
      · exact Or.inl (by simp [SimpleGraph.Walk.support_cons, h1])
      · exact Or.inr h2

/-- Branch-set simplicial minor relation is transitive. -/
theorem HasSimplicialMinor.trans {n m k : Nat}
    {M : Finset (Finset (Fin n))} {N : Finset (Finset (Fin m))} {K : Finset (Finset (Fin k))}
    (hMN : HasSimplicialMinor M N) (hNK : HasSimplicialMinor N K) :
    HasSimplicialMinor M K := by
  classical
  rcases hMN with ⟨B, hB_ne, hB_disj, hB_conn, hB_face⟩
  rcases hNK with ⟨C, hC_ne, hC_disj, hC_conn, hC_face⟩
  let D : Fin k → Finset (Fin n) := fun w => (C w).biUnion B
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro w
    rcases hC_ne w with ⟨y, hy⟩
    rcases hB_ne y with ⟨x, hx⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨y, hy, hx⟩⟩
  · intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨y₁, hy₁, hxB₁⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨y₂, hy₂, hxB₂⟩
    have hyne : y₁ ≠ y₂ := fun hEq => by
      subst hEq
      exact Finset.disjoint_left.mp (hC_disj w₁ w₂ hne) hy₁ hy₂
    exact Finset.disjoint_left.mp (hB_disj y₁ y₂ hyne) hxB₁ hxB₂
  · intro w u hu v hv
    rcases Finset.mem_biUnion.mp hu with ⟨y₁, hy₁, huB⟩
    rcases Finset.mem_biUnion.mp hv with ⟨y₂, hy₂, hvB⟩
    obtain ⟨p, hp⟩ := hC_conn w y₁ hy₁ y₂ hy₂
    have hlift : ∀ {a b : Fin m} (q : (oneSkeleton N).Walk a b),
        (∀ z ∈ q.support, z ∈ C w) →
        ∀ x ∈ B a, ∀ y ∈ B b,
          ∃ r : (oneSkeleton M).Walk x y, ∀ z ∈ r.support, z ∈ D w := by
      intro a b q
      induction q with
      | @nil a =>
        intro hq x hx y hy
        have haC : a ∈ C w := hq a (by simp)
        obtain ⟨r, hr⟩ := hB_conn a x hx y hy
        exact ⟨r, fun z hz => Finset.mem_biUnion.mpr ⟨a, haC, hr z hz⟩⟩
      | @cons a b c hadj q' ih =>
        intro hq x hx y hy
        have haC : a ∈ C w := hq a (by simp)
        have hq' : ∀ z ∈ q'.support, z ∈ C w := fun z hz =>
          hq z (by simp [SimpleGraph.Walk.support_cons, hz])
        obtain ⟨g, hgB, hgM⟩ := hB_face {a, b} hadj.2
        have hga : g a ∈ B a := hgB a (by simp)
        have hgb : g b ∈ B b := hgB b (by simp)
        have hne : g a ≠ g b := fun hEq =>
          Finset.disjoint_left.mp (hB_disj a b hadj.1) hga (hEq ▸ hgb)
        have himg : ({a, b} : Finset (Fin m)).image g = {g a, g b} := by
          simp [Finset.image_insert, Finset.image_singleton]
        have hxyM : (oneSkeleton M).Adj (g a) (g b) := ⟨hne, himg ▸ hgM⟩
        obtain ⟨r1, hr1⟩ := hB_conn a x hx (g a) hga
        obtain ⟨r2, hr2⟩ := ih hq' (g b) hgb y hy
        refine ⟨r1.append (SimpleGraph.Walk.cons hxyM r2), fun z hz => ?_⟩
        rcases walk_mem_support_append r1 (.cons hxyM r2) hz with hz1 | hz2
        · exact Finset.mem_biUnion.mpr ⟨a, haC, hr1 z hz1⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with rfl | hz2'
          · exact Finset.mem_biUnion.mpr ⟨a, haC, hga⟩
          · exact hr2 z hz2'
    exact hlift p hp u huB v hvB
  · intro F hFK
    obtain ⟨g₁, hg₁C, hg₁N⟩ := hC_face F hFK
    obtain ⟨g₂, hg₂B, hg₂M⟩ := hB_face (F.image g₁) hg₁N
    refine ⟨fun w => g₂ (g₁ w), fun w hwF => ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨g₁ w, hg₁C w hwF, hg₂B (g₁ w) (Finset.mem_image_of_mem g₁ hwF)⟩
    · change (F.image (g₂ ∘ g₁)) ∈ M
      rwa [← Finset.image_image]

/-- Helper: to witness `HasSimplicialMinor M (downwardClosure facets)` when `M` is a marginal
scenario, it suffices to witness each facet `F ∈ facets`. -/
private lemma hasSimplicialMinor_downwardClosure {n k : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (facets : List (Finset (Fin k)))
    (B : Fin k → Finset (Fin n))
    (hB_ne : ∀ w, (B w).Nonempty)
    (hB_disj : ∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂))
    (hB_conn : ∀ w, ∀ u ∈ B w, ∀ v ∈ B w,
      ∃ p : (oneSkeleton M).Walk u v, ∀ z ∈ p.support, z ∈ B w)
    (hfacets : ∀ F ∈ facets, ∃ g : Fin k → Fin n, (∀ w ∈ F, g w ∈ B w) ∧ F.image g ∈ M) :
    HasSimplicialMinor M (downwardClosure facets) := by
  refine ⟨B, hB_ne, hB_disj, hB_conn, fun S hS => ?_⟩
  simp only [downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
    decide_eq_true_eq] at hS
  rcases hS with ⟨F, hF, hSF⟩
  obtain ⟨g, hgB, hgM⟩ := hfacets F hF
  exact ⟨g, fun w hw => hgB w (hSF hw), hM (S.image g) (F.image g) (Finset.image_subset_image hSF) hgM⟩

/-- Bridge from 1-skeleton graph minor `HasMinor (oneSkeleton M) H` to a simplicial minor
`HasSimplicialMinor M N` when `N` is a 1-dimensional scenario with 1-skeleton `H` and no
isolated vertices. -/
private lemma hasSimplicialMinor_of_graphMinor {n k : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) {H : SimpleGraph (Fin k)} {N : Finset (Finset (Fin k))}
    (hN_eq : ∀ F ∈ N, F = ∅ ∨ (∃ w : Fin k, F = {w}) ∨ (∃ w₁ w₂ : Fin k, H.Adj w₁ w₂ ∧ F = {w₁, w₂}))
    (hH_noIso : ∀ w : Fin k, ∃ w' : Fin k, H.Adj w w')
    (hH_edge : ∃ a b : Fin k, H.Adj a b)
    (hMin : HasMinor (oneSkeleton M) H) :
    HasSimplicialMinor M N := by
  classical
  rcases hMin with ⟨B, hB_ne, hB_disj, hB_conn, hB_edge⟩
  refine ⟨B, hB_ne, hB_disj, hB_conn, fun F hFN => ?_⟩
  rcases hN_eq F hFN with rfl | ⟨w, rfl⟩ | ⟨w₁, w₂, hadj, rfl⟩
  · rcases hH_edge with ⟨a, b, hab⟩
    obtain ⟨u, _, v, _, huv⟩ := hB_edge a b hab
    exact ⟨fun _ => u, fun _ hw => absurd hw (Finset.notMem_empty _),
      by simpa using hM ∅ {u, v} (Finset.empty_subset _) huv.2⟩
  · rcases hH_noIso w with ⟨w', hww'⟩
    obtain ⟨u, hu, v, _, huv⟩ := hB_edge w w' hww'
    refine ⟨fun _ => u, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hu, ?_⟩
    have hsing : ({u} : Finset (Fin n)) ∈ M :=
      hM {u} {u, v} (by intro z hz; simp at hz ⊢; left; exact hz) huv.2
    simpa [Finset.image_singleton] using hsing
  · obtain ⟨u, hu, v, hv, huv⟩ := hB_edge w₁ w₂ hadj
    have hne : w₁ ≠ w₂ := H.ne_of_adj hadj
    let g : Fin k → Fin n := fun x => if x = w₁ then u else v
    refine ⟨g, fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [g] using hu
      · simpa [g, hne.symm] using hv
    · have himg : ({w₁, w₂} : Finset (Fin k)).image g = {u, v} := by
        ext z; simp [g, hne.symm]
      rw [himg]; exact huv.2

private lemma hasSimplicialMinor_K5_of_graph {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (h : HasMinor (oneSkeleton M) K5Graph) :
    HasSimplicialMinor M K5Scenario := by
  refine hasSimplicialMinor_of_graphMinor hM ?_ ?_ ⟨0, 1, by simp [K5Graph]⟩ h
  · intro S hS
    simp only [K5Scenario, downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hcard : S.card ≤ 2 := by
      rcases hS with h | h | h | h | h | h | h | h | h | h <;>
        exact le_trans (Finset.card_le_card h) (by decide)
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        exact Or.inr (Or.inl ⟨v, rfl⟩)
      · have h2 : S.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, rfl⟩
        exact Or.inr (Or.inr ⟨u, v, huv, rfl⟩)
  · intro w; fin_cases w
    · exact ⟨1, by simp [K5Graph]⟩
    · exact ⟨0, by simp [K5Graph]⟩
    · exact ⟨0, by simp [K5Graph]⟩
    · exact ⟨0, by simp [K5Graph]⟩
    · exact ⟨0, by simp [K5Graph]⟩

private lemma hasSimplicialMinor_W5_of_graph {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (h : HasMinor (oneSkeleton M) W5Graph) :
    HasSimplicialMinor M W5Scenario := by
  refine hasSimplicialMinor_of_graphMinor hM ?_ ?_ ⟨0, 1, by simp [W5Graph, W5Adj]⟩ h
  · intro S hS
    simp only [W5Scenario, downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hsub : ∃ a b : Fin 6, W5Graph.Adj a b ∧ S ⊆ {a, b} := by
      rcases hS with h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, 1, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨0, 2, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨0, 3, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨0, 4, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨0, 5, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨1, 2, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨2, 3, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨3, 4, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨4, 5, by simp [W5Graph, W5Adj], h⟩
      · exact ⟨5, 1, by simp [W5Graph, W5Adj], h⟩
    rcases hsub with ⟨a, b, hab, hSub⟩
    have hcard : S.card ≤ 2 := le_trans (Finset.card_le_card hSub) Finset.card_le_two
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        exact Or.inr (Or.inl ⟨v, rfl⟩)
      · have h2 : S.card = 2 := by omega
        have hEq : S = {a, b} := Finset.eq_of_subset_of_card_le hSub
          (by rw [Finset.card_pair (W5Graph.ne_of_adj hab)]; omega)
        exact Or.inr (Or.inr ⟨a, b, hab, hEq⟩)
  · intro w; fin_cases w
    · exact ⟨1, by simp [W5Graph, W5Adj]⟩
    · exact ⟨0, by simp [W5Graph, W5Adj]⟩
    · exact ⟨0, by simp [W5Graph, W5Adj]⟩
    · exact ⟨0, by simp [W5Graph, W5Adj]⟩
    · exact ⟨0, by simp [W5Graph, W5Adj]⟩
    · exact ⟨0, by simp [W5Graph, W5Adj]⟩

private lemma hasSimplicialMinor_PrismPlus_of_graph {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (h : HasMinor (oneSkeleton M) PrismPlusGraph) :
    HasSimplicialMinor M PrismPlusScenario := by
  refine hasSimplicialMinor_of_graphMinor hM ?_ ?_ ⟨0, 1, by simp [PrismPlusGraph, PrismPlusAdj]⟩ h
  · intro S hS
    simp only [PrismPlusScenario, downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hsub : ∃ a b : Fin 6, PrismPlusGraph.Adj a b ∧ S ⊆ {a, b} := by
      rcases hS with h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, 1, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨1, 2, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨0, 2, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨3, 4, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨4, 5, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨3, 5, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨0, 3, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨1, 4, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨2, 5, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
      · exact ⟨0, 4, by simp [PrismPlusGraph, PrismPlusAdj], h⟩
    rcases hsub with ⟨a, b, hab, hSub⟩
    have hcard : S.card ≤ 2 := le_trans (Finset.card_le_card hSub) Finset.card_le_two
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        exact Or.inr (Or.inl ⟨v, rfl⟩)
      · have h2 : S.card = 2 := by omega
        have hEq : S = {a, b} := Finset.eq_of_subset_of_card_le hSub
          (by rw [Finset.card_pair (PrismPlusGraph.ne_of_adj hab)]; omega)
        exact Or.inr (Or.inr ⟨a, b, hab, hEq⟩)
  · intro w; fin_cases w
    · exact ⟨1, by simp [PrismPlusGraph, PrismPlusAdj]⟩
    · exact ⟨0, by simp [PrismPlusGraph, PrismPlusAdj]⟩
    · exact ⟨0, by simp [PrismPlusGraph, PrismPlusAdj]⟩
    · exact ⟨0, by simp [PrismPlusGraph, PrismPlusAdj]⟩
    · exact ⟨1, by simp [PrismPlusGraph, PrismPlusAdj]⟩
    · exact ⟨2, by simp [PrismPlusGraph, PrismPlusAdj]⟩

/-! ### Section 2: Structural consequences of avoiding `Z₄` and `W₄⁺` -/

/-- Every face of a `Z₄`-minor-free marginal scenario has cardinality at most `3`. -/
lemma card_le_three_of_no_Z4 {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (hZ4 : ¬ HasSimplicialMinor M Z4Scenario) :
    ∀ F ∈ M, F.card ≤ 3 := by
  classical
  intro F hFM
  by_contra hgt
  push Not at hgt
  apply hZ4
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin 4 → Fin n := fun i => (e ⟨i.val, by omega⟩).val
  have hf_inj : Function.Injective f := by
    intro i j hEq
    have h1 := e.injective (Subtype.ext hEq)
    exact Fin.ext (congrArg (Fin.val : Fin F.card → Nat) h1)
  have hf_mem : ∀ i : Fin 4, f i ∈ F := fun i => (e ⟨i.val, by omega⟩).property
  refine ⟨fun i => {f i}, fun i => ⟨f i, Finset.mem_singleton_self _⟩,
    fun i j hij => Finset.disjoint_singleton.mpr (fun hEq => hij (hf_inj hEq)),
    fun i u hu v hv => by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz]; exact Finset.mem_singleton_self _⟩,
    fun S _ => ⟨f, fun w _ => Finset.mem_singleton_self _, ?_⟩⟩
  refine hM (S.image f) F ?_ hFM
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact hf_mem i

/-- Helper: single-edge contraction minor for a 5-vertex scenario `W4PlusScenario` where branch
`3` is `{c, r}` (connected by `(oneSkeleton M).Adj c r`) and the other four branches are
singletons `{a}, {b}, {p}, {q}`. -/
private lemma hasSimplicialMinor_W4Plus_contract {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) {a b p c r q : Fin n}
    (hnd : [a, b, p, c, r, q].Nodup)
    (hcr : (oneSkeleton M).Adj c r)
    (habp : ({a, b, p} : Finset (Fin n)) ∈ M)
    (har : (oneSkeleton M).Adj a r)
    (haq : (oneSkeleton M).Adj a q)
    (hpc : (oneSkeleton M).Adj p c)
    (hcq : (oneSkeleton M).Adj c q)
    (hqb : (oneSkeleton M).Adj q b) :
    HasSimplicialMinor M W4PlusScenario := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, hap, hac, har_ne, haq_ne⟩, ⟨hbp, hbc, hbr, hbq⟩,
    ⟨hpc_ne, hpr, hpq⟩, ⟨hcr_ne, hcq_ne⟩, hrq⟩
  let B : Fin 5 → Finset (Fin n) := ![{a}, {b}, {p}, {c, r}, {q}]
  refine hasSimplicialMinor_downwardClosure hM _ B ?_ ?_ ?_ ?_
  · intro w; fin_cases w <;> simp [B]
  · intro w₁ w₂ hne
    fin_cases w₁ <;> fin_cases w₂ <;> first | exact absurd rfl hne |
      (simp [B, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right]
       tauto)
  · intro w u hu v hv
    fin_cases w
    · simp [B] at hu hv
      subst hu; subst hv
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at hu hv
      subst hu; subst hv
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at hu hv
      subst hu; subst hv
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
      · exact ⟨SimpleGraph.Walk.cons hcr .nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [B]⟩
      · exact ⟨SimpleGraph.Walk.cons hcr.symm .nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [B]⟩
      · exact ⟨SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at hu hv
      subst hu; subst hv
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨![a, b, p, c, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({0, 1, 2} : Finset (Fin 5)).image ![a, b, p, c, q] = {a, b, p} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact habp
    · refine ⟨![a, b, p, r, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({0, 3} : Finset (Fin 5)).image ![a, b, p, r, q] = {a, r} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact har.2
    · refine ⟨![a, b, p, c, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({0, 4} : Finset (Fin 5)).image ![a, b, p, c, q] = {a, q} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact haq.2
    · refine ⟨![a, b, p, c, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({2, 3} : Finset (Fin 5)).image ![a, b, p, c, q] = {p, c} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact hpc.2
    · refine ⟨![a, b, p, c, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({3, 4} : Finset (Fin 5)).image ![a, b, p, c, q] = {c, q} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact hcq.2
    · refine ⟨![a, b, p, c, q], fun w hw => ?_, ?_⟩
      · fin_cases w <;> simp_all [B]
      · have : ({4, 1} : Finset (Fin 5)).image ![a, b, p, c, q] = {q, b} := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [this]; exact hqb.2

/-- Helper: direct 5-vertex subcomplex witness for `W4PlusScenario`. -/
private lemma hasSimplicialMinor_W4Plus_sub {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) {a b p c q : Fin n}
    (hnd : [a, b, p, c, q].Nodup)
    (habp : ({a, b, p} : Finset (Fin n)) ∈ M)
    (hac : (oneSkeleton M).Adj a c)
    (haq : (oneSkeleton M).Adj a q)
    (hpc : (oneSkeleton M).Adj p c)
    (hcq : (oneSkeleton M).Adj c q)
    (hqb : (oneSkeleton M).Adj q b) :
    HasSimplicialMinor M W4PlusScenario := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, hap, hac_ne, haq_ne⟩, ⟨hbp, hbc, hbq⟩, ⟨hpc_ne, hpq⟩, hcq_ne⟩
  let g : Fin 5 → Fin n := ![a, b, p, c, q]
  let B : Fin 5 → Finset (Fin n) := fun w => {g w}
  refine hasSimplicialMinor_downwardClosure hM _ B
    (fun w => ⟨g w, Finset.mem_singleton_self _⟩) ?_ ?_ ?_
  · intro w₁ w₂ hne
    fin_cases w₁ <;> fin_cases w₂ <;> first | exact absurd rfl hne |
      (simp [B, g]
       tauto)
  · intro w u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact ⟨SimpleGraph.Walk.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact Finset.mem_singleton_self _⟩
  · intro F hF
    refine ⟨g, fun w _ => Finset.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · have : ({0, 1, 2} : Finset (Fin 5)).image g = {a, b, p} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact habp
    · have : ({0, 3} : Finset (Fin 5)).image g = {a, c} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact hac.2
    · have : ({0, 4} : Finset (Fin 5)).image g = {a, q} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact haq.2
    · have : ({2, 3} : Finset (Fin 5)).image g = {p, c} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact hpc.2
    · have : ({3, 4} : Finset (Fin 5)).image g = {c, q} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact hcq.2
    · have : ({4, 1} : Finset (Fin 5)).image g = {q, b} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact hqb.2

/-- Every 3-clique in `PrismGraph` is either `{0, 1, 2}` or `{3, 4, 5}`. -/
private lemma prism_clique3 (a b c : Fin 6)
    (hab : PrismGraph.Adj a b) (hac : PrismGraph.Adj a c) (hbc : PrismGraph.Adj b c) :
    ({a, b, c} : Finset (Fin 6)) = {0, 1, 2} ∨ ({a, b, c} : Finset (Fin 6)) = {3, 4, 5} := by
  change PrismAdj a b at hab
  change PrismAdj a c at hac
  change PrismAdj b c at hbc
  revert a b c hab hac hbc
  decide

/-- Helper: given six distinct vertices `v0..v5` in `M` with `{v0, v1, v2} ∈ M` and the
prism-rung edges `v0-v3, v3-v5, v3-v4, v2-v5, v5-v4, v4-v1`, contracting `v0-v3` gives `W₄⁺`. -/
private lemma hasSimplicialMinor_W4Plus_of_prism_tri {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (e : Fin n ≃ Fin 6)
    (i0 i1 i2 i3 i4 i5 : Fin 6)
    (hnd : [i0, i1, i2, i3, i4, i5].Nodup)
    (htri : ({e.symm i0, e.symm i1, e.symm i2} : Finset (Fin n)) ∈ M)
    (h03 : (oneSkeleton M).Adj (e.symm i0) (e.symm i3))
    (h35 : (oneSkeleton M).Adj (e.symm i3) (e.symm i5))
    (h34 : (oneSkeleton M).Adj (e.symm i3) (e.symm i4))
    (h25 : (oneSkeleton M).Adj (e.symm i2) (e.symm i5))
    (h54 : (oneSkeleton M).Adj (e.symm i5) (e.symm i4))
    (h41 : (oneSkeleton M).Adj (e.symm i4) (e.symm i1)) :
    HasSimplicialMinor M W4PlusScenario := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨h01, h02, h03ne, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25ne⟩, ⟨h34ne, h35ne⟩, h45⟩
  let B : Fin 5 → Finset (Fin n) := ![{e.symm i0, e.symm i3}, {e.symm i1}, {e.symm i2}, {e.symm i5}, {e.symm i4}]
  refine hasSimplicialMinor_downwardClosure hM _ B ?_ ?_ ?_ ?_
  · intro x; fin_cases x <;> simp [B]
  · intro x y hne
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne |
      (simp [B, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
        e.symm.injective.eq_iff]; tauto)
  · intro x a ha b hb
    fin_cases x
    · simp [B] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
      · exact ⟨.cons h03 .nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [B]⟩
      · exact ⟨.cons h03.symm .nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> simp [B]⟩
      · exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at ha hb; subst ha; subst hb
      exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at ha hb; subst ha; subst hb
      exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at ha hb; subst ha; subst hb
      exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
    · simp [B] at ha hb; subst ha; subst hb
      exact ⟨.nil, fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; simp [B]⟩
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({0, 1, 2} : Finset (Fin 5)).image ![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i0, e.symm i1, e.symm i2} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact htri
    · refine ⟨![e.symm i3, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({0, 3} : Finset (Fin 5)).image ![e.symm i3, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i3, e.symm i5} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact h35.2
    · refine ⟨![e.symm i3, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({0, 4} : Finset (Fin 5)).image ![e.symm i3, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i3, e.symm i4} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact h34.2
    · refine ⟨![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({2, 3} : Finset (Fin 5)).image ![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i2, e.symm i5} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact h25.2
    · refine ⟨![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({3, 4} : Finset (Fin 5)).image ![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i5, e.symm i4} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact h54.2
    · refine ⟨![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4], fun x hx => by fin_cases x <;> simp_all [B], ?_⟩
      have : ({4, 1} : Finset (Fin 5)).image ![e.symm i0, e.symm i1, e.symm i2, e.symm i5, e.symm i4] =
          {e.symm i4, e.symm i1} := by simp [Finset.image_insert, Finset.image_singleton]
      rw [this]; exact h41.2

/-- If `oneSkeleton M ≅ PrismGraph` and `M` avoids `W₄⁺`, then `M` contains NO 3-element faces
(filling either prism triangle and contracting a rung produces `W₄⁺`). -/
lemma no_tri_of_isPrism {n : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) (hW4 : ¬ HasSimplicialMinor M W4PlusScenario)
    (e : Fin n ≃ Fin 6)
    (he : ∀ u v : Fin n, (oneSkeleton M).Adj u v ↔ PrismGraph.Adj (e u) (e v)) :
    ∀ T ∈ M, T.card ≠ 3 := by
  classical
  intro T hTM hT3
  rcases Finset.card_eq_three.mp hT3 with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hadj_uv : (oneSkeleton M).Adj u v :=
    ⟨huv, hM {u, v} {u, v, w} (by intro x hx; simp at hx ⊢; tauto) hTM⟩
  have hadj_uw : (oneSkeleton M).Adj u w :=
    ⟨huw, hM {u, w} {u, v, w} (by intro x hx; simp at hx ⊢; tauto) hTM⟩
  have hadj_vw : (oneSkeleton M).Adj v w :=
    ⟨hvw, hM {v, w} {u, v, w} (by intro x hx; simp at hx ⊢; tauto) hTM⟩
  have hcl := prism_clique3 (e u) (e v) (e w)
    ((he u v).mp hadj_uv) ((he u w).mp hadj_uw) ((he v w).mp hadj_vw)
  have hT_eq : ∀ s : Finset (Fin 6), ({e u, e v, e w} : Finset (Fin 6)) = s →
      s.image e.symm = {u, v, w} := by
    intro s hs; rw [← hs]
    simp [Finset.image_insert, Finset.image_singleton]
  have hadj_symm : ∀ i j : Fin 6, PrismAdj i j → (oneSkeleton M).Adj (e.symm i) (e.symm j) :=
    fun i j hij => (he (e.symm i) (e.symm j)).mpr (by simpa [PrismGraph] using hij)
  apply hW4
  rcases hcl with h012 | h345
  · have h012M : ({e.symm 0, e.symm 1, e.symm 2} : Finset (Fin n)) ∈ M := by
      have h1 := hT_eq {0, 1, 2} h012
      simp only [Finset.image_insert, Finset.image_singleton] at h1
      rwa [h1]
    exact hasSimplicialMinor_W4Plus_of_prism_tri hM e 0 1 2 3 4 5 (by simp) h012M
      (hadj_symm 0 3 (by simp [PrismAdj])) (hadj_symm 3 5 (by simp [PrismAdj]))
      (hadj_symm 3 4 (by simp [PrismAdj])) (hadj_symm 2 5 (by simp [PrismAdj]))
      (hadj_symm 5 4 (by simp [PrismAdj])) (hadj_symm 4 1 (by simp [PrismAdj]))
  · have h345M : ({e.symm 3, e.symm 4, e.symm 5} : Finset (Fin n)) ∈ M := by
      have h1 := hT_eq {3, 4, 5} h345
      simp only [Finset.image_insert, Finset.image_singleton] at h1
      rwa [h1]
    exact hasSimplicialMinor_W4Plus_of_prism_tri hM e 3 4 5 0 1 2 (by simp) h345M
      (hadj_symm 3 0 (by simp [PrismAdj])) (hadj_symm 0 2 (by simp [PrismAdj]))
      (hadj_symm 0 1 (by simp [PrismAdj])) (hadj_symm 5 2 (by simp [PrismAdj]))
      (hadj_symm 2 1 (by simp [PrismAdj])) (hadj_symm 1 4 (by simp [PrismAdj]))

/-- In a 3-connected `W₄⁺`-minor-free scenario on `n ≥ 5` vertices whose 1-skeleton has a 3-vertex
cover `{v0, v1, v2}`, the ONLY possible 3-element face in `M` is the spine `{v0, v1, v2}`. -/
lemma only_spine_tri_of_3vc_ge5 {n : Nat} (hn5 : 5 ≤ n) {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M)
    (h3 : IsKConnected (oneSkeleton M) 3)
    (hW4 : ¬ HasSimplicialMinor M W4PlusScenario)
    {v0 v1 v2 : Fin n} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hcov : ∀ x y : Fin n, (oneSkeleton M).Adj x y →
      x ∈ ({v0, v1, v2} : Finset (Fin n)) ∨ y ∈ ({v0, v1, v2} : Finset (Fin n))) :
    ∀ T ∈ M, T.card = 3 → T = {v0, v1, v2} := by
  classical
  set S : Finset (Fin n) := {v0, v1, v2}
  set P : Finset (Fin n) := Finset.univ \ S
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hPcard : 2 ≤ P.card := by
    have h1 : P.card = (Finset.univ : Finset (Fin n)).card - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    rw [Finset.card_univ, Fintype.card_fin, hScard] at h1
    omega
  have hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ (oneSkeleton M).Adj x y := by
    intro x hx y hy hxy
    rcases hcov x y hxy with hxS | hyS
    · exact (Finset.mem_sdiff.mp hx).2 hxS
    · exact (Finset.mem_sdiff.mp hy).2 hyS
  -- Every `p ∈ P` has degree `≥ 3` and all neighbors inside `S` (size 3), so `p` is adj to all of `S`!
  have hP_adj_S : ∀ p ∈ P, ∀ s ∈ S, (oneSkeleton M).Adj p s := by
    intro p hp s hs
    let Np := Finset.univ.filter (fun u => (oneSkeleton M).Adj p u)
    have hNp_sub : Np ⊆ S := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      by_contra huS
      exact hPindep p hp u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩) hadj
    have hNp_ge : 3 ≤ Np.card := degree_ge_of_isKConnected h3 p
    have hNp_eq : Np = S := Finset.eq_of_subset_of_card_le hNp_sub (by omega)
    exact (Finset.mem_filter.mp (hNp_eq.symm ▸ hs)).2
  intro T hTM hT3
  by_contra hneS
  -- `T` is not `S`, so `T` contains some `p ∈ P`!
  have hex_p : ∃ p ∈ T, p ∈ P := by
    by_contra hno; push Not at hno
    have hsub : T ⊆ S := fun x hx => by
      by_contra hxS; exact hno x hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩)
    exact hneS (Finset.eq_of_subset_of_card_le hsub (by omega))
  rcases hex_p with ⟨p, hpT, hpP⟩
  have hpNotS : p ∉ S := (Finset.mem_sdiff.mp hpP).2
  -- The remaining 2 elements `T.erase p` must both lie in `S` (since `T` is a clique and `P` is independent)!
  have hTp_card : (T.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpT, hT3]
  rcases Finset.card_eq_two.mp hTp_card with ⟨va, vb, hab, hTp_eq⟩
  have hvaT : va ∈ T := Finset.mem_of_mem_erase (hTp_eq ▸ Finset.mem_insert_self va {vb})
  have hvbT : vb ∈ T := Finset.mem_of_mem_erase (hTp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))
  have hva_ne_p : va ≠ p := (Finset.mem_erase.mp (hTp_eq ▸ Finset.mem_insert_self va {vb})).1
  have hvb_ne_p : vb ≠ p := (Finset.mem_erase.mp (hTp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))).1
  have hvaS : va ∈ S := by
    by_contra hnot
    have hadj : (oneSkeleton M).Adj p va :=
      ⟨hva_ne_p.symm, hM {p, va} T (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) hTM⟩
    exact hPindep p hpP va (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hadj
  have hvbS : vb ∈ S := by
    by_contra hnot
    have hadj : (oneSkeleton M).Adj p vb :=
      ⟨hvb_ne_p.symm, hM {p, vb} T (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) hTM⟩
    exact hPindep p hpP vb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hadj
  have hT_abp : T = {va, vb, p} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxp : x = p
    · subst hxp; simp [hpT]
    · have := congrArg (x ∈ ·) hTp_eq
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  have habpM : ({va, vb, p} : Finset (Fin n)) ∈ M := hT_abp ▸ hTM
  -- Let `vc` be the unique third vertex in `S \ {va, vb}`!
  have hSrem_card : (S \ {va, vb}).card = 1 := by
    have hsub : ({va, vb} : Finset (Fin n)) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hScard, Finset.card_pair hab]
  rcases Finset.card_eq_one.mp hSrem_card with ⟨vc, hvc_eq⟩
  have hvc_mem : vc ∈ S \ {va, vb} := hvc_eq ▸ Finset.mem_singleton_self vc
  have hvcS : vc ∈ S := (Finset.mem_sdiff.mp hvc_mem).1
  have hvc_ne_a : vc ≠ va := fun h => (Finset.mem_sdiff.mp hvc_mem).2 (by simp [h])
  have hvc_ne_b : vc ≠ vb := fun h => (Finset.mem_sdiff.mp hvc_mem).2 (by simp [h])
  have hvc_ne_p : vc ≠ p := fun h => hpNotS (h ▸ hvcS)
  have hS_eq_abc : S = {va, vb, vc} := by
    have habc_card : ({va, vb, vc} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hvc_ne_a.symm]), Finset.card_pair hvc_ne_b.symm]
    symm; refine Finset.eq_of_subset_of_card_le ?_ (by omega)
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  -- Pick `q ∈ P \ {p}` (exists since `P.card ≥ 2`).
  have hPq_pos : 0 < (P.erase p).card := by rw [Finset.card_erase_of_mem hpP]; omega
  rcases Finset.card_pos.mp hPq_pos with ⟨q, hq_er⟩
  have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
  have hqP : q ∈ P := (Finset.mem_erase.mp hq_er).2
  have hqNotS : q ∉ S := (Finset.mem_sdiff.mp hqP).2
  have hqa : q ≠ va := fun h => hqNotS (h ▸ hvaS)
  have hqb : q ≠ vb := fun h => hqNotS (h ▸ hvbS)
  have hqc : q ≠ vc := fun h => hqNotS (h ▸ hvcS)
  have hpc_adj : (oneSkeleton M).Adj p vc := hP_adj_S p hpP vc hvcS
  have hqa_adj : (oneSkeleton M).Adj va q := (hP_adj_S q hqP va hvaS).symm
  have hqb_adj : (oneSkeleton M).Adj q vb := hP_adj_S q hqP vb hvbS
  have hqc_adj : (oneSkeleton M).Adj vc q := (hP_adj_S q hqP vc hvcS).symm
  apply hW4
  by_cases hca : (oneSkeleton M).Adj va vc
  · -- Case 1: `va - vc` is an edge → direct `W4Plus` subcomplex!
    exact hasSimplicialMinor_W4Plus_sub hM
      (by simp [hab, hva_ne_p, hvc_ne_a.symm, hqa.symm, hvb_ne_p, hvc_ne_b.symm, hqb.symm,
            hvc_ne_p.symm, hqp.symm, hqc.symm])
      habpM hca hqa_adj hpc_adj hqc_adj hqb_adj
  · by_cases hcb : (oneSkeleton M).Adj vb vc
    · -- Case 2: `vb - vc` is an edge → swap `va` and `vb`!
      have hbapM : ({vb, va, p} : Finset (Fin n)) ∈ M := by
        have hEq : ({vb, va, p} : Finset (Fin n)) = {va, vb, p} := by ext x; simp; tauto
        rwa [hEq]
      exact hasSimplicialMinor_W4Plus_sub hM
        (by simp [hab.symm, hvb_ne_p, hvc_ne_b.symm, hqb.symm, hva_ne_p, hvc_ne_a.symm, hqa.symm,
              hvc_ne_p.symm, hqp.symm, hqc.symm])
        hbapM hcb hqb_adj.symm hpc_adj hqc_adj hqa_adj.symm
    · -- Case 3: `vc` has NO edges to `va` or `vb`! Since `deg(vc) ≥ 3`, `vc` has a neighbor `r ∈ P \ {p, q}`!
      let Nvc := Finset.univ.filter (fun u => (oneSkeleton M).Adj vc u)
      have hNvc_ge : 3 ≤ Nvc.card := degree_ge_of_isKConnected h3 vc
      have hNvc_subP : Nvc ⊆ P := by
        intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS => ?_⟩
        rw [hS_eq_abc] at huS
        simp only [Finset.mem_insert, Finset.mem_singleton] at huS
        rcases huS with rfl | rfl | rfl
        · exact hca hadj.symm
        · exact hcb hadj.symm
        · exact (oneSkeleton M).ne_of_adj hadj rfl
      have hrem_pos : 0 < (Nvc \ {p, q}).card := by
        have h1 : (({p, q} : Finset (Fin n)) ∩ Nvc).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_le_two
        have h2 : (Nvc \ {p, q}).card = Nvc.card - (({p, q} : Finset (Fin n)) ∩ Nvc).card :=
          Finset.card_sdiff
        omega
      rcases Finset.card_pos.mp hrem_pos with ⟨r, hr_mem⟩
      have hrNvc : r ∈ Nvc := (Finset.mem_sdiff.mp hr_mem).1
      have hr_notpq : r ∉ ({p, q} : Finset (Fin n)) := (Finset.mem_sdiff.mp hr_mem).2
      have hrp : r ≠ p := fun h => hr_notpq (by simp [h])
      have hrq : r ≠ q := fun h => hr_notpq (by simp [h])
      have hrP : r ∈ P := hNvc_subP hrNvc
      have hrNotS : r ∉ S := (Finset.mem_sdiff.mp hrP).2
      have hra : r ≠ va := fun h => hrNotS (h ▸ hvaS)
      have hrb : r ≠ vb := fun h => hrNotS (h ▸ hvbS)
      have hrc : r ≠ vc := fun h => hrNotS (h ▸ hvcS)
      have hcr_adj : (oneSkeleton M).Adj vc r := (Finset.mem_filter.mp hrNvc).2
      have har_adj : (oneSkeleton M).Adj va r := (hP_adj_S r hrP va hvaS).symm
      exact hasSimplicialMinor_W4Plus_contract hM
        (by simp [hab, hva_ne_p, hvc_ne_a.symm, hra.symm, hqa.symm, hvb_ne_p, hvc_ne_b.symm,
              hrb.symm, hqb.symm, hvc_ne_p.symm, hrp.symm, hqp.symm, hrc.symm, hqc.symm, hrq])
        hcr_adj habpM har_adj hqa_adj hpc_adj hqc_adj hqb_adj

/-- On `n = 4` with a 3-connected 1-skeleton (`K₄`), avoiding `Z₄` implies `M` has at most one
3-element face. -/
lemma at_most_one_tri_of_n4 {M : Finset (Finset (Fin 4))}
    (hM : IsMarginalScenario M)
    (h3 : IsKConnected (oneSkeleton M) 3)
    (hZ4 : ¬ HasSimplicialMinor M Z4Scenario) :
    ∀ T₁ ∈ M, ∀ T₂ ∈ M, T₁.card = 3 → T₂.card = 3 → T₁ = T₂ := by
  classical
  -- On `Fin 4`, `3`-connected means every pair of distinct vertices is adjacent (`K₄`)!
  have hK4 : ∀ x y : Fin 4, x ≠ y → (oneSkeleton M).Adj x y := by
    intro x y hxy
    let Nx := Finset.univ.filter (fun u => (oneSkeleton M).Adj x u)
    have hNx_sub : Nx ⊆ Finset.univ.erase x := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨((oneSkeleton M).ne_of_adj (Finset.mem_filter.mp hu).2).symm, Finset.mem_univ u⟩
    have hNx_ge : 3 ≤ Nx.card := degree_ge_of_isKConnected h3 x
    have her_card : (Finset.univ.erase x : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hNx_eq : Nx = Finset.univ.erase x := Finset.eq_of_subset_of_card_le hNx_sub (by omega)
    exact (Finset.mem_filter.mp (hNx_eq.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)).2
  intro T₁ hT₁ T₂ hT₂ hc₁ hc₂
  by_contra hne
  have hdiff1_pos : 0 < (T₁ \ T₂).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hsub; exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hdiff2_pos : 0 < (T₂ \ T₁).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hsub; exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases Finset.card_pos.mp hdiff1_pos with ⟨a, ha⟩
  rcases Finset.card_pos.mp hdiff2_pos with ⟨b, hb⟩
  have ha1 : a ∈ T₁ := (Finset.mem_sdiff.mp ha).1
  have ha2 : a ∉ T₂ := (Finset.mem_sdiff.mp ha).2
  have hb2 : b ∈ T₂ := (Finset.mem_sdiff.mp hb).1
  have hb1 : b ∉ T₁ := (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h => hb1 (h ▸ ha1)
  have hinter_card : (T₁ ∩ T₂).card = 2 := by
    have hun := Finset.card_union_add_card_inter T₁ T₂
    have hun_le : (T₁ ∪ T₂).card ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T₁ ∪ T₂)
    have hint_lt : (T₁ ∩ T₂).card < 3 := by
      have hss : T₁ ∩ T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun hEq => ha2 (Finset.mem_inter.mp (hEq ▸ ha1)).2⟩
      have := Finset.card_lt_card hss; omega
    omega
  rcases Finset.card_eq_two.mp hinter_card with ⟨c, d, hcd, hinter_eq⟩
  have hc1 : c ∈ T₁ := (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_insert_self c {d})).1
  have hc2' : c ∈ T₂ := (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_insert_self c {d})).2
  have hd1 : d ∈ T₁ := (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1
  have hd2 : d ∈ T₂ := (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
  have hac : a ≠ c := fun h => ha2 (h ▸ hc2')
  have had : a ≠ d := fun h => ha2 (h ▸ hd2)
  have hbc : b ≠ c := fun h => hb1 (h ▸ hc1)
  have hbd : b ≠ d := fun h => hb1 (h ▸ hd1)
  have hT₁_eq : ({a, c, d} : Finset (Fin 4)) = T₁ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd, hc₁]
  have hT₂_eq : ({b, c, d} : Finset (Fin 4)) = T₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd, hc₂]
  apply hZ4
  let g : Fin 4 → Fin 4 := ![a, b, c, d]
  refine hasSimplicialMinor_downwardClosure hM _ (fun w => {g w})
    (fun w => ⟨g w, Finset.mem_singleton_self _⟩) ?_ ?_ ?_
  · intro w₁ w₂ hne'
    fin_cases w₁ <;> fin_cases w₂ <;> first | exact absurd rfl hne' |
      (simp [g]
       tauto)
  · intro w u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact ⟨.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact Finset.mem_singleton_self _⟩
  · intro F hF
    refine ⟨g, fun _ _ => Finset.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · have : ({0, 2, 3} : Finset (Fin 4)).image g = {a, c, d} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this, hT₁_eq]; exact hT₁
    · have : ({1, 2, 3} : Finset (Fin 4)).image g = {b, c, d} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this, hT₂_eq]; exact hT₂
    · have : ({0, 1} : Finset (Fin 4)).image g = {a, b} := by
        simp [g, Finset.image_insert, Finset.image_singleton]
      rw [this]; exact (hK4 a b hab).2

/-! ### Section 3: Simplicial induced-subcomplex and 2-separator virtual-edge minor lemmas -/

/-- The induced subcomplex of `M` on `U` indexed by `e : Fin m ≃ U` is a marginal scenario and a
simplicial minor of `M`. -/
private lemma hasSimplicialMinor_induced {n m : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M) {U : Finset (Fin n)} (e : Fin m ≃ U) :
    let M' : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun F => F.image (fun i => (e i).val) ∈ M)
    IsMarginalScenario M' ∧ HasSimplicialMinor M M' := by
  classical
  intro M'
  refine ⟨?_, ?_⟩
  · intro S T hST hTM'
    simp only [M', Finset.mem_filter, Finset.mem_univ, true_and] at hTM' ⊢
    exact hM _ _ (Finset.image_subset_image hST) hTM'
  · refine ⟨fun i => {(e i).val}, fun i => ⟨(e i).val, Finset.mem_singleton_self _⟩,
      fun i j hij => Finset.disjoint_singleton.mpr (fun hEq => hij (e.injective (Subtype.ext hEq))),
      fun i u hu v hv => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact ⟨.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact Finset.mem_singleton_self _⟩,
      fun F hFM' => ?_⟩
    simp only [M', Finset.mem_filter, Finset.mem_univ, true_and] at hFM'
    exact ⟨fun i => (e i).val, fun _ _ => Finset.mem_singleton_self _, hFM'⟩

/-- **Simplicial 2-Separator Virtual-Edge Minor Lemma:** Given a connected component `C` of
`oneSkeleton M \ {a, b}` disjoint from `U` such that both `a ∈ U` and `b ∈ U` have neighbors in
`C`, adding the virtual edge `{a, b}` to the induced subcomplex `M[U]` yields a marginal scenario
that is STILL a simplicial minor of `M` (preserving every filled triangle in `U` verbatim!). -/
private lemma hasSimplicialMinor_add_virtual_edge {n m : Nat} {M : Finset (Finset (Fin n))}
    (hM : IsMarginalScenario M)
    {a b : Fin n} (hab : a ≠ b)
    {C : Finset (Fin n)}
    (hC_conn : ∀ u ∈ C, ∀ v ∈ C, ∃ p : (oneSkeleton M).Walk u v, ∀ x ∈ p.support, x ∈ C)
    (ha_nbr : ∃ x ∈ C, (oneSkeleton M).Adj a x)
    (hb_nbr : ∃ y ∈ C, (oneSkeleton M).Adj b y)
    {U : Finset (Fin n)} (haU : a ∈ U) (hbU : b ∈ U) (hUC_disj : Disjoint U C)
    (e : Fin m ≃ U) :
    let a' : Fin m := e.symm ⟨a, haU⟩
    let b' : Fin m := e.symm ⟨b, hbU⟩
    let M' : Finset (Finset (Fin m)) :=
      insert {a', b'} (Finset.univ.filter (fun F => F.image (fun i => (e i).val) ∈ M))
    IsMarginalScenario M' ∧ HasSimplicialMinor M M' := by
  classical
  intro a' b' M'
  have ha'b' : a' ≠ b' := fun hEq => hab (congrArg Subtype.val (e.symm.injective hEq))
  have hea' : (e a').val = a := by simp [a']
  have heb' : (e b').val = b := by simp [b']
  rcases ha_nbr with ⟨xa, hxaC, haxa⟩
  rcases hb_nbr with ⟨yb, hybC, hbyb⟩
  have haM : ({a} : Finset (Fin n)) ∈ M :=
    hM {a} {a, xa} (by intro z hz; simp at hz ⊢; left; exact hz) haxa.2
  have hbM : ({b} : Finset (Fin n)) ∈ M :=
    hM {b} {b, yb} (by intro z hz; simp at hz ⊢; left; exact hz) hbyb.2
  have hempM : (∅ : Finset (Fin n)) ∈ M := hM ∅ {a} (Finset.empty_subset _) haM
  refine ⟨?_, ?_⟩
  · -- `IsMarginalScenario M'`
    intro S T hST hTM'
    rcases Finset.mem_insert.mp hTM' with rfl | hTfilt
    · -- `S ⊆ {a', b'}`
      by_cases hEq : S = {a', b'}
      · rw [hEq]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hScard : S.card ≤ 1 := by
          have hss : S ⊂ {a', b'} := Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩
          have hlt := Finset.card_lt_card hss
          rw [Finset.card_pair ha'b'] at hlt; omega
        by_cases h0 : S.card = 0
        · rw [Finset.card_eq_zero.mp h0]; simpa using hempM
        · have h1 : S.card = 1 := by omega
          rcases Finset.card_eq_one.mp h1 with ⟨w, rfl⟩
          have hw : w ∈ ({a', b'} : Finset (Fin m)) := hST (Finset.mem_singleton_self w)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · simpa [Finset.image_singleton, hea'] using haM
          · simpa [Finset.image_singleton, heb'] using hbM
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTfilt ⊢
      exact hM _ _ (Finset.image_subset_image hST) hTfilt
  · -- `HasSimplicialMinor M M'` via `B i = if (e i).val = a then insert a C else {(e i).val}`
    let B : Fin m → Finset (Fin n) := fun i =>
      if (e i).val = a then insert a C else {(e i).val}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [B]; split_ifs
      · exact ⟨a, Finset.mem_insert_self a C⟩
      · exact ⟨(e i).val, Finset.mem_singleton_self _⟩
    · intro i j hij
      have hne : (e i).val ≠ (e j).val := fun hEq => hij (e.injective (Subtype.ext hEq))
      dsimp only [B]
      by_cases hi : (e i).val = a <;> by_cases hj : (e j).val = a
      · exact absurd (hi.trans hj.symm) hne
      · simp only [hi, hj, ↓reduceIte]
        rw [Finset.disjoint_singleton_right, Finset.mem_insert]
        rintro (hEq | hmem)
        · exact hj hEq
        · exact Finset.disjoint_left.mp hUC_disj (e j).property hmem
      · simp only [hi, hj, ↓reduceIte]
        rw [Finset.disjoint_singleton_left, Finset.mem_insert]
        rintro (hEq | hmem)
        · exact hi hEq
        · exact Finset.disjoint_left.mp hUC_disj (e i).property hmem
      · simp only [hi, hj, ↓reduceIte]
        exact Finset.disjoint_singleton.mpr hne
    · intro i u hu v hv
      dsimp only [B] at hu hv ⊢
      by_cases hi : (e i).val = a
      · simp only [hi, ↓reduceIte] at hu hv ⊢
        rcases Finset.mem_insert.mp hu with rfl | huC <;>
        rcases Finset.mem_insert.mp hv with rfl | hvC
        · exact ⟨.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact Finset.mem_insert_self _ C⟩
        · obtain ⟨p, hp⟩ := hC_conn xa hxaC v hvC
          refine ⟨.cons haxa p, fun z hz => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact Finset.mem_insert_self _ C
          · exact Finset.mem_insert_of_mem (hp z hz')
        · obtain ⟨p, hp⟩ := hC_conn u huC xa hxaC
          refine ⟨(p.append (.cons haxa.symm .nil)), fun z hz => ?_⟩
          rcases walk_mem_support_append p (.cons haxa.symm .nil) hz with hz1 | hz2
          · exact Finset.mem_insert_of_mem (hp z hz1)
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz2
            rcases hz2 with rfl | rfl
            · exact Finset.mem_insert_of_mem hxaC
            · exact Finset.mem_insert_self _ C
        · obtain ⟨p, hp⟩ := hC_conn u huC v hvC
          exact ⟨p, fun z hz => Finset.mem_insert_of_mem (hp z hz)⟩
      · simp only [hi, ↓reduceIte] at hu hv ⊢
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact ⟨.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact Finset.mem_singleton_self _⟩
    · intro F hFM'
      rcases Finset.mem_insert.mp hFM' with rfl | hFfilt
      · -- Virtual edge `{a', b'}`: witness via `a' ↦ yb ∈ C ⊆ B a'`, `b' ↦ b ∈ B b'`!
        let g : Fin m → Fin n := fun i => if i = a' then yb else b
        refine ⟨g, fun i hi => ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp only [g, ↓reduceIte, B, hea']
            exact Finset.mem_insert_of_mem hybC
          · simp only [g, ha'b'.symm, ↓reduceIte, B, heb', hab.symm]
            exact Finset.mem_singleton_self b
        · have himg : ({a', b'} : Finset (Fin m)).image g = {yb, b} := by
            ext z; simp [g, ha'b'.symm]
          rw [himg, Finset.pair_comm]
          exact hbyb.2
      · -- Existing face `F`: witness via `g i := (e i).val ∈ B i`!
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hFfilt
        refine ⟨fun i => (e i).val, fun i _ => ?_, hFfilt⟩
        dsimp only [B]
        by_cases hi : (e i).val = a
        · simp only [hi, ↓reduceIte]; exact Finset.mem_insert_self a C
        · simp only [hi, ↓reduceIte]; exact Finset.mem_singleton_self _

/-! ### Section 4: Polymatroid pullback and main realization theorem -/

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

/-- **Main Positive-Side Theorem:** Every rational polymatroid on a marginal scenario `M` avoiding
all five forbidden simplicial minors `{K₅, W₅, Prism⁺, W₄⁺, Z₄}` admits an exact scaled binary
vector-subspace realization matching all observed singletons, edges, and filled triangles of `M`. -/
theorem realize_simplicial_minor_free :
    ∀ (n : Nat) (M : Finset (Finset (Fin n))),
      IsMarginalScenario M →
      ¬ HasSimplicialMinor M K5Scenario →
      ¬ HasSimplicialMinor M W5Scenario →
      ¬ HasSimplicialMinor M PrismPlusScenario →
      ¬ HasSimplicialMinor M W4PlusScenario →
      ¬ HasSimplicialMinor M Z4Scenario →
      ∀ {h : Finset (Fin n) → ℚ}, ChordalPairEntropy.IsRatPolymatroid h →
        Nonempty (SimplicialBinRealization M Finset.univ h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hK5 hW5 hPP hW4 hZ4 h hh
    classical
    -- Base case `n ≤ 2`
    by_cases hn2 : n ≤ 2
    · exact realize_simplicial_card_le2 M Finset.univ hh (by simp; omega)
    -- Base case `n = 3`: spine-triangle book with `P = ∅`
    by_cases hn3 : n = 3
    · let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      have huniv : ({v0, v1, v2} : Finset (Fin n)) ∪ ∅ = Finset.univ := by
        ext v
        simp only [Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
        rcases hv with h0 | h0 | h0 <;> simp [v0, v1, v2, Fin.ext_iff, h0]
      rw [← huniv]
      refine realize_simplicial_book_spine M v0 v1 v2
        (by simp [v0, v1, Fin.ext_iff]) (by simp [v0, v2, Fin.ext_iff]) (by simp [v1, v2, Fin.ext_iff])
        ∅ (by simp) (by simp) (by simp)
        (fun _ hx => absurd hx (Finset.notMem_empty _)) ?_ hh
      intro T _ _ hT3
      have hsub : T ⊆ ({v0, v1, v2} : Finset (Fin n)) := fun x _ => by
        have := Finset.mem_univ x; rw [← huniv, Finset.union_empty] at this; exact this
      have hcard3 : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [v0, v1, v2, Fin.ext_iff]),
            Finset.card_pair (by simp [v1, v2, Fin.ext_iff])]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    -- Now `n ≥ 4`. Let `G := oneSkeleton M`.
    have hn4 : 4 ≤ n := by omega
    set G := oneSkeleton M
    have hK5G : ¬ HasMinor G K5Graph := fun hm => hK5 (hasSimplicialMinor_K5_of_graph hM hm)
    have hW5G : ¬ HasMinor G W5Graph := fun hm => hW5 (hasSimplicialMinor_W5_of_graph hM hm)
    have hPPG : ¬ HasMinor G PrismPlusGraph := fun hm => hPP (hasSimplicialMinor_PrismPlus_of_graph hM hm)
    by_cases h3 : IsKConnected G 3
    · -- 3-connected 1-skeleton: invoke Claim #16's `threeConn_structure`!
      rcases threeConn_structure n hn4 G h3 hK5G hW5G hPPG with h3vc | hPrism
      · -- 3-vertex cover `{v0, v1, v2}`!
        by_cases hn4eq : n = 4
        · -- `n = 4`: `M` has at most 1 filled triangle! Make that triangle (if any) the spine!
          subst hn4eq
          have hatmost1 := at_most_one_tri_of_n4 hM h3 hZ4
          by_cases hexTri : ∃ T ∈ M, T.card = 3
          · rcases hexTri with ⟨T₀, hT₀M, hT₀3⟩
            rcases Finset.card_eq_three.mp hT₀3 with ⟨v0, v1, v2, h01, h02, h12, rfl⟩
            let P : Finset (Fin 4) := Finset.univ \ {v0, v1, v2}
            have huniv : ({v0, v1, v2} : Finset (Fin 4)) ∪ P = Finset.univ := by
              rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            have hPcard : P.card = 1 := by
              have hsc : ({v0, v1, v2} : Finset (Fin 4)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hsc]
            have hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ (oneSkeleton M).Adj x y := fun x hx y hy hxy =>
              (oneSkeleton M).ne_of_adj hxy (Finset.card_le_one.mp (by omega) x hx y hy)
            rw [← huniv]
            exact realize_simplicial_book_spine M v0 v1 v2 h01 h02 h12 P
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              hPindep (fun T hTM _ hT3 => hatmost1 T hTM _ hT₀M hT3 hT₀3) hh
          · push Not at hexTri
            rcases h3vc with ⟨v0, v1, v2, h01, h02, h12, hcov⟩
            let P : Finset (Fin 4) := Finset.univ \ {v0, v1, v2}
            have huniv : ({v0, v1, v2} : Finset (Fin 4)) ∪ P = Finset.univ := by
              rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            have hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ (oneSkeleton M).Adj x y := fun x hx y hy hxy => by
              rcases hcov x y hxy with h1 | h2
              · exact (Finset.mem_sdiff.mp hx).2 h1
              · exact (Finset.mem_sdiff.mp hy).2 h2
            rw [← huniv]
            exact realize_simplicial_book_spine M v0 v1 v2 h01 h02 h12 P
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
              hPindep (fun T hTM _ hT3 => absurd hT3 (hexTri T hTM)) hh
        · -- `n ≥ 5`: by `only_spine_tri_of_3vc_ge5`, ONLY `{v0, v1, v2}` can be a filled triangle!
          have hn5 : 5 ≤ n := by omega
          rcases h3vc with ⟨v0, v1, v2, h01, h02, h12, hcov⟩
          have hOnlySpine := only_spine_tri_of_3vc_ge5 hn5 hM h3 hW4 h01 h02 h12 hcov
          let P : Finset (Fin n) := Finset.univ \ {v0, v1, v2}
          have huniv : ({v0, v1, v2} : Finset (Fin n)) ∪ P = Finset.univ := by
            rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          have hPindep : ∀ x ∈ P, ∀ y ∈ P, ¬ (oneSkeleton M).Adj x y := fun x hx y hy hxy => by
            rcases hcov x y hxy with h1 | h2
            · exact (Finset.mem_sdiff.mp hx).2 h1
            · exact (Finset.mem_sdiff.mp hy).2 h2
          rw [← huniv]
          exact realize_simplicial_book_spine M v0 v1 v2 h01 h02 h12 P
            (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
            (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
            (fun h => (Finset.mem_sdiff.mp h).2 (by simp))
            hPindep (fun T hTM _ hT3 => hOnlySpine T hTM hT3) hh
      · -- Triangular prism `oneSkeleton M ≅ PrismGraph`: NO triangles in `M`, lift Claim #16!
        rcases hPrism with ⟨e, he⟩
        have hnoTri := no_tri_of_isPrism hM hW4 e he
        have hh6 : ChordalPairEntropy.IsRatPolymatroid (fun S => h (S.image e.symm)) :=
          isRatPolymatroid_pullback e.symm e.symm.injective hh
        rcases realize_prism hh6 with ⟨R6⟩
        have RG : ChordalPairEntropy.BinRealization (oneSkeleton M) Finset.univ h :=
          binRealization_of_iso e (fun u v huv => (he u v).mp huv) R6
        exact ⟨SimplicialBinRealization.ofBinRealization_no_tri RG (fun T hTM _ => hnoTri T hTM)⟩
    · -- Not 3-connected (`n ≥ 4`): find minimum separator `S` of size `kmin ≤ 2`!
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
      have hnoCross : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ (oneSkeleton M).Adj u v := by
        intro u hu1 v _ hu_not2 hv_not1 hadj
        have huC : u ∈ C₁ := by
          simp only [U₂, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu_not2
          exact hu_not2
        have hvS : v ∉ S := fun h => hv_not1 (Finset.mem_union_left _ h)
        exact hv_not1 (Finset.mem_union_right _ (compAvoid_closed huC hvS hadj))
      by_cases hk1 : kmin ≤ 1
      · -- `S.card ≤ 1`: glue induced subcomplexes `M[U₁]` and `M[U₂]` along `S`!
        let e₁ : Fin U₁.card ≃ U₁ := (Fintype.equivFinOfCardEq (by simp)).symm
        let e₂ : Fin U₂.card ≃ U₂ := (Fintype.equivFinOfCardEq (by simp)).symm
        let M₁ : Finset (Finset (Fin U₁.card)) :=
          Finset.univ.filter (fun F => F.image (fun i => (e₁ i).val) ∈ M)
        let M₂ : Finset (Finset (Fin U₂.card)) :=
          Finset.univ.filter (fun F => F.image (fun i => (e₂ i).val) ∈ M)
        have ⟨hM₁_scen, hm₁⟩ := hasSimplicialMinor_induced hM e₁
        have ⟨hM₂_scen, hm₂⟩ := hasSimplicialMinor_induced hM e₂
        have hh₁ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₁ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₁ i).val) (fun _ _ h => e₁.injective (Subtype.ext h)) hh
        have hh₂ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₂ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₂ i).val) (fun _ _ h => e₂.injective (Subtype.ext h)) hh
        rcases ih U₁.card hU₁_lt M₁ hM₁_scen (fun hm => hK5 (hm₁.trans hm))
          (fun hm => hW5 (hm₁.trans hm)) (fun hm => hPP (hm₁.trans hm))
          (fun hm => hW4 (hm₁.trans hm)) (fun hm => hZ4 (hm₁.trans hm)) hh₁ with ⟨R₁⟩
        rcases ih U₂.card hU₂_lt M₂ hM₂_scen (fun hm => hK5 (hm₂.trans hm))
          (fun hm => hW5 (hm₂.trans hm)) (fun hm => hPP (hm₂.trans hm))
          (fun hm => hW4 (hm₂.trans hm)) (fun hm => hZ4 (hm₂.trans hm)) hh₂ with ⟨R₂⟩
        have hR₁ : Nonempty (SimplicialBinRealization M U₁ h) :=
          ⟨SimplicialBinRealization.lift_equiv e₁
            (fun F hFM => Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFM⟩) R₁⟩
        have hR₂ : Nonempty (SimplicialBinRealization M U₂ h) :=
          ⟨SimplicialBinRealization.lift_equiv e₂
            (fun F hFM => Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFM⟩) R₂⟩
        have hcl : ∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → (oneSkeleton M).Adj u v := by
          intro u hu v hv huv
          rw [hU_inter] at hu hv
          have hle1 : S.card ≤ 1 := by omega
          exact absurd (Finset.card_le_one.mp hle1 u hu v hv) huv
        rw [← hU_union]
        exact realize_simplicial_glue_le2 hM hR₁ hR₂ (by rw [hU_inter]; omega) hcl hnoCross
      · -- `kmin = 2`: `G` is 2-connected! Add virtual edge `{a, b}` on both sides!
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
        have haU₁ : a ∈ U₁ := Finset.mem_union_left _ haS
        have hbU₁ : b ∈ U₁ := Finset.mem_union_left _ hbS
        have haU₂ : a ∈ U₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
          fun h => Finset.disjoint_left.mp hC₁_disj h haS⟩
        have hbU₂ : b ∈ U₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
          fun h => Finset.disjoint_left.mp hC₁_disj h hbS⟩
        have ha_C₁ : ∃ x ∈ C₁, G.Adj a x :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hu₀S hw₀S hw₀_not a haS
        have hb_C₁ : ∃ y ∈ C₁, G.Adj b y :=
          sep_vertex_has_nbr_in_comp h2conn hS2 hu₀S hw₀S hw₀_not b hbS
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
        let e₁ : Fin U₁.card ≃ U₁ := (Fintype.equivFinOfCardEq (by simp)).symm
        let e₂ : Fin U₂.card ≃ U₂ := (Fintype.equivFinOfCardEq (by simp)).symm
        let Mplus : Finset (Finset (Fin n)) := insert {a, b} M
        have hMplus_scen : IsMarginalScenario Mplus := by
          rcases ha_C₁ with ⟨xa, _, haxa⟩
          rcases hb_C₁ with ⟨yb, _, hbyb⟩
          have haM : ({a} : Finset (Fin n)) ∈ M :=
            hM {a} {a, xa} (by intro z hz; simp at hz ⊢; left; exact hz) haxa.2
          have hbM : ({b} : Finset (Fin n)) ∈ M :=
            hM {b} {b, yb} (by intro z hz; simp at hz ⊢; left; exact hz) hbyb.2
          have hempM : (∅ : Finset (Fin n)) ∈ M := hM ∅ {a} (Finset.empty_subset _) haM
          intro F₁ F₂ hF₁₂ hF₂
          rcases Finset.mem_insert.mp hF₂ with rfl | hF₂M
          · by_cases hEq : F₁ = {a, b}
            · rw [hEq]; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              have hcard : F₁.card ≤ 1 := by
                have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF₁₂, hEq⟩)
                rw [Finset.card_pair hab] at hlt; omega
              by_cases h0 : F₁.card = 0
              · rw [Finset.card_eq_zero.mp h0]; exact hempM
              · have h1 : F₁.card = 1 := by omega
                rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
                have hv := hF₁₂ (Finset.mem_singleton_self v)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact haM
                · exact hbM
          · exact Finset.mem_insert_of_mem (hM F₁ F₂ hF₁₂ hF₂M)
        let M₁ : Finset (Finset (Fin U₁.card)) :=
          insert {e₁.symm ⟨a, haU₁⟩, e₁.symm ⟨b, hbU₁⟩}
            (Finset.univ.filter (fun F => F.image (fun i => (e₁ i).val) ∈ M))
        let M₂ : Finset (Finset (Fin U₂.card)) :=
          insert {e₂.symm ⟨a, haU₂⟩, e₂.symm ⟨b, hbU₂⟩}
            (Finset.univ.filter (fun F => F.image (fun i => (e₂ i).val) ∈ M))
        have ⟨hM₁_scen, hm₁⟩ := hasSimplicialMinor_add_virtual_edge hM hab
          (fun u hu v hv => compAvoid_conn hu hv) ha_C₂ hb_C₂ haU₁ hbU₁ hU₁C₂_disj e₁
        have ⟨hM₂_scen, hm₂⟩ := hasSimplicialMinor_add_virtual_edge hM hab
          (fun u hu v hv => compAvoid_conn hu hv) ha_C₁ hb_C₁ haU₂ hbU₂ hU₂C₁_disj e₂
        have hh₁ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₁ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₁ i).val) (fun _ _ h => e₁.injective (Subtype.ext h)) hh
        have hh₂ : ChordalPairEntropy.IsRatPolymatroid (fun T => h (T.image (fun i => (e₂ i).val))) :=
          isRatPolymatroid_pullback (fun i => (e₂ i).val) (fun _ _ h => e₂.injective (Subtype.ext h)) hh
        rcases ih U₁.card hU₁_lt M₁ hM₁_scen (fun hm => hK5 (hm₁.trans hm))
          (fun hm => hW5 (hm₁.trans hm)) (fun hm => hPP (hm₁.trans hm))
          (fun hm => hW4 (hm₁.trans hm)) (fun hm => hZ4 (hm₁.trans hm)) hh₁ with ⟨R₁⟩
        rcases ih U₂.card hU₂_lt M₂ hM₂_scen (fun hm => hK5 (hm₂.trans hm))
          (fun hm => hW5 (hm₂.trans hm)) (fun hm => hPP (hm₂.trans hm))
          (fun hm => hW4 (hm₂.trans hm)) (fun hm => hZ4 (hm₂.trans hm)) hh₂ with ⟨R₂⟩
        have hlift1 : ∀ F : Finset (Fin U₁.card), F.image (fun i => (e₁ i).val) ∈ Mplus → F ∈ M₁ := by
          intro F hF
          rcases Finset.mem_insert.mp hF with hEq | hFM
          · have hFeq : F = {e₁.symm ⟨a, haU₁⟩, e₁.symm ⟨b, hbU₁⟩} := by
              ext i
              have hmem := congrArg ((e₁ i).val ∈ ·) hEq
              simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              constructor
              · intro hi
                rcases hmem.mp ⟨i, hi, rfl⟩ with hia | hib
                · left; exact e₁.injective (Subtype.ext (by simpa using hia))
                · right; exact e₁.injective (Subtype.ext (by simpa using hib))
              · rintro (rfl | rfl)
                · rcases hmem.mpr (Or.inl (by simp)) with ⟨j, hj, hjEq⟩
                  have : j = e₁.symm ⟨a, haU₁⟩ := e₁.injective (Subtype.ext hjEq)
                  rwa [← this]
                · rcases hmem.mpr (Or.inr (by simp)) with ⟨j, hj, hjEq⟩
                  have : j = e₁.symm ⟨b, hbU₁⟩ := e₁.injective (Subtype.ext hjEq)
                  rwa [← this]
            rw [hFeq]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFM⟩)
        have hlift2 : ∀ F : Finset (Fin U₂.card), F.image (fun i => (e₂ i).val) ∈ Mplus → F ∈ M₂ := by
          intro F hF
          rcases Finset.mem_insert.mp hF with hEq | hFM
          · have hFeq : F = {e₂.symm ⟨a, haU₂⟩, e₂.symm ⟨b, hbU₂⟩} := by
              ext i
              have hmem := congrArg ((e₂ i).val ∈ ·) hEq
              simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              constructor
              · intro hi
                rcases hmem.mp ⟨i, hi, rfl⟩ with hia | hib
                · left; exact e₂.injective (Subtype.ext (by simpa using hia))
                · right; exact e₂.injective (Subtype.ext (by simpa using hib))
              · rintro (rfl | rfl)
                · rcases hmem.mpr (Or.inl (by simp)) with ⟨j, hj, hjEq⟩
                  have : j = e₂.symm ⟨a, haU₂⟩ := e₂.injective (Subtype.ext hjEq)
                  rwa [← this]
                · rcases hmem.mpr (Or.inr (by simp)) with ⟨j, hj, hjEq⟩
                  have : j = e₂.symm ⟨b, hbU₂⟩ := e₂.injective (Subtype.ext hjEq)
                  rwa [← this]
            rw [hFeq]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFM⟩)
        have hR₁ : Nonempty (SimplicialBinRealization Mplus U₁ h) :=
          ⟨SimplicialBinRealization.lift_equiv e₁ hlift1 R₁⟩
        have hR₂ : Nonempty (SimplicialBinRealization Mplus U₂ h) :=
          ⟨SimplicialBinRealization.lift_equiv e₂ hlift2 R₂⟩
        have hcl : ∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → (oneSkeleton Mplus).Adj u v := by
          intro u hu v hv huv
          rw [hU_inter, hSeq] at hu hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact ⟨huv, Finset.mem_insert_self _ _⟩
          · exact ⟨huv, by rw [Finset.pair_comm]; exact Finset.mem_insert_self _ _⟩
          · exact absurd rfl huv
        have hnoCrossPlus : ∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ (oneSkeleton Mplus).Adj u v := by
          intro u hu1 v hv2 hu_not2 hv_not1 hadj
          rcases Finset.mem_insert.mp hadj.2 with hEq | hMmem
          · have hvab : v ∈ ({a, b} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvab
            rcases hvab with rfl | rfl
            · exact hv_not1 haU₁
            · exact hv_not1 hbU₁
          · exact hnoCross u hu1 v hv2 hu_not2 hv_not1 ⟨hadj.1, hMmem⟩
        have hGlued : Nonempty (SimplicialBinRealization Mplus Finset.univ h) := by
          rw [← hU_union]
          exact realize_simplicial_glue_le2 hMplus_scen hR₁ hR₂ (by rw [hU_inter]; omega) hcl hnoCrossPlus
        rcases hGlued with ⟨Rplus⟩
        exact ⟨SimplicialBinRealization.mono (Finset.subset_insert {a, b} M) Rplus⟩

/-! ### Section 5: Complete excluded-minor classification theorem (`SimplicialMarginalEntropy.statement`) -/

/-- Complete excluded-minor classification of Shannon-tight marginal scenarios (Fritz–Chaves §8,
Question 3, closure formulation) for all finite simplicial complexes of arbitrary dimension: for
every `n : Nat` and every downward-closed marginal scenario `M` on `Fin n`, `P(M) = E(M)` if and
only if `M` avoids all five minimal forbidden simplicial minors `K₅`, `W₅`, `Prism⁺`, `W₄⁺`,
and `Z₄`. -/
theorem result : SimplicialMarginalEntropy.statement := by
  intro n M hM
  constructor
  · exact no_forbidden_minors_of_scenarioEntropyEq hM
  · rintro ⟨hK5, hW5, hPP, hW4, hZ4⟩ f
    constructor
    · intro hf
      rcases hf with ⟨h, hh, hagree⟩
      intro ε hε
      rcases ChordalPairEntropy.exists_rat_polymatroid_approx hh (show 0 < ε / 2 by linarith) with
        ⟨q, hqpoly, hqclose⟩
      have hR := realize_simplicial_minor_free n M hM hK5 hW5 hPP hW4 hZ4 hqpoly
      have hcard3 := card_le_three_of_no_Z4 hM hZ4
      have hqE := simplicial_realization_to_entropy_closure hcard3 hqpoly.1 hR
      rcases hqE (ε / 2) (by linarith) with ⟨m, p, X, hp, happrox⟩
      refine ⟨m, p, X, hp, fun S hSM => ?_⟩
      have h1 := happrox S hSM
      have h2 := hqclose S
      rw [hagree S hSM] at h2
      have htri : |subsetEntropy p X S - f S| ≤
          |subsetEntropy p X S - (q S : ℝ)| + |(q S : ℝ) - f S| := abs_sub_le _ _ _
      linarith
    · exact scenarioEntropyClosure_sub_scenarioPolymatroid M hM f

end SimplicialMarginalEntropy
