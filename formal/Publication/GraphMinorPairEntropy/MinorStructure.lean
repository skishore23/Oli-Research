import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Publication.GraphMinorPairEntropy.Spec
import Publication.GraphMinorPairEntropy.PrismRealization

namespace GraphMinorPairEntropy

open scoped BigOperators

/-! ### Section 1: Graph-minor transitivity and standard minor constructions -/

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

private lemma walk_mem_support_concat {n : Nat} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (p : G.Walk a b) (hadj : G.Adj b c) {z : Fin n} (hz : z ∈ (p.concat hadj).support) :
    z ∈ p.support ∨ z = c := by
  rw [SimpleGraph.Walk.concat_eq_append] at hz
  rcases walk_mem_support_append p (.cons hadj .nil) hz with h1 | h2
  · exact Or.inl h1
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact Or.inl (SimpleGraph.Walk.end_mem_support p)
    · exact Or.inr rfl

/-- Branch-set minor relation is transitive: if `G` has minor `H` and `H` has minor `K`,
then `G` has minor `K`. -/
theorem HasMinor.trans {n m k : Nat} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {K : SimpleGraph (Fin k)} (hGH : HasMinor G H) (hHK : HasMinor H K) :
    HasMinor G K := by
  classical
  rcases hGH with ⟨B, hB_ne, hB_disj, hB_conn, hB_edge⟩
  rcases hHK with ⟨C, hC_ne, hC_disj, hC_conn, hC_edge⟩
  let D : Fin k → Finset (Fin n) := fun w => (C w).biUnion B
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · -- Nonempty
    intro w
    rcases hC_ne w with ⟨y, hy⟩
    rcases hB_ne y with ⟨x, hx⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨y, hy, hx⟩⟩
  · -- Pairwise disjoint
    intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨y₁, hy₁, hxB₁⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨y₂, hy₂, hxB₂⟩
    have hyne : y₁ ≠ y₂ := fun hEq => by
      subst hEq
      exact Finset.disjoint_left.mp (hC_disj w₁ w₂ hne) hy₁ hy₂
    exact Finset.disjoint_left.mp (hB_disj y₁ y₂ hyne) hxB₁ hxB₂
  · -- Connected induced subgraphs
    intro w u hu v hv
    rcases Finset.mem_biUnion.mp hu with ⟨y₁, hy₁, huB⟩
    rcases Finset.mem_biUnion.mp hv with ⟨y₂, hy₂, hvB⟩
    obtain ⟨p, hp⟩ := hC_conn w y₁ hy₁ y₂ hy₂
    -- Lift any walk `p` in `H` with support in `C w` to a walk in `G` with support in `D w`!
    have hlift : ∀ {a b : Fin m} (q : H.Walk a b), (∀ z ∈ q.support, z ∈ C w) →
        ∀ x ∈ B a, ∀ y ∈ B b, ∃ r : G.Walk x y, ∀ z ∈ r.support, z ∈ D w := by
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
        obtain ⟨x', hx', y', hy', hxyG⟩ := hB_edge a b hadj
        obtain ⟨r1, hr1⟩ := hB_conn a x hx x' hx'
        obtain ⟨r2, hr2⟩ := ih hq' y' hy' y hy
        refine ⟨r1.append (SimpleGraph.Walk.cons hxyG r2), fun z hz => ?_⟩
        rcases walk_mem_support_append r1 (.cons hxyG r2) hz with hz1 | hz2
        · exact Finset.mem_biUnion.mpr ⟨a, haC, hr1 z hz1⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with rfl | hz2'
          · exact Finset.mem_biUnion.mpr ⟨a, haC, hx'⟩
          · exact hr2 z hz2'
    exact hlift p hp u huB v hvB
  · -- Crossing edges
    intro w₁ w₂ hadjK
    obtain ⟨y₁, hy₁, y₂, hy₂, hadjH⟩ := hC_edge w₁ w₂ hadjK
    obtain ⟨x₁, hx₁, x₂, hx₂, hadjG⟩ := hB_edge y₁ y₂ hadjH
    exact ⟨x₁, Finset.mem_biUnion.mpr ⟨y₁, hy₁, hx₁⟩,
           x₂, Finset.mem_biUnion.mpr ⟨y₂, hy₂, hx₂⟩, hadjG⟩

/-- Any graph `H` embedding injectively into `G` (preserving edges) is a minor of `G`. -/
theorem hasMinor_of_emb {n k : Nat} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
    (f : Fin k → Fin n) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v)) :
    HasMinor G H := by
  refine ⟨fun w => {f w}, fun w => ⟨f w, Finset.mem_singleton_self _⟩,
    fun w₁ w₂ hne => Finset.disjoint_singleton.mpr (fun hEq => hne (hf_inj hEq)),
    fun w u hu v hv => ?_,
    fun w₁ w₂ hadj => ⟨f w₁, Finset.mem_singleton_self _, f w₂, Finset.mem_singleton_self _, hf_adj w₁ w₂ hadj⟩⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  exact ⟨SimpleGraph.Walk.nil, fun z hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]; exact Finset.mem_singleton_self _⟩

/-- Helper: contracting a single edge `G.Adj x y` yields a minor. -/
theorem hasMinor_of_single_contract {n k : Nat} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
    (f : Fin k → Finset (Fin n))
    (hf_ne : ∀ w, (f w).Nonempty)
    (hf_disj : ∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (f w₁) (f w₂))
    (hf_conn : ∀ w, (∃ u, f w = {u}) ∨ (∃ u v, G.Adj u v ∧ f w = {u, v}))
    (hf_edge : ∀ w₁ w₂, H.Adj w₁ w₂ → ∃ u ∈ f w₁, ∃ v ∈ f w₂, G.Adj u v) :
    HasMinor G H := by
  refine ⟨f, hf_ne, hf_disj, fun w u hu v hv => ?_, hf_edge⟩
  rcases hf_conn w with ⟨a, hEq⟩ | ⟨a, b, hab, hEq⟩
  · rw [hEq, Finset.mem_singleton] at hu hv; subst hu; subst hv
    exact ⟨.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz, hEq]; exact Finset.mem_singleton_self _⟩
  · rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨.nil, fun z hz => by simp [hEq] at hz ⊢; rw [hz]; exact Or.inl rfl⟩
    · exact ⟨.cons hab .nil, fun z hz => by
        simp [hEq] at hz ⊢; exact hz⟩
    · exact ⟨.cons hab.symm .nil, fun z hz => by
        simp [hEq] at hz ⊢; tauto⟩
    · exact ⟨.nil, fun z hz => by simp [hEq] at hz ⊢; rw [hz]; exact Or.inr rfl⟩

/-! ### Section 2: `k`-connectivity, components, and 2-separator virtual-edge minor -/

/-- `G` is `k`-connected: `k < n` and removing any `< k` vertices leaves `G` connected. -/
def IsKConnected {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    ∀ u v : Fin n, u ∉ S → v ∉ S →
      ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S

/-- Connected component of `u₀ ∉ S` in `G \ S`. -/
noncomputable def compAvoid {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u₀ : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ p : G.Walk u₀ v, ∀ x ∈ p.support, x ∉ S)

lemma mem_compAvoid {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u₀ v : Fin n} :
    v ∈ compAvoid G S u₀ ↔ ∃ p : G.Walk u₀ v, ∀ x ∈ p.support, x ∉ S := by
  classical
  simp [compAvoid]

lemma self_mem_compAvoid {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u₀ : Fin n}
    (hu : u₀ ∉ S) : u₀ ∈ compAvoid G S u₀ :=
  mem_compAvoid.mpr ⟨.nil, fun x hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rwa [hx]⟩

lemma compAvoid_disjoint {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u₀ : Fin n} :
    Disjoint (compAvoid G S u₀) S := by
  rw [Finset.disjoint_left]
  intro v hv
  rcases mem_compAvoid.mp hv with ⟨p, hp⟩
  exact hp v (SimpleGraph.Walk.end_mem_support p)

lemma compAvoid_closed {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u₀ u v : Fin n}
    (hu : u ∈ compAvoid G S u₀) (hvS : v ∉ S) (hadj : G.Adj u v) :
    v ∈ compAvoid G S u₀ := by
  rcases mem_compAvoid.mp hu with ⟨p, hp⟩
  refine mem_compAvoid.mpr ⟨p.concat hadj, fun x hx => ?_⟩
  rcases walk_mem_support_concat p hadj hx with hx' | rfl
  · exact hp x hx'
  · exact hvS

lemma compAvoid_conn {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {u₀ u v : Fin n}
    (hu : u ∈ compAvoid G S u₀) (hv : v ∈ compAvoid G S u₀) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ compAvoid G S u₀ := by
  rcases mem_compAvoid.mp hu with ⟨pu, hpu⟩
  rcases mem_compAvoid.mp hv with ⟨pv, hpv⟩
  have hstep : ∀ {d e : Fin n} (r : G.Walk d e), d ∈ compAvoid G S u₀ →
      (∀ y ∈ r.support, y ∉ S) → ∀ y ∈ r.support, y ∈ compAvoid G S u₀ := by
    intro d e r
    induction r with
    | nil =>
      intro hd _ y hy
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      rwa [hy]
    | @cons d₁ d₂ d₃ hadj' r' ihr =>
      intro hd₁ hr y hy
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hd₁
      · have hd₂ : d₂ ∈ compAvoid G S u₀ :=
          compAvoid_closed hd₁ (hr d₂ (by simp [SimpleGraph.Walk.support_cons])) hadj'
        exact ihr hd₂ (fun z hz => hr z (by simp [SimpleGraph.Walk.support_cons, hz])) y hy'
  have hu₀_in : u₀ ∈ compAvoid G S u₀ :=
    self_mem_compAvoid (hpu u₀ (SimpleGraph.Walk.start_mem_support pu))
  refine ⟨pu.reverse.append pv, fun x hx => ?_⟩
  rcases walk_mem_support_append pu.reverse pv hx with hx1 | hx2
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
    exact hstep pu hu₀_in hpu x hx1
  · exact hstep pv hu₀_in hpv x hx2

open Classical in
/-- Every vertex of a `k`-connected graph has degree `≥ k`. -/
lemma degree_ge_of_isKConnected {n k : Nat} {G : SimpleGraph (Fin n)} (hconn : IsKConnected G k)
    (v : Fin n) :
    k ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := by
  by_contra hlt
  push Not at hlt
  set N := Finset.univ.filter (fun u => G.Adj v u)
  have hcard : (insert v N).card ≤ k := by
    have h1 : (insert v N).card ≤ N.card + 1 := Finset.card_insert_le v N
    omega
  have hne_univ : (insert v N).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt hcard hconn.1
  have hex : ∃ w : Fin n, w ∉ insert v N := by
    by_contra hall; push Not at hall
    have : insert v N = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this] at hne_univ; exact lt_irrefl _ hne_univ
  rcases hex with ⟨w, hw⟩
  have hwv : w ≠ v := fun hEq => hw (hEq ▸ Finset.mem_insert_self v N)
  have hwN : w ∉ N := fun h => hw (Finset.mem_insert_of_mem h)
  have hvN : v ∉ N := by simp [N]
  obtain ⟨p, hp⟩ := hconn.2 N hlt v w hvN hwN
  cases p with
  | nil => exact hwv rfl
  | @cons _ b _ hadj _ =>
    have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩
    exact hp b (by simp [SimpleGraph.Walk.support_cons]) hbN

/-- In a `k`-connected graph, if `S` has size `k` and `C` is a component of `G \ S` with
`C ∪ S ≠ univ`, then EVERY vertex `s ∈ S` has a neighbor in `C`. -/
lemma sep_vertex_has_nbr_in_comp {n k : Nat} {G : SimpleGraph (Fin n)}
    (hconn : IsKConnected G k) {S : Finset (Fin n)} (hScard : S.card = k)
    {u₀ w₀ : Fin n} (hu₀ : u₀ ∉ S) (hw₀ : w₀ ∉ S)
    (hw_not : w₀ ∉ compAvoid G S u₀) (s : Fin n) (hs : s ∈ S) :
    ∃ x ∈ compAvoid G S u₀, G.Adj s x := by
  classical
  have hkpos : 0 < k := by rw [← hScard]; exact Finset.card_pos.mpr ⟨s, hs⟩
  by_contra hno
  push Not at hno
  let S' := S.erase s
  have hS'_card : S'.card < k := by rw [Finset.card_erase_of_mem hs, hScard]; omega
  have hu₀' : u₀ ∉ S' := fun h => hu₀ (Finset.mem_of_mem_erase h)
  have hw₀' : w₀ ∉ S' := fun h => hw₀ (Finset.mem_of_mem_erase h)
  obtain ⟨p, hp⟩ := hconn.2 S' hS'_card u₀ w₀ hu₀' hw₀'
  -- Along `p`, no vertex can be `s` (if `p` first leaves `compAvoid G S u₀`, the edge must enter `S`,
  -- and it can't enter `S'`, so it must enter `s`, contradicting `hno`!).
  have hstay : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ compAvoid G S u₀ →
      (∀ x ∈ q.support, x ∉ S') → b ∈ compAvoid G S u₀ := by
    intro a b q
    induction q with
    | nil => intro ha _; exact ha
    | @cons a b c hadj q' ih =>
      intro ha hq
      have hb_notS' : b ∉ S' := hq b (by simp [SimpleGraph.Walk.support_cons])
      have hb_ne_s : b ≠ s := fun hEq => hno a ha (hEq ▸ hadj.symm)
      have hb_notS : b ∉ S := fun hbS => hb_notS' (Finset.mem_erase.mpr ⟨hb_ne_s, hbS⟩)
      exact ih (compAvoid_closed ha hb_notS hadj) (fun x hx => hq x (by simp [SimpleGraph.Walk.support_cons, hx]))
  exact hw_not (hstay p (self_mem_compAvoid hu₀) hp)

/-- **2-Separator Virtual-Edge Minor Lemma:** If `G` is 2-connected and `S = {a, b}` (`a ≠ b`)
separates `u₀` from `w₀` (with `C = compAvoid G {a, b} u₀` and `U = {a, b} ∪ (univ \ ({a, b} ∪ C))`
or `U = {a, b} ∪ C`), then adding the virtual edge `a - b` to `G[U]` produces a minor of `G`! -/
theorem hasMinor_add_virtual_edge {n m : Nat} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (hab : a ≠ b)
    {C : Finset (Fin n)}
    (hC_conn : ∀ u ∈ C, ∀ v ∈ C, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ C)
    (ha_nbr : ∃ x ∈ C, G.Adj a x) (hb_nbr : ∃ y ∈ C, G.Adj b y)
    {U : Finset (Fin n)} (hUC_disj : Disjoint U C)
    (e : Fin m ≃ U) :
    let H : SimpleGraph (Fin m) :=
      { Adj := fun i j => G.Adj (e i).val (e j).val ∨
          ((e i).val = a ∧ (e j).val = b) ∨ ((e i).val = b ∧ (e j).val = a)
        symm := ⟨fun i j h => (by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩))⟩
        loopless := ⟨fun i h => (by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.ne_of_adj h rfl
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1))⟩ }
    HasMinor G H := by
  classical
  intro H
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
    · simp only [hi, hj, ↓reduceIte]; exact Finset.disjoint_singleton.mpr hne
  · intro i u hu v hv
    dsimp only [B] at hu hv ⊢
    by_cases hi : (e i).val = a
    · simp only [hi, ↓reduceIte, Finset.mem_insert] at hu hv ⊢
      rcases ha_nbr with ⟨x₀, hx₀C, hax₀⟩
      have hsub : ∀ z ∈ C, z = a ∨ z ∈ C := fun _ hz => Or.inr hz
      rcases hu with rfl | huC <;> rcases hv with rfl | hvC
      · exact ⟨.nil, fun z hz => by simp at hz; exact Or.inl hz⟩
      · obtain ⟨p, hp⟩ := hC_conn x₀ hx₀C v hvC
        exact ⟨.cons hax₀ p, fun z hz => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact Or.inl rfl
          · exact hsub z (hp z hz')⟩
      · obtain ⟨p, hp⟩ := hC_conn u huC x₀ hx₀C
        exact ⟨p.concat hax₀.symm, fun z hz => by
          rcases walk_mem_support_concat p hax₀.symm hz with hz' | rfl
          · exact hsub z (hp z hz')
          · exact Or.inl rfl⟩
      · obtain ⟨p, hp⟩ := hC_conn u huC v hvC
        exact ⟨p, fun z hz => hsub z (hp z hz)⟩
    · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hu hv ⊢
      subst hu; subst hv
      exact ⟨.nil, fun z hz => by simp at hz; exact hz⟩
  · intro i j hadjH
    rcases hadjH with hadjG | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · refine ⟨(e i).val, ?_, (e j).val, ?_, hadjG⟩
      · dsimp only [B]; split_ifs with h <;> simp [h]
      · dsimp only [B]; split_ifs with h <;> simp [h]
    · rcases hb_nbr with ⟨y₀, hy₀C, hby₀⟩
      refine ⟨y₀, ?_, b, ?_, hby₀.symm⟩
      · dsimp only [B]; simp [hi, hy₀C]
      · dsimp only [B]; have hba : b ≠ a := hab.symm; simp [hj, hba]
    · rcases hb_nbr with ⟨y₀, hy₀C, hby₀⟩
      refine ⟨b, ?_, y₀, ?_, hby₀⟩
      · dsimp only [B]; have hba : b ≠ a := hab.symm; simp [hi, hba]
      · dsimp only [B]; simp [hj, hy₀C]

/-! ### Section 3: Edge contraction and Thomassen's (1980) Contractible Edge Lemma -/

/-- Vertices of `G / xy` (`n ≥ 2`, `x ≠ y`): `Fin (n - 1)` bijecting with `Finset.univ.erase y`,
where `x` represents the contracted edge `{x, y}`. -/
noncomputable def contractEquiv {n : Nat} (y : Fin n) :
    Fin (n - 1) ≃ { v : Fin n // v ≠ y } := by
  classical
  have hcard : Fintype.card { v : Fin n // v ≠ y } = n - 1 := by
    have h1 : Fintype.card { v : Fin n // v ≠ y } = (Finset.univ.erase y).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v => ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩⟩
          invFun := fun v => ⟨v.val, (Finset.mem_erase.mp v.property).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Contraction of edge `x - y` in `G`: `x` inherits all neighbors of `y` (except `x` itself). -/
noncomputable def contractGraph {n : Nat} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    SimpleGraph (Fin (n - 1)) where
  Adj u v :=
    let a := (contractEquiv y u).val
    let b := (contractEquiv y v).val
    a ≠ b ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := ⟨fun u v h => by
    rcases h with ⟨hne, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, Or.inl h1.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h1, h2.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Contracting an edge `G.Adj x y` produces a minor of `G`. -/
theorem hasMinor_contractGraph {n : Nat} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hxy : G.Adj x y) :
    HasMinor G (contractGraph G x y) := by
  classical
  have hne : x ≠ y := G.ne_of_adj hxy
  let B : Fin (n - 1) → Finset (Fin n) := fun u =>
    if (contractEquiv y u).val = x then {x, y} else {(contractEquiv y u).val}
  refine hasMinor_of_single_contract B ?_ ?_ ?_ ?_
  · intro u; dsimp only [B]; split_ifs
    · exact ⟨x, by simp⟩
    · exact ⟨_, Finset.mem_singleton_self _⟩
  · intro u v huv
    have hne' : (contractEquiv y u).val ≠ (contractEquiv y v).val := fun hEq =>
      huv ((contractEquiv y).injective (Subtype.ext hEq))
    have huy : (contractEquiv y u).val ≠ y := (contractEquiv y u).property
    have hvy : (contractEquiv y v).val ≠ y := (contractEquiv y v).property
    dsimp only [B]
    by_cases hu : (contractEquiv y u).val = x <;> by_cases hv : (contractEquiv y v).val = x
    · exact absurd (hu.trans hv.symm) hne'
    · simp only [hu, hv, ↓reduceIte]
      rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
      rintro (h1 | h2)
      · exact hv h1
      · exact hvy h2
    · simp only [hu, hv, ↓reduceIte]
      rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
      rintro (h1 | h2)
      · exact hu h1
      · exact huy h2
    · simp only [hu, hv, ↓reduceIte]; exact Finset.disjoint_singleton.mpr hne'
  · intro u; dsimp only [B]; split_ifs
    · exact Or.inr ⟨x, y, hxy, rfl⟩
    · exact Or.inl ⟨(contractEquiv y u).val, rfl⟩
  · intro u v hadj
    rcases hadj with ⟨_, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨(contractEquiv y u).val, ?_, (contractEquiv y v).val, ?_, h1⟩
      · dsimp only [B]; split_ifs with h <;> simp [h]
      · dsimp only [B]; split_ifs with h <;> simp [h]
    · refine ⟨y, ?_, (contractEquiv y v).val, ?_, h2⟩
      · dsimp only [B]; simp [h1]
      · dsimp only [B]; split_ifs with h <;> simp [h]
    · refine ⟨(contractEquiv y u).val, ?_, y, ?_, h2⟩
      · dsimp only [B]; split_ifs with h <;> simp [h]
      · dsimp only [B]; simp [h1]

/-- Characterization of when `contractGraph G x y` is 3-connected: for a 3-connected `G` on `n ≥ 5`
vertices and edge `x - y`, `G / xy` is 3-connected iff NO vertex `z ∉ {x, y}` makes `{x, y, z}` a
separator of `G`. -/
private lemma contractGraph_is3Conn_of_no_sep {n : Nat} {G : SimpleGraph (Fin n)}
    (h3 : IsKConnected G 3) (hn5 : 5 ≤ n) {x y : Fin n} (hxy : G.Adj x y)
    (hno : ∀ z : Fin n, z ≠ x → z ≠ y →
      ∀ u v : Fin n, u ∉ ({x, y, z} : Finset (Fin n)) → v ∉ ({x, y, z} : Finset (Fin n)) →
        ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ ({x, y, z} : Finset (Fin n))) :
    IsKConnected (contractGraph G x y) 3 := by
  classical
  have hne : x ≠ y := G.ne_of_adj hxy
  refine ⟨by omega, fun S hS u v hu hv => ?_⟩
  let e := contractEquiv y
  -- Lift `S` to a separator `T ⊆ Fin n`: replace the contracted vertex `e⁻¹ x` by `{x, y}`!
  let xIdx : Fin (n - 1) := e.symm ⟨x, hne⟩
  let T : Finset (Fin n) :=
    (S.image (fun w => (e w).val)) ∪ (if xIdx ∈ S then {y} else ∅)
  have hmap_in : ∀ w : Fin (n - 1), w ∉ S → (e w).val ∉ T := by
    intro w hw hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨w', hw', hEq⟩
      exact hw (by rwa [e.injective (Subtype.ext hEq)] at hw')
    · split_ifs at h2 with hxS
      · exact (e w).property (Finset.mem_singleton.mp h2)
      · exact Finset.notMem_empty _ h2
  -- First find a walk in `G` from `(e u).val` to `(e v).val` avoiding `T`!
  have hwalkG : ∃ p : G.Walk (e u).val (e v).val, ∀ w ∈ p.support, w ∉ T := by
    by_cases hxS : xIdx ∈ S
    · -- `xIdx ∈ S`, so `x ∈ S.image`, and `S` has at most 1 other vertex `z`!
      have hSe : (S.erase xIdx).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hxS]; omega
      by_cases h0 : (S.erase xIdx).card = 0
      · have hSeq : S = {xIdx} := by
          have hemp : S.erase xIdx = ∅ := Finset.card_eq_zero.mp h0
          rw [← Finset.insert_erase hxS, hemp]; rfl
        have hTeq : T = {x, y} := by
          ext w; simp [T, hSeq, xIdx, e]
        rw [hTeq]
        exact h3.2 {x, y} (by rw [Finset.card_pair hne]; omega) _ _
          (by rw [← hTeq]; exact hmap_in u hu) (by rw [← hTeq]; exact hmap_in v hv)
      · have h1 : (S.erase xIdx).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨zIdx, hzIdx⟩
        have hz_ne_x : zIdx ≠ xIdx := by
          have : zIdx ∈ S.erase xIdx := by rw [hzIdx]; exact Finset.mem_singleton_self zIdx
          exact (Finset.mem_erase.mp this).1
        let z := (e zIdx).val
        have hzx : z ≠ x := fun hEq =>
          hz_ne_x (e.injective (Subtype.ext (by simpa [z, xIdx] using hEq)))
        have hzy : z ≠ y := (e zIdx).property
        have hSeq : S = {xIdx, zIdx} := by
          rw [← Finset.insert_erase hxS, hzIdx]
        have hTeq : T = {x, y, z} := by
          ext w
          have hmem_x : xIdx ∈ ({xIdx, zIdx} : Finset (Fin (n - 1))) := Finset.mem_insert_self _ _
          simp only [T, hSeq, hmem_x, ↓reduceIte, Finset.mem_union, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, xIdx, z]
          constructor
          · rintro (⟨w', h1 | h2, h3⟩ | rfl)
            · subst h1; subst h3; left; simp [e]
            · subst h2; subst h3; right; right; rfl
            · right; left; rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inl ⟨e.symm ⟨w, hne⟩, Or.inl rfl, by simp [e]⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨zIdx, Or.inr rfl, rfl⟩
        rw [hTeq]
        exact hno z hzx hzy _ _ (by rw [← hTeq]; exact hmap_in u hu) (by rw [← hTeq]; exact hmap_in v hv)
    · -- `xIdx ∉ S`, so `T = S.image (e ·)` has card `≤ 2`!
      have hTcard : T.card < 3 := by
        have hTeq : T = S.image (fun w => (e w).val) := by simp [T, hxS]
        rw [hTeq]
        exact lt_of_le_of_lt Finset.card_image_le hS
      exact h3.2 T hTcard _ _ (hmap_in u hu) (hmap_in v hv)
  -- Project any walk in `G` avoiding `T` down to `contractGraph G x y` avoiding `S`!
  rcases hwalkG with ⟨p, hp⟩
  let proj : Fin n → Fin (n - 1) := fun w =>
    if hwy : w = y then xIdx else e.symm ⟨w, hwy⟩
  have hproj_notS : ∀ w, w ∉ T → proj w ∉ S := by
    intro w hw hmem
    dsimp only [proj] at hmem
    split_ifs at hmem with hwy
    · subst hwy
      exact hw (Finset.mem_union_right _ (by simp [hmem]))
    · exact hw (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, by simp [e]⟩))
  have hproj_lift : ∀ {a b : Fin n} (q : G.Walk a b), (∀ w ∈ q.support, w ∉ T) →
      ∃ r : (contractGraph G x y).Walk (proj a) (proj b), ∀ w ∈ r.support, w ∉ S := by
    intro a b q
    induction q with
    | nil =>
      intro hq
      exact ⟨.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        rw [hw]; exact hproj_notS _ (hq _ (by simp))⟩
    | @cons a b c hadj q' ih =>
      intro hq
      have haT : a ∉ T := hq a (SimpleGraph.Walk.start_mem_support _)
      obtain ⟨r', hr'⟩ := ih (fun w hw => hq w (by simp [SimpleGraph.Walk.support_cons, hw]))
      by_cases hEq : proj a = proj b
      · rw [hEq]; exact ⟨r', hr'⟩
      · have hadj' : (contractGraph G x y).Adj (proj a) (proj b) := by
          refine ⟨fun h => hEq (e.injective (Subtype.ext h)), ?_⟩
          dsimp only [proj]
          by_cases hay : a = y <;> by_cases hby : b = y
          · subst hay; subst hby; exact absurd rfl (G.ne_of_adj hadj)
          · subst hay; simp [hby, xIdx, e, hadj]
          · subst hby; simp [hay, xIdx, e, hadj]
          · simp [hay, hby, e, hadj]
        refine ⟨.cons hadj' r', fun w hw => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hproj_notS a haT
        · exact hr' w hw'
  obtain ⟨r, hr⟩ := hproj_lift p hp
  have hpu : proj (e u).val = u := by
    simp only [proj, (e u).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hpv : proj (e v).val = v := by
    simp only [proj, (e v).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact ⟨r.copy hpu hpv, fun w hw => hr w (by simpa [SimpleGraph.Walk.support_copy] using hw)⟩

/-- **Thomassen's (1980) Contractible Edge Lemma:** Every 3-connected graph on `n ≥ 5` vertices
has an edge `x - y` whose contraction `contractGraph G x y` is still 3-connected. -/
theorem thomassen_contractible_edge {n : Nat} {G : SimpleGraph (Fin n)}
    (h3 : IsKConnected G 3) (hn5 : 5 ≤ n) :
    ∃ x y : Fin n, G.Adj x y ∧ IsKConnected (contractGraph G x y) 3 := by
  classical
  by_contra hno_edge
  push Not at hno_edge
  -- Every edge `x - y` admits `z ∉ {x, y}` and two separated vertices `u, w ∉ {x, y, z}`!
  have hsep_all : ∀ x y : Fin n, G.Adj x y →
      ∃ z u w : Fin n, z ≠ x ∧ z ≠ y ∧
        u ∉ ({x, y, z} : Finset (Fin n)) ∧ w ∉ ({x, y, z} : Finset (Fin n)) ∧
        w ∉ compAvoid G {x, y, z} u := by
    intro x y hxy
    have hnot3 := hno_edge x y hxy
    by_contra hall; push Not at hall
    apply hnot3
    refine contractGraph_is3Conn_of_no_sep h3 hn5 hxy fun z hzx hzy u v hu hv => ?_
    exact mem_compAvoid.mp (hall z u v hzx hzy hu hv)
  -- Since `G` is 3-connected (`n ≥ 5`), `G` has at least one edge, so the family of 4-tuples
  -- `(x, y, z, u)` is nonempty; choose one minimizing `(compAvoid G {x, y, z} u).card`!
  let Good (p : Fin n × Fin n × Fin n × Fin n) : Prop :=
    let (x, y, z, u) := p
    G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ u ∉ ({x, y, z} : Finset (Fin n)) ∧
      ∃ w : Fin n, w ∉ ({x, y, z} : Finset (Fin n)) ∧ w ∉ compAvoid G {x, y, z} u
  let goodSet : Finset (Fin n × Fin n × Fin n × Fin n) := Finset.univ.filter Good
  have hgood_ne : goodSet.Nonempty := by
    have hdeg := degree_ge_of_isKConnected h3 ⟨0, by omega⟩
    have hne : (Finset.univ.filter (fun u => G.Adj ⟨0, by omega⟩ u)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨y, hy⟩
    have hxy : G.Adj ⟨0, by omega⟩ y := (Finset.mem_filter.mp hy).2
    rcases hsep_all ⟨0, by omega⟩ y hxy with ⟨z, u, w, hzx, hzy, hu, hw, hwnot⟩
    exact ⟨(⟨0, by omega⟩, y, z, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hzx, hzy, hu, w, hw, hwnot⟩⟩
  let compSize (p : Fin n × Fin n × Fin n × Fin n) : Nat :=
    (compAvoid G {p.1, p.2.1, p.2.2.1} p.2.2.2).card
  obtain ⟨⟨x, y, z, u⟩, hmin_mem, hmin⟩ := Finset.exists_min_image goodSet compSize hgood_ne
  rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨hxy, hzx, hzy, hu, w₀, hw₀, hw₀_not⟩
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let S : Finset (Fin n) := {x, y, z}
  let C : Finset (Fin n) := compAvoid G S u
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
  -- By 3-connectivity, `z ∈ S` has a neighbor `v ∈ C`!
  obtain ⟨v, hvC, hzv⟩ := sep_vertex_has_nbr_in_comp h3 hScard hu hw₀ hw₀_not z (by simp [S])
  have hv_notS : v ∉ S := Finset.disjoint_left.mp compAvoid_disjoint hvC
  -- Apply `hsep_all` to the edge `z - v`!
  obtain ⟨t, a₁, a₂, htz, htv, ha₁, ha₂, ha₂_not⟩ := hsep_all z v hzv
  let T : Finset (Fin n) := {z, v, t}
  -- Note `x ∉ {z, v}` and `y ∉ {z, v}`, so at least one of `x, y` is outside `T`!
  have hx_not_zv : x ≠ z ∧ x ≠ v := ⟨hzx.symm, fun h => hv_notS (by simp [S, h])⟩
  have hy_not_zv : y ≠ z ∧ y ≠ v := ⟨hzy.symm, fun h => hv_notS (by simp [S, h])⟩
  -- Pick `m₀ ∈ {x, y} \ T` and let `M = compAvoid G T m₀`!
  have hm₀_ex : ∃ m₀ : Fin n, (m₀ = x ∨ m₀ = y) ∧ m₀ ∉ T := by
    by_cases hxt : x = t
    · exact ⟨y, Or.inr rfl, by simp [T, hy_not_zv.1, hy_not_zv.2, hxt ▸ hxy_ne.symm]⟩
    · exact ⟨x, Or.inl rfl, by simp [T, hx_not_zv.1, hx_not_zv.2, hxt]⟩
  rcases hm₀_ex with ⟨m₀, hm₀xy, hm₀_notT⟩
  -- Both `x` and `y` (whichever are not in `T`) belong to `compAvoid G T m₀`!
  have hxy_in_M : ∀ q : Fin n, (q = x ∨ q = y) → q ∉ T → q ∈ compAvoid G T m₀ := by
    intro q hq hqT
    rcases hm₀xy with rfl | rfl <;> rcases hq with rfl | rfl
    · exact self_mem_compAvoid hm₀_notT
    · exact compAvoid_closed (self_mem_compAvoid hm₀_notT) hqT hxy
    · exact compAvoid_closed (self_mem_compAvoid hm₀_notT) hqT hxy.symm
    · exact self_mem_compAvoid hm₀_notT
  -- Pick `b₀ ∈ {a₁, a₂}` outside `compAvoid G T m₀` (since `a₂ ∉ compAvoid G T a₁`, they can't both be in `compAvoid G T m₀`!)
  have hb₀_ex : ∃ b₀ : Fin n, b₀ ∉ T ∧ b₀ ∉ compAvoid G T m₀ := by
    by_cases h1 : a₁ ∈ compAvoid G T m₀
    · refine ⟨a₂, ha₂, fun h2 => ha₂_not ?_⟩
      obtain ⟨p, hp⟩ := compAvoid_conn h1 h2
      exact mem_compAvoid.mpr ⟨p, fun q hq => Finset.disjoint_left.mp compAvoid_disjoint (hp q hq)⟩
    · exact ⟨a₁, ha₁, h1⟩
  rcases hb₀_ex with ⟨b₀, hb₀_notT, hb₀_notM⟩
  let E : Finset (Fin n) := compAvoid G T b₀
  -- Every vertex of `E` is outside `S = {x, y, z}`!
  have hE_disj_S : Disjoint E S := by
    rw [Finset.disjoint_left]
    intro q hqE hqS
    have hq_notT : q ∉ T := Finset.disjoint_left.mp compAvoid_disjoint hqE
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with rfl | rfl | rfl
    · have hqM := hxy_in_M q (Or.inl rfl) hq_notT
      obtain ⟨p1, hp1⟩ := mem_compAvoid.mp hqM
      obtain ⟨p2, hp2⟩ := mem_compAvoid.mp hqE
      exact hb₀_notM (mem_compAvoid.mpr ⟨p1.append p2.reverse, fun r hr => by
        rcases walk_mem_support_append p1 p2.reverse hr with h | h
        · exact hp1 r h
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact hp2 r h⟩)
    · have hqM := hxy_in_M q (Or.inr rfl) hq_notT
      obtain ⟨p1, hp1⟩ := mem_compAvoid.mp hqM
      obtain ⟨p2, hp2⟩ := mem_compAvoid.mp hqE
      exact hb₀_notM (mem_compAvoid.mpr ⟨p1.append p2.reverse, fun r hr => by
        rcases walk_mem_support_append p1 p2.reverse hr with h | h
        · exact hp1 r h
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact hp2 r h⟩)
    · exact hq_notT (by simp [T])
  -- By 3-connectivity, `v ∈ T` has a neighbor `e₁ ∈ E`!
  have hTcard : T.card = 3 := by
    have hzv_ne : z ≠ v := G.ne_of_adj hzv
    rw [Finset.card_insert_of_notMem (by simp [hzv_ne, htz.symm]),
        Finset.card_insert_of_notMem (by simp [htv.symm]), Finset.card_singleton]
  have hm₀_notE : m₀ ∉ E := by
    intro hmE
    rcases mem_compAvoid.mp hmE with ⟨p, hp⟩
    exact hb₀_notM (mem_compAvoid.mpr ⟨p.reverse, fun r hr => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr; exact hp r hr⟩)
  obtain ⟨e₁, he₁E, hve₁⟩ := sep_vertex_has_nbr_in_comp h3 hTcard hb₀_notT hm₀_notT hm₀_notE v (by simp [T])
  -- Since `e₁ ∈ E` avoids `S` and `v ∈ C` is adjacent to `e₁`, `e₁ ∈ C`!
  have he₁C : e₁ ∈ C := compAvoid_closed hvC (Finset.disjoint_left.mp hE_disj_S he₁E) hve₁
  -- Since `E` is connected and avoids `S`, ALL of `E` is contained in `C`!
  have hEC : E ⊆ C := by
    intro q hqE
    obtain ⟨p, hp⟩ := compAvoid_conn he₁E hqE
    have hwalk : ∀ {a b : Fin n} (r : G.Walk a b), a ∈ C → (∀ w ∈ r.support, w ∈ E) → b ∈ C := by
      intro a b r
      induction r with
      | nil => intro ha _; exact ha
      | @cons a b c hadj r' ih =>
        intro ha hr
        have hbE : b ∈ E := hr b (by simp [SimpleGraph.Walk.support_cons])
        exact ih (compAvoid_closed ha (Finset.disjoint_left.mp hE_disj_S hbE) hadj)
          (fun w hw => hr w (by simp [SimpleGraph.Walk.support_cons, hw]))
    exact hwalk p he₁C hp
  -- And `v ∈ C \ E`, so `E.card < C.card`, contradicting minimality of `(x, y, z, u)`!
  have hv_notE : v ∉ E := fun h => Finset.disjoint_left.mp compAvoid_disjoint h (by simp [T])
  have hE_lt : E.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hEC, fun hEq => hv_notE (hEq ▸ hvC)⟩)
  have hmem_good : (z, v, t, b₀) ∈ goodSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, htz, htv, hb₀_notT, m₀, hm₀_notT, hm₀_notE⟩
  have hle : C.card ≤ E.card := hmin (z, v, t, b₀) hmem_good
  omega

/-! ### Section 4: Structure of 3-connected `{K₅, W₅, Prism⁺}`-minor-free graphs -/

/-- `G` has a 3-vertex cover: three distinct vertices touching every edge of `G`. -/
def HasThreeVertexCover {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
    ∀ u v : Fin n, G.Adj u v →
      u ∈ ({v0, v1, v2} : Finset (Fin n)) ∨ v ∈ ({v0, v1, v2} : Finset (Fin n))

/-- `G` is isomorphic to the 6-vertex triangular prism `PrismGraph`. -/
def IsPrism {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin n ≃ Fin 6, ∀ u v : Fin n, G.Adj u v ↔ PrismGraph.Adj (e u) (e v)

/-- `PrismGraph` is vertex-transitive: for every `v₀ : Fin 6`, there is an automorphism of
`PrismGraph` mapping `v₀` to `0`. -/
private def prismToZeroFun (v₀ : Fin 6) : Fin 6 → Fin 6 :=
  match v₀.val with
  | 0 => ![0, 1, 2, 3, 4, 5]
  | 1 => ![2, 0, 1, 5, 3, 4]
  | 2 => ![1, 2, 0, 4, 5, 3]
  | 3 => ![3, 4, 5, 0, 1, 2]
  | 4 => ![5, 3, 4, 2, 0, 1]
  | _ => ![4, 5, 3, 1, 2, 0]

private def prismFromZeroFun (v₀ : Fin 6) : Fin 6 → Fin 6 :=
  match v₀.val with
  | 0 => ![0, 1, 2, 3, 4, 5]
  | 1 => ![1, 2, 0, 4, 5, 3]
  | 2 => ![2, 0, 1, 5, 3, 4]
  | 3 => ![3, 4, 5, 0, 1, 2]
  | 4 => ![4, 5, 3, 1, 2, 0]
  | _ => ![5, 3, 4, 2, 0, 1]

private def prismToZero (v₀ : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun := prismToZeroFun v₀
  invFun := prismFromZeroFun v₀
  left_inv := fun i => by fin_cases v₀ <;> fin_cases i <;> rfl
  right_inv := fun i => by fin_cases v₀ <;> fin_cases i <;> rfl

private lemma prismToZero_apply_self (v₀ : Fin 6) : prismToZero v₀ v₀ = 0 := by
  fin_cases v₀ <;> rfl

private lemma prismToZero_adj (v₀ u v : Fin 6) :
    PrismGraph.Adj (prismToZero v₀ u) (prismToZero v₀ v) ↔ PrismGraph.Adj u v := by
  change PrismAdj (prismToZeroFun v₀ u) (prismToZeroFun v₀ v) ↔ PrismAdj u v
  fin_cases v₀ <;> fin_cases u <;> fin_cases v <;> simp [prismToZeroFun, PrismAdj]

/-- Reusable `Prism⁺`-minor constructor from 6 small branch sets (each a singleton or an edge). -/
private lemma hasMinor_prismPlus_of_bags {n : Nat} {G : SimpleGraph (Fin n)}
    (B : Fin 6 → Finset (Fin n))
    (hsmall : ∀ i, (∃ u, B i = {u}) ∨ (∃ u v, G.Adj u v ∧ B i = {u, v}))
    (hdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (B i) (B j))
    (h01 : ∃ u ∈ B 0, ∃ v ∈ B 1, G.Adj u v)
    (h12 : ∃ u ∈ B 1, ∃ v ∈ B 2, G.Adj u v)
    (h02 : ∃ u ∈ B 0, ∃ v ∈ B 2, G.Adj u v)
    (h34 : ∃ u ∈ B 3, ∃ v ∈ B 4, G.Adj u v)
    (h45 : ∃ u ∈ B 4, ∃ v ∈ B 5, G.Adj u v)
    (h35 : ∃ u ∈ B 3, ∃ v ∈ B 5, G.Adj u v)
    (h03 : ∃ u ∈ B 0, ∃ v ∈ B 3, G.Adj u v)
    (h14 : ∃ u ∈ B 1, ∃ v ∈ B 4, G.Adj u v)
    (h25 : ∃ u ∈ B 2, ∃ v ∈ B 5, G.Adj u v)
    (h04 : ∃ u ∈ B 0, ∃ v ∈ B 4, G.Adj u v) :
    HasMinor G PrismPlusGraph := by
  refine hasMinor_of_single_contract B (fun i => ?_) hdisj hsmall (fun w₁ w₂ hadj => ?_)
  · rcases hsmall i with ⟨u, hu⟩ | ⟨u, v, _, huv⟩
    · exact ⟨u, by simp [hu]⟩
    · exact ⟨u, by simp [huv]⟩
  · have hsymm : ∀ {a b : Fin 6}, (∃ u ∈ B a, ∃ v ∈ B b, G.Adj u v) →
        ∃ u ∈ B b, ∃ v ∈ B a, G.Adj u v := fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩
    fin_cases w₁ <;> fin_cases w₂ <;> simp only [PrismPlusGraph, PrismPlusAdj] at hadj <;>
      try contradiction
    all_goals first
      | exact h01 | exact hsymm h01
      | exact h12 | exact hsymm h12
      | exact h02 | exact hsymm h02
      | exact h34 | exact hsymm h34
      | exact h45 | exact hsymm h45
      | exact h35 | exact hsymm h35
      | exact h03 | exact hsymm h03
      | exact h14 | exact hsymm h14
      | exact h25 | exact hsymm h25
      | exact h04 | exact hsymm h04

/-- 7-vertex `Prism⁺`-minor constructor: bag `0` is `{a₀, a₁}` (an edge) and bags `1..5` are
singletons `{b}, {c}, {d}, {e}, {f}`, all 7 vertices pairwise distinct. -/
private lemma hasMinor_prismPlus_7 {n : Nat} {G : SimpleGraph (Fin n)}
    (a₀ a₁ b c d e f : Fin n)
    (hnd : [a₀, a₁, b, c, d, e, f].Nodup)
    (haa : G.Adj a₀ a₁)
    (h01 : G.Adj a₀ b ∨ G.Adj a₁ b)
    (h12 : G.Adj b c)
    (h02 : G.Adj a₀ c ∨ G.Adj a₁ c)
    (h34 : G.Adj d e)
    (h45 : G.Adj e f)
    (h35 : G.Adj d f)
    (h03 : G.Adj a₀ d ∨ G.Adj a₁ d)
    (h14 : G.Adj b e)
    (h25 : G.Adj c f)
    (h04 : G.Adj a₀ e ∨ G.Adj a₁ e) :
    HasMinor G PrismPlusGraph := by
  let B : Fin 6 → Finset (Fin n) := fun i =>
    match i.val with
    | 0 => {a₀, a₁} | 1 => {b} | 2 => {c} | 3 => {d} | 4 => {e} | _ => {f}
  refine hasMinor_prismPlus_of_bags B (fun i => ?_) (fun i j hij => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i
    · exact Or.inr ⟨a₀, a₁, haa, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inl ⟨f, rfl⟩
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    all_goals dsimp only [B] at hz1 hz2
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    all_goals cases hz1 <;> cases hz2 <;> simp_all [List.nodup_cons]
  · rcases h01 with h | h
    · exact ⟨a₀, by simp [B], b, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], b, by simp [B], h⟩
  · exact ⟨b, by simp [B], c, by simp [B], h12⟩
  · rcases h02 with h | h
    · exact ⟨a₀, by simp [B], c, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], c, by simp [B], h⟩
  · exact ⟨d, by simp [B], e, by simp [B], h34⟩
  · exact ⟨e, by simp [B], f, by simp [B], h45⟩
  · exact ⟨d, by simp [B], f, by simp [B], h35⟩
  · rcases h03 with h | h
    · exact ⟨a₀, by simp [B], d, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], d, by simp [B], h⟩
  · exact ⟨b, by simp [B], e, by simp [B], h14⟩
  · exact ⟨c, by simp [B], f, by simp [B], h25⟩
  · rcases h04 with h | h
    · exact ⟨a₀, by simp [B], e, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], e, by simp [B], h⟩

/-- 8-vertex `Prism⁺`-minor constructor: bags `0` and `3` are edges `{a₀, a₁}` and `{d₀, d₁}`,
and bags `1, 2, 4, 5` are singletons `{b}, {c}, {e}, {f}`, all 8 vertices pairwise distinct. -/
private lemma hasMinor_prismPlus_8 {n : Nat} {G : SimpleGraph (Fin n)}
    (a₀ a₁ b c d₀ d₁ e f : Fin n)
    (hnd : [a₀, a₁, b, c, d₀, d₁, e, f].Nodup)
    (haa : G.Adj a₀ a₁) (hdd : G.Adj d₀ d₁)
    (h01 : G.Adj a₀ b ∨ G.Adj a₁ b)
    (h12 : G.Adj b c)
    (h02 : G.Adj a₀ c ∨ G.Adj a₁ c)
    (h34 : G.Adj d₀ e ∨ G.Adj d₁ e)
    (h45 : G.Adj e f)
    (h35 : G.Adj d₀ f ∨ G.Adj d₁ f)
    (h03 : G.Adj a₀ d₀ ∨ G.Adj a₀ d₁ ∨ G.Adj a₁ d₀ ∨ G.Adj a₁ d₁)
    (h14 : G.Adj b e)
    (h25 : G.Adj c f)
    (h04 : G.Adj a₀ e ∨ G.Adj a₁ e) :
    HasMinor G PrismPlusGraph := by
  let B : Fin 6 → Finset (Fin n) := fun i =>
    match i.val with
    | 0 => {a₀, a₁} | 1 => {b} | 2 => {c} | 3 => {d₀, d₁} | 4 => {e} | _ => {f}
  refine hasMinor_prismPlus_of_bags B (fun i => ?_) (fun i j hij => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i
    · exact Or.inr ⟨a₀, a₁, haa, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨d₀, d₁, hdd, rfl⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inl ⟨f, rfl⟩
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    all_goals dsimp only [B] at hz1 hz2
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    all_goals cases hz1 <;> cases hz2 <;> simp_all [List.nodup_cons]
  · rcases h01 with h | h
    · exact ⟨a₀, by simp [B], b, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], b, by simp [B], h⟩
  · exact ⟨b, by simp [B], c, by simp [B], h12⟩
  · rcases h02 with h | h
    · exact ⟨a₀, by simp [B], c, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], c, by simp [B], h⟩
  · rcases h34 with h | h
    · exact ⟨d₀, by simp [B], e, by simp [B], h⟩
    · exact ⟨d₁, by simp [B], e, by simp [B], h⟩
  · exact ⟨e, by simp [B], f, by simp [B], h45⟩
  · rcases h35 with h | h
    · exact ⟨d₀, by simp [B], f, by simp [B], h⟩
    · exact ⟨d₁, by simp [B], f, by simp [B], h⟩
  · rcases h03 with h | h | h | h
    · exact ⟨a₀, by simp [B], d₀, by simp [B], h⟩
    · exact ⟨a₀, by simp [B], d₁, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], d₀, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], d₁, by simp [B], h⟩
  · exact ⟨b, by simp [B], e, by simp [B], h14⟩
  · exact ⟨c, by simp [B], f, by simp [B], h25⟩
  · rcases h04 with h | h
    · exact ⟨a₀, by simp [B], e, by simp [B], h⟩
    · exact ⟨a₁, by simp [B], e, by simp [B], h⟩

/-! #### Finite `n = 6` case verification for Subcases B1 and B2 -/

private def fin6All : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def edgeInList (L : List (Fin 6 × Fin 6)) (u v : Fin 6) : Bool :=
  L.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

private def permInjBool (p : Fin 6 → Fin 6) : Bool :=
  fin6All.all fun i => fin6All.all fun j => (i == j) || (p i != p j)

private def isSubEmbBool (adj : Fin 6 → Fin 6 → Bool) (edges : List (Fin 6 × Fin 6))
    (p : Fin 6 → Fin 6) : Bool :=
  permInjBool p && edges.all (fun e => adj (p e.1) (p e.2))

private def isIsoBool (adj : Fin 6 → Fin 6 → Bool) (edges : List (Fin 6 × Fin 6))
    (p : Fin 6 → Fin 6) : Bool :=
  permInjBool p && fin6All.all fun i => fin6All.all fun j =>
    (adj (p i) (p j) == edgeInList edges i j)

private def is3VCBool (adj : Fin 6 → Fin 6 → Bool) (v0 v1 v2 : Fin 6) : Bool :=
  (v0 != v1) && (v0 != v2) && (v1 != v2) &&
  fin6All.all fun u => fin6All.all fun v =>
    (!adj u v) || u == v0 || u == v1 || u == v2 || v == v0 || v == v1 || v == v2

private def minDeg3Bool (adj : Fin 6 → Fin 6 → Bool) : Bool :=
  fin6All.all fun u => 3 ≤ (fin6All.filter (fun v => adj u v)).length

private def prismEdgesList : List (Fin 6 × Fin 6) :=
  [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]

private def prismPlusEdgesList : List (Fin 6 × Fin 6) :=
  (0,4) :: prismEdgesList

private def w5EdgesList : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(5,1)]

private def permOfTuple (a b c d e f : Fin 6) : Fin 6 → Fin 6 := ![a, b, c, d, e, f]

private def ppCoversB1 : List (Fin 6 → Fin 6) :=
  [ permOfTuple 0 1 2 3 4 5, permOfTuple 1 0 3 4 2 5, permOfTuple 0 1 4 3 2 5,
    permOfTuple 2 0 1 5 3 4, permOfTuple 1 0 2 4 3 5, permOfTuple 2 1 0 5 4 3 ]

private def w5CoversB1 : List (Fin 6 → Fin 6) :=
  [ permOfTuple 2 0 1 4 5 3 ]

private def ppCoversB2 : List (Fin 6 → Fin 6) :=
  [ permOfTuple 0 2 4 1 5 3, permOfTuple 1 2 5 0 4 3, permOfTuple 2 3 4 1 5 0,
    permOfTuple 2 3 5 0 4 1, permOfTuple 0 4 3 1 2 5, permOfTuple 1 3 5 0 4 2,
    permOfTuple 0 3 4 1 5 2, permOfTuple 1 5 3 0 2 4, permOfTuple 3 2 4 1 5 0,
    permOfTuple 3 2 5 0 4 1, permOfTuple 0 4 2 1 3 5, permOfTuple 1 5 2 0 3 4,
    permOfTuple 2 4 0 5 3 1, permOfTuple 2 5 1 4 3 0 ]

private def w5CoversB2 : List (Fin 6 → Fin 6) :=
  [ permOfTuple 3 0 1 5 2 4, permOfTuple 2 0 1 5 3 4 ]

private def adjMaskB1 (m : Nat) (u v : Fin 6) : Bool :=
  edgeInList [(0,1),(0,2),(1,2),(0,3),(1,4),(5,2),(5,3),(5,4)] u v ||
  (((m >>> 0) &&& 1 == 1) && ((u == 0 && v == 4) || (u == 4 && v == 0))) ||
  (((m >>> 1) &&& 1 == 1) && ((u == 1 && v == 3) || (u == 3 && v == 1))) ||
  (((m >>> 2) &&& 1 == 1) && ((u == 2 && v == 3) || (u == 3 && v == 2))) ||
  (((m >>> 3) &&& 1 == 1) && ((u == 2 && v == 4) || (u == 4 && v == 2))) ||
  (((m >>> 4) &&& 1 == 1) && ((u == 3 && v == 4) || (u == 4 && v == 3)))

private def adjMaskB2 (m : Nat) (u v : Fin 6) : Bool :=
  edgeInList [(0,1),(0,4),(1,5),(4,2),(4,3),(5,2),(5,3)] u v ||
  (((m >>> 0) &&& 1 == 1) && ((u == 0 && v == 2) || (u == 2 && v == 0))) ||
  (((m >>> 1) &&& 1 == 1) && ((u == 0 && v == 3) || (u == 3 && v == 0))) ||
  (((m >>> 2) &&& 1 == 1) && ((u == 1 && v == 2) || (u == 2 && v == 1))) ||
  (((m >>> 3) &&& 1 == 1) && ((u == 1 && v == 3) || (u == 3 && v == 1))) ||
  (((m >>> 4) &&& 1 == 1) && ((u == 2 && v == 3) || (u == 3 && v == 2))) ||
  (((m >>> 5) &&& 1 == 1) && ((u == 0 && v == 5) || (u == 5 && v == 0))) ||
  (((m >>> 6) &&& 1 == 1) && ((u == 1 && v == 4) || (u == 4 && v == 1)))

private def checkMaskB1 (m : Nat) : Bool :=
  let adj := adjMaskB1 m
  (!minDeg3Bool adj) ||
  ppCoversB1.any (isSubEmbBool adj prismPlusEdgesList) ||
  w5CoversB1.any (isSubEmbBool adj w5EdgesList) ||
  is3VCBool adj 0 1 5 ||
  isIsoBool adj prismEdgesList (permOfTuple 0 1 2 3 4 5)

private def checkMaskB2 (m : Nat) : Bool :=
  let adj := adjMaskB2 m
  ((m &&& 15) == 0) || (!minDeg3Bool adj) ||
  ppCoversB2.any (isSubEmbBool adj prismPlusEdgesList) ||
  w5CoversB2.any (isSubEmbBool adj w5EdgesList) ||
  is3VCBool adj 0 4 5 ||
  is3VCBool adj 1 4 5 ||
  isIsoBool adj prismEdgesList (permOfTuple 0 3 4 1 5 2) ||
  isIsoBool adj prismEdgesList (permOfTuple 0 2 4 1 5 3)

private lemma all_checkMaskB1 : (List.range 32).all checkMaskB1 = true := by decide
private lemma all_checkMaskB2 : (List.range 128).all checkMaskB2 = true := by decide

private lemma mem_fin6All (i : Fin 6) : i ∈ fin6All := by
  fin_cases i <;> decide

private lemma permInj_of_bool {p : Fin 6 → Fin 6} (h : permInjBool p = true) :
    Function.Injective p := by
  intro i j hij
  have h1 := List.all_eq_true.mp h i (mem_fin6All i)
  have h2 := List.all_eq_true.mp h1 j (mem_fin6All j)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
  rcases h2 with hEq | hne
  · exact hEq
  · exact absurd hij hne

private lemma hasMinor_prismPlus_of_subEmb {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 6 ≃ Fin n) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    {p : Fin 6 → Fin 6} (hp : isSubEmbBool adj prismPlusEdgesList p = true) :
    HasMinor G PrismPlusGraph := by
  simp only [isSubEmbBool, Bool.and_eq_true] at hp
  have hinj : Function.Injective (fun i => e (p i)) := e.injective.comp (permInj_of_bool hp.1)
  refine hasMinor_of_emb (fun i => e (p i)) hinj fun i j hPP => ?_
  have hmem : (i, j) ∈ prismPlusEdgesList ∨ (j, i) ∈ prismPlusEdgesList := by
    fin_cases i <;> fin_cases j <;> simp only [PrismPlusGraph, PrismPlusAdj] at hPP <;>
      try contradiction
    all_goals decide
  rcases hmem with hm | hm
  · exact (hadj _ _).mp (List.all_eq_true.mp hp.2 (i, j) hm)
  · exact ((hadj _ _).mp (List.all_eq_true.mp hp.2 (j, i) hm)).symm

private lemma hasMinor_w5_of_subEmb {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 6 ≃ Fin n) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    {p : Fin 6 → Fin 6} (hp : isSubEmbBool adj w5EdgesList p = true) :
    HasMinor G W5Graph := by
  simp only [isSubEmbBool, Bool.and_eq_true] at hp
  have hinj : Function.Injective (fun i => e (p i)) := e.injective.comp (permInj_of_bool hp.1)
  refine hasMinor_of_emb (fun i => e (p i)) hinj fun i j hW5 => ?_
  have hmem : (i, j) ∈ w5EdgesList ∨ (j, i) ∈ w5EdgesList := by
    fin_cases i <;> fin_cases j <;> simp only [W5Graph, W5Adj] at hW5 <;>
      try contradiction
    all_goals decide
  rcases hmem with hm | hm
  · exact (hadj _ _).mp (List.all_eq_true.mp hp.2 (i, j) hm)
  · exact ((hadj _ _).mp (List.all_eq_true.mp hp.2 (j, i) hm)).symm

private lemma has3VC_of_bool {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 6 ≃ Fin n) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    {v0 v1 v2 : Fin 6} (h : is3VCBool adj v0 v1 v2 = true) :
    HasThreeVertexCover G := by
  simp only [is3VCBool, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨h01, h02⟩, h12⟩, hall⟩
  refine ⟨e v0, e v1, e v2, e.injective.ne h01, e.injective.ne h02, e.injective.ne h12, ?_⟩
  intro u v huv
  have ha : adj (e.symm u) (e.symm v) = true := (hadj _ _).mpr (by simpa using huv)
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall (e.symm u) (mem_fin6All _))
    (e.symm v) (mem_fin6All _)
  simp only [ha, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with ((((h' | h') | h') | h') | h') | h'
  · left; simp [← h']
  · left; simp [← h']
  · left; simp [← h']
  · right; simp [← h']
  · right; simp [← h']
  · right; simp [← h']

private lemma edgeInList_prism_iff (i j : Fin 6) :
    edgeInList prismEdgesList i j = true ↔ PrismGraph.Adj i j := by
  change edgeInList prismEdgesList i j = true ↔ PrismAdj i j
  fin_cases i <;> fin_cases j <;> simp [edgeInList, prismEdgesList, PrismAdj]

private lemma isPrism_of_bool {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 6 ≃ Fin n) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    {p : Fin 6 → Fin 6} (h : isIsoBool adj prismEdgesList p = true) :
    IsPrism G := by
  simp only [isIsoBool, Bool.and_eq_true] at h
  have hp_bij : Function.Bijective p := Finite.injective_iff_bijective.mp (permInj_of_bool h.1)
  let pe : Fin 6 ≃ Fin 6 := Equiv.ofBijective p hp_bij
  refine ⟨e.symm.trans pe.symm, fun u v => ?_⟩
  let i := pe.symm (e.symm u)
  let j := pe.symm (e.symm v)
  have hpi : e (p i) = u := by
    change e (pe (pe.symm (e.symm u))) = u; simp
  have hpj : e (p j) = v := by
    change e (pe (pe.symm (e.symm v))) = v; simp
  have hEq := List.all_eq_true.mp (List.all_eq_true.mp h.2 i (mem_fin6All i)) j (mem_fin6All j)
  simp only [beq_iff_eq] at hEq
  rw [← hpi, ← hpj, ← hadj (p i) (p j), hEq, edgeInList_prism_iff]
  change PrismGraph.Adj i j ↔ PrismGraph.Adj (pe.symm (e.symm (e (p i)))) (pe.symm (e.symm (e (p j))))
  simp [i, j, pe, hpi, hpj]

private lemma minDeg3Bool_of_is3Conn {n : Nat} {G : SimpleGraph (Fin n)}
    (h3 : IsKConnected G 3) (e : Fin 6 ≃ Fin n) (adj : Fin 6 → Fin 6 → Bool)
    (hadj : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j)) :
    minDeg3Bool adj = true := by
  classical
  rw [minDeg3Bool, List.all_eq_true]
  intro u _
  rw [decide_eq_true_iff]
  have hdeg := degree_ge_of_isKConnected h3 (e u)
  have hcard : (Finset.univ.filter (fun w => G.Adj (e u) w)).card =
      (fin6All.filter (fun v => adj u v)).length := by
    have h1 : (Finset.univ.filter (fun w => G.Adj (e u) w)).card =
        (Finset.univ.filter (fun v : Fin 6 => adj u v = true)).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (hadj u (e.symm w)).mpr (by simpa using hw)
      · intro w₁ _ w₂ _ hEq; exact e.symm.injective hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj u v).mp hv⟩, by simp⟩
    rw [h1]
    have hnd : fin6All.Nodup := by decide
    have hto : (fin6All.filter (fun v => adj u v)).toFinset =
        Finset.univ.filter (fun v : Fin 6 => adj u v = true) := by
      ext v; simp [mem_fin6All]
    rw [← hto, List.toFinset_card_of_nodup (hnd.filter _)]
  omega

/-- Helper: build an `Equiv` `Fin 6 ≃ Fin n` from 6 pairwise distinct vertices when `n = 6`. -/
private noncomputable def equivFin6OfNodup {n : Nat} (hn : n = 6)
    (v0 v1 v2 v3 v4 v5 : Fin n) (hnd : [v0, v1, v2, v3, v4, v5].Nodup) : Fin 6 ≃ Fin n := by
  let f : Fin 6 → Fin n := ![v0, v1, v2, v3, v4, v5]
  have hinj : Function.Injective f := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
      ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h05 | exact absurd hij.symm h05
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h15 | exact absurd hij.symm h15
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h25 | exact absurd hij.symm h25
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij h35 | exact absurd hij.symm h35
      | exact absurd hij h45 | exact absurd hij.symm h45
  have hcard : Fintype.card (Fin 6) = Fintype.card (Fin n) := by simp [hn]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma bit_test_5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat
    (((m >>> 0) &&& 1 == 1) = b0) ∧ (((m >>> 1) &&& 1 == 1) = b1) ∧
    (((m >>> 2) &&& 1 == 1) = b2) ∧ (((m >>> 3) &&& 1 == 1) = b3) ∧
    (((m >>> 4) &&& 1 == 1) = b4) ∧ m < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bit_test_7 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let m := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
             16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat
    (((m >>> 0) &&& 1 == 1) = b0) ∧ (((m >>> 1) &&& 1 == 1) = b1) ∧
    (((m >>> 2) &&& 1 == 1) = b2) ∧ (((m >>> 3) &&& 1 == 1) = b3) ∧
    (((m >>> 4) &&& 1 == 1) = b4) ∧ (((m >>> 5) &&& 1 == 1) = b5) ∧
    (((m >>> 6) &&& 1 == 1) = b6) ∧ m < 128 ∧
    ((m &&& 15 == 0) = (!b0 && !b1 && !b2 && !b3)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma cover_triple_B1 (x1 x2 x3 y1 y2 y3 : Bool)
    (h1 : (x1 || y1) = true) (h2 : (x2 || y2) = true) (h3 : (x3 || y3) = true)
    (hx : 2 ≤ x1.toNat + x2.toNat + x3.toNat) (hy : 2 ≤ y1.toNat + y2.toNat + y3.toNat) :
    (x1 = true ∧ y1 = true ∧ x2 = true ∧ y3 = true) ∨
    (x1 = true ∧ y1 = true ∧ x3 = true ∧ y2 = true) ∨
    (x2 = true ∧ y2 = true ∧ x1 = true ∧ y3 = true) ∨
    (x2 = true ∧ y2 = true ∧ x3 = true ∧ y1 = true) ∨
    (x3 = true ∧ y3 = true ∧ x1 = true ∧ y2 = true) ∨
    (x3 = true ∧ y3 = true ∧ x2 = true ∧ y1 = true) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;>
    simp_all

private lemma cover_triple_A (x1 x2 x3 y1 y2 y3 : Bool)
    (h1 : (x1 || y1) = true) (h2 : (x2 || y2) = true) (h3 : (x3 || y3) = true)
    (hx : 2 ≤ x1.toNat + x2.toNat + x3.toNat) (hy : 2 ≤ y1.toNat + y2.toNat + y3.toNat) :
    (x1 = true ∧ x2 = true ∧ y1 = true ∧ y3 = true) ∨
    (x1 = true ∧ x2 = true ∧ y2 = true ∧ y3 = true) ∨
    (y1 = true ∧ y2 = true ∧ x1 = true ∧ x3 = true) ∨
    (y1 = true ∧ y2 = true ∧ x2 = true ∧ x3 = true) ∨
    (x1 = true ∧ x3 = true ∧ y2 = true ∧ y3 = true) ∨
    (y1 = true ∧ y3 = true ∧ x2 = true ∧ x3 = true) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;>
    simp_all

open Classical in
private lemma card_filter_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : α → Prop) :
    (({a, b, c} : Finset α).filter P).card =
      (decide (P a)).toNat + (decide (P b)).toNat + (decide (P c)).toNat := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    simp [ha, hb, hc, hab, hac, hbc]

open Classical in
/-- **3-Connected `{K₅, W₅, Prism⁺}`-Minor-Free Structure Theorem:**
Every 3-connected graph on `n ≥ 4` vertices with no `K₅`, `W₅`, or `Prism⁺` minor either has a
3-vertex cover or is isomorphic to the triangular prism `PrismGraph`. -/
theorem threeConn_structure :
    ∀ (n : Nat), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      IsKConnected G 3 →
      ¬ HasMinor G K5Graph → ¬ HasMinor G W5Graph → ¬ HasMinor G PrismPlusGraph →
      HasThreeVertexCover G ∨ IsPrism G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn4 G h3 hK5 hW5 hPP
    -- Base case `n = 4`: any 3 vertices form a 3-vertex cover!
    by_cases hn4eq : n = 4
    · left
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], ?_⟩
      intro u v huv
      have hne : u ≠ v := G.ne_of_adj huv
      by_cases hu3 : u.val = 3
      · right
        have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by
          have : v.val ≠ 3 := fun hv3 => hne (Fin.ext (hu3.trans hv3.symm))
          omega
        rcases hv with h | h | h <;> simp [Fin.ext_iff, h]
      · left
        have hu : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
        rcases hu with h | h | h <;> simp [Fin.ext_iff, h]
    -- Base case `n = 5`: `¬ HasMinor G K5Graph` gives a non-edge `{u, v}`, whose complement is a 3-VC!
    by_cases hn5eq : n = 5
    · left
      have hnon : ∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v := by
        by_contra hall; push Not at hall
        apply hK5
        let e5 : Fin 5 ≃ Fin n := finCongr hn5eq.symm
        exact hasMinor_of_emb e5 e5.injective (fun i j hij => hall (e5 i) (e5 j) (e5.injective.ne hij))
      rcases hnon with ⟨u, v, huv_ne, hnot_adj⟩
      let S : Finset (Fin n) := Finset.univ \ {u, v}
      have hScard : S.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair huv_ne]
        omega
      rcases Finset.card_eq_three.mp hScard with ⟨v0, v1, v2, h01, h02, h12, hSeq⟩
      refine ⟨v0, v1, v2, h01, h02, h12, ?_⟩
      intro a b hab
      by_cases ha : a ∈ S
      · left; rwa [← hSeq]
      · by_cases hb : b ∈ S
        · right; rwa [← hSeq]
        · simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
            Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd hab (G.loopless.irrefl _)
          · exact absurd hab hnot_adj
          · exact absurd hab.symm hnot_adj
          · exact absurd hab (G.loopless.irrefl _)
    -- Inductive step: `n ≥ 6`! Apply Thomassen's contractible edge lemma!
    have hn6 : 6 ≤ n := by omega
    obtain ⟨x, y, hxy, h3'⟩ := thomassen_contractible_edge h3 (by omega)
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    let G' := contractGraph G x y
    have hminor' : HasMinor G G' := hasMinor_contractGraph hxy
    have hK5' : ¬ HasMinor G' K5Graph := fun h => hK5 (hminor'.trans h)
    have hW5' : ¬ HasMinor G' W5Graph := fun h => hW5 (hminor'.trans h)
    have hPP' : ¬ HasMinor G' PrismPlusGraph := fun h => hPP (hminor'.trans h)
    have hIH := ih (n - 1) (by omega) (by omega) G' h3' hK5' hW5' hPP'
    let ec := contractEquiv y
    let xIdx : Fin (n - 1) := ec.symm ⟨x, hxy_ne⟩
    have hec_xIdx : (ec xIdx).val = x := by simp [xIdx]
    have hG'_adj_nonx : ∀ u v : Fin (n - 1), u ≠ xIdx → v ≠ xIdx →
        (G'.Adj u v ↔ G.Adj (ec u).val (ec v).val) := by
      intro u v hu hv
      have hux : (ec u).val ≠ x := fun h => hu (ec.injective (Subtype.ext (by simpa [xIdx] using h)))
      have hvx : (ec v).val ≠ x := fun h => hv (ec.injective (Subtype.ext (by simpa [xIdx] using h)))
      constructor
      · rintro ⟨_, h1 | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h1
        · exact absurd h1 hux
        · exact absurd h1 hvx
      · intro hadj
        exact ⟨G.ne_of_adj hadj, Or.inl hadj⟩
    have hG'_adj_x : ∀ u : Fin (n - 1), u ≠ xIdx →
        (G'.Adj xIdx u ↔ G.Adj x (ec u).val ∨ G.Adj y (ec u).val) := by
      intro u hu
      have hux : (ec u).val ≠ x := fun h => hu (ec.injective (Subtype.ext (by simpa [xIdx] using h)))
      constructor
      · rintro ⟨_, h1 | ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact Or.inl (hec_xIdx ▸ h1)
        · exact Or.inr h2
        · exact absurd h1 hux
      · rintro (h | h)
        · exact ⟨by rw [hec_xIdx]; exact hux.symm, Or.inl (by rw [hec_xIdx]; exact h)⟩
        · exact ⟨by rw [hec_xIdx]; exact hux.symm, Or.inr (Or.inl ⟨hec_xIdx, h⟩)⟩
    rcases hIH with h3vc' | hPrism'
    -- =======================================================================
    -- BRANCH B: `G'` has a 3-vertex cover `S' = {a', b', c'}`
    -- =======================================================================
    · rcases h3vc' with ⟨a', b', c', hab', hac', hbc', hcov'⟩
      -- Helper: every `p' ∉ {a', b', c'}` is adjacent in `G'` to ALL THREE of `a', b', c'`!
      have hp'_all : ∀ p' : Fin (n - 1), p' ≠ a' → p' ≠ b' → p' ≠ c' →
          G'.Adj p' a' ∧ G'.Adj p' b' ∧ G'.Adj p' c' := by
        intro p' hpa hpb hpc
        have hdeg := degree_ge_of_isKConnected h3' p'
        have hsub : Finset.univ.filter (fun u => G'.Adj p' u) ⊆ {a', b', c'} := by
          intro u hu
          have hadj := (Finset.mem_filter.mp hu).2
          rcases hcov' p' u hadj with hp | hu'
          · simp [hpa, hpb, hpc] at hp
          · exact hu'
        have hcard_abc : ({a', b', c'} : Finset (Fin (n - 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
              Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
        have hEq : Finset.univ.filter (fun u => G'.Adj p' u) = {a', b', c'} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard_abc]; convert hdeg)
        have hmem : ∀ q, q ∈ ({a', b', c'} : Finset (Fin (n - 1))) → G'.Adj p' q := fun q hq => by
          rw [← hEq, Finset.mem_filter] at hq; exact hq.2
        exact ⟨hmem a' (by simp), hmem b' (by simp), hmem c' (by simp)⟩
      -- Split on whether `xIdx ∈ {a', b', c'}` (Subcase B2) or `xIdx ∉ {a', b', c'}` (Subcase B1)!
      by_cases hx_in_S : xIdx = a' ∨ xIdx = b' ∨ xIdx = c'
      · -- -------------------------------------------------------------------
        -- SUBCASE B2: `xIdx ∈ {a', b', c'}` — WLOG rename `{a', b', c'}` so `xIdx = a₀'`
        -- -------------------------------------------------------------------
        have hex_bc : ∃ b₀' c₀' : Fin (n - 1),
            xIdx ≠ b₀' ∧ xIdx ≠ c₀' ∧ b₀' ≠ c₀' ∧
            ({a', b', c'} : Finset (Fin (n - 1))) = {xIdx, b₀', c₀'} := by
          rcases hx_in_S with rfl | rfl | rfl
          · exact ⟨b', c', hab', hac', hbc', rfl⟩
          · exact ⟨a', c', hab'.symm, hbc', hac', by ext u; simp; tauto⟩
          · exact ⟨a', b', hac'.symm, hbc'.symm, hab', by ext u; simp; tauto⟩
        rcases hex_bc with ⟨b₀', c₀', hxb', hxc', hbc₀', hSeq'⟩
        let b : Fin n := (ec b₀').val
        let c : Fin n := (ec c₀').val
        have hxb_ne : x ≠ b := fun h => hxb' (ec.injective (Subtype.ext (by simpa [xIdx, b] using h)))
        have hxc_ne : x ≠ c := fun h => hxc' (ec.injective (Subtype.ext (by simpa [xIdx, c] using h)))
        have hyb_ne : y ≠ b := (ec b₀').property.symm
        have hyc_ne : y ≠ c := (ec c₀').property.symm
        have hbc_ne : b ≠ c := fun h => hbc₀' (ec.injective (Subtype.ext h))
        let P : Finset (Fin n) := Finset.univ \ {x, y, b, c}
        have hP_card : P.card = n - 4 := by
          have h4 : ({x, y, b, c} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxb_ne, hxc_ne]),
                Finset.card_insert_of_notMem (by simp [hyb_ne, hyc_ne]),
                Finset.card_pair hbc_ne]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h4]
        -- Every `p ∈ P` is adj to `b`, `c`, and (`x` or `y`); and `P` is independent!
        have hP_props : ∀ p ∈ P, G.Adj p b ∧ G.Adj p c ∧ (G.Adj x p ∨ G.Adj y p) := by
          intro p hp
          simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp
          rcases hp with ⟨hpx, hpy, hpb, hpc⟩
          let p' := ec.symm ⟨p, hpy⟩
          have hp'_not : p' ≠ xIdx ∧ p' ≠ b₀' ∧ p' ≠ c₀' := by
            refine ⟨fun h => hpx ?_, fun h => hpb ?_, fun h => hpc ?_⟩
            · have := congrArg (fun q => (ec q).val) h; simpa [p', xIdx] using this
            · have := congrArg (fun q => (ec q).val) h; simpa [p', b] using this
            · have := congrArg (fun q => (ec q).val) h; simpa [p', c] using this
          have hp'_notS : p' ≠ a' ∧ p' ≠ b' ∧ p' ≠ c' := by
            have hmem : p' ∉ ({xIdx, b₀', c₀'} : Finset (Fin (n - 1))) := by
              simp [hp'_not.1, hp'_not.2.1, hp'_not.2.2]
            rw [← hSeq'] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            exact hmem
          have hall' := hp'_all p' hp'_notS.1 hp'_notS.2.1 hp'_notS.2.2
          have hadj_in : ∀ q' ∈ ({xIdx, b₀', c₀'} : Finset (Fin (n - 1))), G'.Adj p' q' := by
            intro q' hq'
            rw [← hSeq'] at hq'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
            rcases hq' with rfl | rfl | rfl
            · exact hall'.1
            · exact hall'.2.1
            · exact hall'.2.2
          have hpbG : G.Adj p b := by
            have h1 := (hG'_adj_nonx p' b₀' hp'_not.1 hxb'.symm).mp (hadj_in b₀' (by simp))
            simpa [p', b] using h1
          have hpcG : G.Adj p c := by
            have h1 := (hG'_adj_nonx p' c₀' hp'_not.1 hxc'.symm).mp (hadj_in c₀' (by simp))
            simpa [p', c] using h1
          have hpxyG : G.Adj x p ∨ G.Adj y p := by
            have h1 := (hG'_adj_x p' hp'_not.1).mp (hadj_in xIdx (by simp)).symm
            simpa [p'] using h1
          exact ⟨hpbG, hpcG, hpxyG⟩
        have hP_indep : ∀ p ∈ P, ∀ q ∈ P, ¬ G.Adj p q := by
          intro p hp q hq hpq
          simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp hq
          let p' := ec.symm ⟨p, hp.2.1⟩
          let q' := ec.symm ⟨q, hq.2.1⟩
          have hp'_not : p' ∉ ({a', b', c'} : Finset (Fin (n - 1))) := by
            rw [hSeq']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hp.1 (by have := congrArg (fun r => (ec r).val) h; simpa [p', xIdx] using this),
              fun h => hp.2.2.1 (by have := congrArg (fun r => (ec r).val) h; simpa [p', b] using this),
              fun h => hp.2.2.2 (by have := congrArg (fun r => (ec r).val) h; simpa [p', c] using this)⟩
          have hq'_not : q' ∉ ({a', b', c'} : Finset (Fin (n - 1))) := by
            rw [hSeq']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hq.1 (by have := congrArg (fun r => (ec r).val) h; simpa [q', xIdx] using this),
              fun h => hq.2.2.1 (by have := congrArg (fun r => (ec r).val) h; simpa [q', b] using this),
              fun h => hq.2.2.2 (by have := congrArg (fun r => (ec r).val) h; simpa [q', c] using this)⟩
          have hp'x : p' ≠ xIdx := fun h => hp'_not (by rw [hSeq']; simp [h])
          have hq'x : q' ≠ xIdx := fun h => hq'_not (by rw [hSeq']; simp [h])
          have hadj' : G'.Adj p' q' := (hG'_adj_nonx p' q' hp'x hq'x).mpr (by simpa [p', q'] using hpq)
          rcases hcov' p' q' hadj' with h1 | h2
          · exact hp'_not h1
          · exact hq'_not h2
        -- If `y` has no neighbor in `P`, then `{x, b, c}` is a 3-vertex cover of `G`!
        by_cases hyP : ∀ p ∈ P, ¬ G.Adj y p
        · left
          refine ⟨x, b, c, hxb_ne, hxc_ne, hbc_ne, fun u v huv => ?_⟩
          by_contra hnot; push Not at hnot
          have hu : u = y ∨ u ∈ P := by
            by_cases huy : u = y
            · exact Or.inl huy
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
                exact ⟨hnot.1.1, huy, hnot.1.2.1, hnot.1.2.2⟩⟩)
          have hv : v = y ∨ v ∈ P := by
            by_cases hvy : v = y
            · exact Or.inl hvy
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
                exact ⟨hnot.2.1, hvy, hnot.2.2.1, hnot.2.2.2⟩⟩)
          rcases hu with rfl | huP <;> rcases hv with rfl | hvP
          · exact G.loopless.irrefl _ huv
          · exact hyP v hvP huv
          · exact hyP u huP huv.symm
          · exact hP_indep u huP v hvP huv
        -- If `x` has no neighbor in `P`, then `{y, b, c}` is a 3-vertex cover of `G`!
        by_cases hxP : ∀ p ∈ P, ¬ G.Adj x p
        · left
          refine ⟨y, b, c, hyb_ne, hyc_ne, hbc_ne, fun u v huv => ?_⟩
          by_contra hnot; push Not at hnot
          have hu : u = x ∨ u ∈ P := by
            by_cases hux : u = x
            · exact Or.inl hux
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
                exact ⟨hux, hnot.1.1, hnot.1.2.1, hnot.1.2.2⟩⟩)
          have hv : v = x ∨ v ∈ P := by
            by_cases hvx : v = x
            · exact Or.inl hvx
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
                exact ⟨hvx, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩⟩)
          rcases hu with rfl | huP <;> rcases hv with rfl | hvP
          · exact G.loopless.irrefl _ huv
          · exact hxP v hvP huv
          · exact hxP u huP huv.symm
          · exact hP_indep u huP v hvP huv
        -- Otherwise BOTH `x` and `y` have neighbors in `P`; since `P.card ≥ 2`, find DISTINCT `p₁, p₂ ∈ P`!
        push Not at hyP hxP
        rcases hxP with ⟨p₁₀, hp₁₀P, hxp₁₀⟩
        rcases hyP with ⟨p₂₀, hp₂₀P, hyp₂₀⟩
        have hex_pair : ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧ G.Adj x p₁ ∧ G.Adj y p₂ := by
          by_cases hne12 : p₁₀ ≠ p₂₀
          · exact ⟨p₁₀, hp₁₀P, p₂₀, hp₂₀P, hne12, hxp₁₀, hyp₂₀⟩
          · have heq12 : p₁₀ = p₂₀ := not_ne_iff.mp hne12
            subst heq12
            have hrem : (P.erase p₁₀).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp₁₀P, hP_card]; omega)
            rcases hrem with ⟨p', hp'⟩
            rcases Finset.mem_erase.mp hp' with ⟨hp'ne, hp'P⟩
            rcases (hP_props p' hp'P).2.2 with hxp' | hyp'
            · exact ⟨p', hp'P, p₁₀, hp₁₀P, hp'ne, hxp', hyp₂₀⟩
            · exact ⟨p₁₀, hp₁₀P, p', hp'P, hp'ne.symm, hxp₁₀, hyp'⟩
        rcases hex_pair with ⟨p₁, hp₁P, p₂, hp₂P, hp₁₂_ne, hxp₁, hyp₂⟩
        have hnot1 : p₁ ≠ x ∧ p₁ ≠ y ∧ p₁ ≠ b ∧ p₁ ≠ c := by
          simpa [P] using hp₁P
        have hnot2 : p₂ ≠ x ∧ p₂ ≠ y ∧ p₂ ≠ b ∧ p₂ ≠ c := by
          simpa [P] using hp₂P
        -- Split on `n = 6` vs `n ≥ 7`!
        by_cases hn6eq : n = 6
        · -- `n = 6`: finite 128-mask `decide` verification!
          have hnd6 : [x, y, b, c, p₁, p₂].Nodup := by
            simp [hxy_ne, hxb_ne, hxc_ne, hyb_ne, hyc_ne, hbc_ne,
              hnot1.1.symm, hnot1.2.1.symm, hnot1.2.2.1.symm, hnot1.2.2.2.symm,
              hnot2.1.symm, hnot2.2.1.symm, hnot2.2.2.1.symm, hnot2.2.2.2.symm, hp₁₂_ne]
          let e6 : Fin 6 ≃ Fin n := equivFin6OfNodup hn6eq x y b c p₁ p₂ hnd6
          let b0 := decide (G.Adj x b)
          let b1 := decide (G.Adj x c)
          let b2 := decide (G.Adj y b)
          let b3 := decide (G.Adj y c)
          let b4 := decide (G.Adj b c)
          let b5 := decide (G.Adj x p₂)
          let b6 := decide (G.Adj y p₁)
          let m : Nat :=
            b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
            16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat
          have hbt := bit_test_7 b0 b1 b2 b3 b4 b5 b6
          have hm_lt : m < 128 := hbt.2.2.2.2.2.2.2.1
          have hadj_m : ∀ i j : Fin 6, adjMaskB2 m i j = true ↔ G.Adj (e6 i) (e6 j) := by
            have h1 := hP_props p₁ hp₁P
            have h2 := hP_props p₂ hp₂P
            have h12no := hP_indep p₁ hp₁P p₂ hp₂P
            have hb0 : m % 2 = 1 ↔ G.Adj x b := by simpa [b0] using congrArg (· = true) hbt.1
            have hb1 : (m >>> 1) % 2 = 1 ↔ G.Adj x c := by simpa [b1] using congrArg (· = true) hbt.2.1
            have hb2 : (m >>> 2) % 2 = 1 ↔ G.Adj y b := by simpa [b2] using congrArg (· = true) hbt.2.2.1
            have hb3 : (m >>> 3) % 2 = 1 ↔ G.Adj y c := by simpa [b3] using congrArg (· = true) hbt.2.2.2.1
            have hb4 : (m >>> 4) % 2 = 1 ↔ G.Adj b c := by simpa [b4] using congrArg (· = true) hbt.2.2.2.2.1
            have hb5 : (m >>> 5) % 2 = 1 ↔ G.Adj x p₂ := by simpa [b5] using congrArg (· = true) hbt.2.2.2.2.2.1
            have hb6 : (m >>> 6) % 2 = 1 ↔ G.Adj y p₁ := by simpa [b6] using congrArg (· = true) hbt.2.2.2.2.2.2.1
            intro i j
            fin_cases i <;> fin_cases j <;> simp [adjMaskB2, edgeInList, e6, equivFin6OfNodup]
            all_goals try exact hxy
            all_goals try exact hxy.symm
            all_goals try exact hxp₁
            all_goals try exact hxp₁.symm
            all_goals try exact hyp₂
            all_goals try exact hyp₂.symm
            all_goals try exact h1.1
            all_goals try exact h1.1.symm
            all_goals try exact h1.2.1
            all_goals try exact h1.2.1.symm
            all_goals try exact h2.1
            all_goals try exact h2.1.symm
            all_goals try exact h2.2.1
            all_goals try exact h2.2.1.symm
            all_goals try exact h12no
            all_goals try exact fun h => h12no h.symm
            all_goals first
              | exact hb0 | exact hb0.trans (G.adj_comm _ _)
              | exact hb1 | exact hb1.trans (G.adj_comm _ _)
              | exact hb2 | exact hb2.trans (G.adj_comm _ _)
              | exact hb3 | exact hb3.trans (G.adj_comm _ _)
              | exact hb4 | exact hb4.trans (G.adj_comm _ _)
              | exact hb5 | exact hb5.trans (G.adj_comm _ _)
              | exact hb6 | exact hb6.trans (G.adj_comm _ _)
          have hcross : (m &&& 15) ≠ 0 := by
            intro h0
            have hnone : ¬ G.Adj x b ∧ ¬ G.Adj x c ∧ ¬ G.Adj y b ∧ ¬ G.Adj y c := by
              have hz : (m &&& 15 == 0) = true := beq_iff_eq.mpr h0
              rw [hbt.2.2.2.2.2.2.2.2] at hz
              simp only [Bool.and_eq_true, Bool.not_eq_true', b0, b1, b2, b3,
                decide_eq_false_iff_not] at hz
              exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩
            have hS2 : ({p₁, p₂} : Finset (Fin n)).card < 3 := by
              rw [Finset.card_pair hp₁₂_ne]; omega
            obtain ⟨w, hw⟩ := h3.2 {p₁, p₂} hS2 x b
              (by simp [hnot1.1.symm, hnot2.1.symm]) (by simp [hnot1.2.2.1.symm, hnot2.2.2.1.symm])
            have hstay : ∀ {u v : Fin n} (q : G.Walk u v), (u = x ∨ u = y) →
                (∀ r ∈ q.support, r ∉ ({p₁, p₂} : Finset (Fin n))) → (v = x ∨ v = y) := by
              intro u v q
              induction q with
              | nil => intro hu _; exact hu
              | @cons u v w' hadj q' ih =>
                intro hu hq
                have hv_not : v ∉ ({p₁, p₂} : Finset (Fin n)) := hq v (by simp [SimpleGraph.Walk.support_cons])
                have hv_eq : v = e6 (e6.symm v) := by simp
                have hv_cases : v = x ∨ v = y ∨ v = b ∨ v = c ∨ v = p₁ ∨ v = p₂ := by
                  rw [hv_eq]
                  generalize e6.symm v = k
                  fin_cases k <;> simp [e6, equivFin6OfNodup]
                have hvxy : v = x ∨ v = y := by
                  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · rcases hu with rfl | rfl
                    · exact absurd hadj hnone.1
                    · exact absurd hadj hnone.2.2.1
                  · rcases hu with rfl | rfl
                    · exact absurd hadj hnone.2.1
                    · exact absurd hadj hnone.2.2.2
                  · exact absurd (by simp) hv_not
                  · exact absurd (by simp) hv_not
                exact ih hvxy (fun r hr => hq r (by simp [SimpleGraph.Walk.support_cons, hr]))
            rcases hstay w (Or.inl rfl) hw with h | h
            · exact hxb_ne h.symm
            · exact hyb_ne h.symm
          have hdeg3 : minDeg3Bool (adjMaskB2 m) = true := minDeg3Bool_of_is3Conn h3 e6 _ hadj_m
          have hchk := List.all_eq_true.mp all_checkMaskB2 m (List.mem_range.mpr hm_lt)
          simp only [checkMaskB2, hdeg3, Bool.not_true, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hchk
          rcases hchk with ((((((hz | ⟨p, _, hp⟩) | ⟨p, _, hp⟩) | hvc1) | hvc2) | hiso1) | hiso2)
          · exact absurd hz hcross
          · exact absurd (hasMinor_prismPlus_of_subEmb e6 _ hadj_m hp) hPP
          · exact absurd (hasMinor_w5_of_subEmb e6 _ hadj_m hp) hW5
          · exact Or.inl (has3VC_of_bool e6 _ hadj_m hvc1)
          · exact Or.inl (has3VC_of_bool e6 _ hadj_m hvc2)
          · exact Or.inr (isPrism_of_bool e6 _ hadj_m hiso1)
          · exact Or.inr (isPrism_of_bool e6 _ hadj_m hiso2)
        · -- `n ≥ 7`: `P` has a third vertex `p₃`, giving `Prism⁺` in every subcase!
          have hP3 : (P \ {p₁, p₂}).Nonempty := by
            refine Finset.card_pos.mp ?_
            have hsub : ({p₁, p₂} : Finset (Fin n)) ⊆ P := by
              intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl <;> assumption
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hP_card, Finset.card_pair hp₁₂_ne]; omega
          rcases hP3 with ⟨p₃, hp₃_mem⟩
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp₃_mem
          rcases hp₃_mem with ⟨hp₃P, hp₃₁, hp₃₂⟩
          -- Symmetric helper: given `X ∼ Y`, `P₁, P₂, P₃ ∈ P` distinct with `X ∼ P₁`, `X ∼ P₃`, `Y ∼ P₂`,
          -- derive `HasMinor G PrismPlusGraph`!
          have hB2_ge7 : ∀ (X Y P₁ P₂ P₃ : Fin n),
              G.Adj X Y → (X = x ∧ Y = y ∨ X = y ∧ Y = x) →
              P₁ ∈ P → P₂ ∈ P → P₃ ∈ P →
              P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
              G.Adj X P₁ → G.Adj X P₃ → G.Adj Y P₂ →
              HasMinor G PrismPlusGraph := by
            intro X Y P₁ P₂ P₃ hXY hXY_eq hP₁ hP₂ hP₃ h12 h13 h23 hXP₁ hXP₃ hYP₂
            have hXY_ne : X ≠ Y := G.ne_of_adj hXY
            have hXb : X ≠ b ∧ X ≠ c ∧ Y ≠ b ∧ Y ≠ c := by
              rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hxb_ne, hxc_ne, hyb_ne, hyc_ne⟩
              · exact ⟨hyb_ne, hyc_ne, hxb_ne, hxc_ne⟩
            have hP_ne_XYbc : ∀ q ∈ P, q ≠ X ∧ q ≠ Y ∧ q ≠ b ∧ q ≠ c := by
              intro q hq
              simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, not_or] at hq
              rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hq
              · exact ⟨hq.2.1, hq.1, hq.2.2.1, hq.2.2.2⟩
            have hq1 := hP_ne_XYbc P₁ hP₁
            have hq2 := hP_ne_XYbc P₂ hP₂
            have hq3 := hP_ne_XYbc P₃ hP₃
            have hpr1 := hP_props P₁ hP₁
            have hpr2 := hP_props P₂ hP₂
            have hpr3 := hP_props P₃ hP₃
            -- `deg_G(Y) ≥ 3`, so `Y` has a neighbor `w ∉ {X, P₂}`!
            have hdegY := degree_ge_of_isKConnected h3 Y
            have hw_ex : ∃ w : Fin n, G.Adj Y w ∧ w ≠ X ∧ w ≠ P₂ := by
              by_contra hno; push Not at hno
              have hsub : Finset.univ.filter (fun w => G.Adj Y w) ⊆ {X, P₂} := by
                intro w hw
                have hadj := (Finset.mem_filter.mp hw).2
                by_cases hwX : w = X
                · simp [hwX]
                · simp [hno w hadj hwX]
              have hle : (Finset.univ.filter (fun w => G.Adj Y w)).card ≤ 2 :=
                le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
              omega
            rcases hw_ex with ⟨w, hYw, hwX, hwP₂⟩
            have hwY : w ≠ Y := (G.ne_of_adj hYw).symm
            by_cases hwb : w = b
            · subst hwb
              exact hasMinor_prismPlus_7 X P₃ P₁ c Y b P₂
                (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                      not_false_eq_true, List.nodup_nil, and_true]
                    exact ⟨⟨hq3.1.symm, hq1.1.symm, hXb.2.1, hXY_ne, hXb.1, hq2.1.symm⟩,
                      ⟨h13.symm, hq3.2.2.2, hq3.2.1, hq3.2.2.1, h23.symm⟩,
                      ⟨hq1.2.2.2, hq1.2.1, hq1.2.2.1, h12⟩,
                      ⟨hXb.2.2.2.symm, hbc_ne.symm, hq2.2.2.2.symm⟩,
                      ⟨hXb.2.2.1, hq2.2.1.symm⟩, hq2.2.2.1.symm⟩)
                hXP₃ (Or.inl hXP₁) hpr1.2.1 (Or.inr hpr3.2.1)
                hYw hpr2.1.symm hYP₂ (Or.inl hXY) hpr1.1 hpr2.2.1.symm (Or.inr hpr3.1)
            by_cases hwc : w = c
            · subst hwc
              exact hasMinor_prismPlus_7 X P₃ P₁ b Y c P₂
                (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                      not_false_eq_true, List.nodup_nil, and_true]
                    exact ⟨⟨hq3.1.symm, hq1.1.symm, hXb.1, hXY_ne, hXb.2.1, hq2.1.symm⟩,
                      ⟨h13.symm, hq3.2.2.1, hq3.2.1, hq3.2.2.2, h23.symm⟩,
                      ⟨hq1.2.2.1, hq1.2.1, hq1.2.2.2, h12⟩,
                      ⟨hXb.2.2.1.symm, hbc_ne, hq2.2.2.1.symm⟩,
                      ⟨hXb.2.2.2, hq2.2.1.symm⟩, hq2.2.2.2.symm⟩)
                hXP₃ (Or.inl hXP₁) hpr1.1 (Or.inr hpr3.1)
                hYw hpr2.2.1.symm hYP₂ (Or.inl hXY) hpr1.2.1 hpr2.1.symm (Or.inr hpr3.2.1)
            by_cases hwP₁ : w = P₁
            · subst hwP₁
              exact hasMinor_prismPlus_7 b P₂ c P₃ Y w X
                (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                      not_false_eq_true, List.nodup_nil, and_true]
                    exact ⟨⟨hq2.2.2.1.symm, hbc_ne, hq3.2.2.1.symm, hXb.2.2.1.symm, hq1.2.2.1.symm, hXb.1.symm⟩,
                      ⟨hq2.2.2.2, h23, hq2.2.1, h12.symm, hq2.1⟩,
                      ⟨hq3.2.2.2.symm, hXb.2.2.2.symm, hq1.2.2.2.symm, hXb.2.1.symm⟩,
                      ⟨hq3.2.1, h13.symm, hq3.1⟩,
                      ⟨hq1.2.1.symm, hXY_ne.symm⟩, hq1.1⟩)
                hpr2.1.symm (Or.inr hpr2.2.1) hpr3.2.1.symm (Or.inl hpr3.1.symm)
                hYw hXP₁.symm hXY.symm (Or.inr hYP₂.symm) hpr1.2.1.symm hXP₃.symm (Or.inl hpr1.1.symm)
            by_cases hwP₃ : w = P₃
            · subst hwP₃
              exact hasMinor_prismPlus_7 b P₂ c P₁ Y w X
                (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                      not_false_eq_true, List.nodup_nil, and_true]
                    exact ⟨⟨hq2.2.2.1.symm, hbc_ne, hq1.2.2.1.symm, hXb.2.2.1.symm, hq3.2.2.1.symm, hXb.1.symm⟩,
                      ⟨hq2.2.2.2, h12.symm, hq2.2.1, h23, hq2.1⟩,
                      ⟨hq1.2.2.2.symm, hXb.2.2.2.symm, hq3.2.2.2.symm, hXb.2.1.symm⟩,
                      ⟨hq1.2.1, h13, hq1.1⟩,
                      ⟨hq3.2.1.symm, hXY_ne.symm⟩, hq3.1⟩)
                hpr2.1.symm (Or.inr hpr2.2.1) hpr1.2.1.symm (Or.inl hpr1.1.symm)
                hYw hXP₃.symm hXY.symm (Or.inr hYP₂.symm) hpr3.2.1.symm hXP₁.symm (Or.inl hpr3.1.symm)
            -- Otherwise `w ∈ P \ {P₁, P₂, P₃}`: use 8-vertex witness `({X,P₃},{P₁},{b},{Y,w},{c},{P₂})`!
            have hwP : w ∈ P := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              rcases hXY_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hwX, hwY, hwb, hwc⟩
              · exact ⟨hwY, hwX, hwb, hwc⟩
            have hprw := hP_props w hwP
            exact hasMinor_prismPlus_8 X P₃ P₁ b Y w c P₂
              (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    not_false_eq_true, List.nodup_nil, and_true]
                  exact ⟨⟨hq3.1.symm, hq1.1.symm, hXb.1, hXY_ne, Ne.symm hwX, hXb.2.1, hq2.1.symm⟩,
                    ⟨h13.symm, hq3.2.2.1, hq3.2.1, Ne.symm hwP₃, hq3.2.2.2, h23.symm⟩,
                    ⟨hq1.2.2.1, hq1.2.1, Ne.symm hwP₁, hq1.2.2.2, h12⟩,
                    ⟨hXb.2.2.1.symm, Ne.symm hwb, hbc_ne, hq2.2.2.1.symm⟩,
                    ⟨Ne.symm hwY, hXb.2.2.2, hq2.2.1.symm⟩,
                    ⟨hwc, hwP₂⟩, hq2.2.2.2.symm⟩)
              hXP₃ hYw (Or.inl hXP₁) hpr1.1 (Or.inr hpr3.1)
              (Or.inr hprw.2.1) hpr2.2.1.symm (Or.inl hYP₂) (Or.inl hXY)
              hpr1.2.1 hpr2.1.symm (Or.inr hpr3.2.1)
          rcases (hP_props p₃ hp₃P).2.2 with hxp₃ | hyp₃
          · exact absurd (hB2_ge7 x y p₁ p₂ p₃ hxy (Or.inl ⟨rfl, rfl⟩)
              hp₁P hp₂P hp₃P hp₁₂_ne (Ne.symm hp₃₁) (Ne.symm hp₃₂) hxp₁ hxp₃ hyp₂) hPP
          · exact absurd (hB2_ge7 y x p₂ p₁ p₃ hxy.symm (Or.inr ⟨rfl, rfl⟩)
              hp₂P hp₁P hp₃P hp₁₂_ne.symm (Ne.symm hp₃₂) (Ne.symm hp₃₁) hyp₂ hyp₃ hxp₁) hPP
      · -- -------------------------------------------------------------------
        -- SUBCASE B1: `xIdx ∉ {a', b', c'}`
        -- -------------------------------------------------------------------
        push Not at hx_in_S
        rcases hx_in_S with ⟨hxa', hxb', hxc'⟩
        let a : Fin n := (ec a').val
        let b : Fin n := (ec b').val
        let c : Fin n := (ec c').val
        have hxa_ne : x ≠ a := fun h => hxa' (ec.injective (Subtype.ext (by simpa [xIdx, a] using h)))
        have hxb_ne : x ≠ b := fun h => hxb' (ec.injective (Subtype.ext (by simpa [xIdx, b] using h)))
        have hxc_ne : x ≠ c := fun h => hxc' (ec.injective (Subtype.ext (by simpa [xIdx, c] using h)))
        have hya_ne : y ≠ a := (ec a').property.symm
        have hyb_ne : y ≠ b := (ec b').property.symm
        have hyc_ne : y ≠ c := (ec c').property.symm
        have hab_ne : a ≠ b := fun h => hab' (ec.injective (Subtype.ext h))
        have hac_ne : a ≠ c := fun h => hac' (ec.injective (Subtype.ext h))
        have hbc_ne : b ≠ c := fun h => hbc' (ec.injective (Subtype.ext h))
        -- Every `w ∉ {x, y, a, b, c}` has NO edge to `x` or `y`, and IS adj to `a, b, c`!
        let P : Finset (Fin n) := Finset.univ \ {x, y, a, b, c}
        have hP_card : P.card = n - 5 := by
          have h5 : ({x, y, a, b, c} : Finset (Fin n)).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxa_ne, hxb_ne, hxc_ne]),
                Finset.card_insert_of_notMem (by simp [hya_ne, hyb_ne, hyc_ne]),
                Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]),
                Finset.card_pair hbc_ne]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h5]
        have hP_props : ∀ p ∈ P, ¬ G.Adj x p ∧ ¬ G.Adj y p ∧ G.Adj p a ∧ G.Adj p b ∧ G.Adj p c := by
          intro p hp
          simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp
          rcases hp with ⟨hpx, hpy, hpa, hpb, hpc⟩
          let p' := ec.symm ⟨p, hpy⟩
          have hp'_x : p' ≠ xIdx := fun h => hpx (by have := congrArg (fun r => (ec r).val) h; simpa [p', xIdx] using this)
          have hp'_a : p' ≠ a' := fun h => hpa (by have := congrArg (fun r => (ec r).val) h; simpa [p', a] using this)
          have hp'_b : p' ≠ b' := fun h => hpb (by have := congrArg (fun r => (ec r).val) h; simpa [p', b] using this)
          have hp'_c : p' ≠ c' := fun h => hpc (by have := congrArg (fun r => (ec r).val) h; simpa [p', c] using this)
          have hno_xp' : ¬ G'.Adj xIdx p' := fun h => by
            rcases hcov' xIdx p' h with h1 | h2
            · simp [hxa', hxb', hxc'] at h1
            · simp [hp'_a, hp'_b, hp'_c] at h2
          have hno_xy : ¬ (G.Adj x p ∨ G.Adj y p) := fun h =>
            hno_xp' ((hG'_adj_x p' hp'_x).mpr (by simpa [p'] using h))
          have hall' := hp'_all p' hp'_a hp'_b hp'_c
          exact ⟨fun h => hno_xy (Or.inl h), fun h => hno_xy (Or.inr h),
            by simpa [p', a] using (hG'_adj_nonx p' a' hp'_x hxa'.symm).mp hall'.1,
            by simpa [p', b] using (hG'_adj_nonx p' b' hp'_x hxb'.symm).mp hall'.2.1,
            by simpa [p', c] using (hG'_adj_nonx p' c' hp'_x hxc'.symm).mp hall'.2.2⟩
        -- Since `xIdx` is adj to `a', b', c'` in `G'`, and `deg_G(x), deg_G(y) ≥ 3` with `N(x), N(y) ⊆ {x,y,a,b,c}`,
        -- we can permute `{a, b, c}` to `(a₁, b₁, c₁)` with `x ∼ a₁, y ∼ a₁, x ∼ b₁, y ∼ c₁`!
        have hx_all := hp'_all xIdx hxa' hxb' hxc'
        have ha_cov : G.Adj x a ∨ G.Adj y a := (hG'_adj_x a' hxa'.symm).mp hx_all.1
        have hb_cov : G.Adj x b ∨ G.Adj y b := (hG'_adj_x b' hxb'.symm).mp hx_all.2.1
        have hc_cov : G.Adj x c ∨ G.Adj y c := (hG'_adj_x c' hxc'.symm).mp hx_all.2.2
        have hnx_ge2 : 2 ≤ (({a, b, c} : Finset (Fin n)).filter (fun u => G.Adj x u)).card := by
          have hdeg := degree_ge_of_isKConnected h3 x
          have hsub : Finset.univ.filter (fun u => G.Adj x u) ⊆
              insert y (({a, b, c} : Finset (Fin n)).filter (fun u => G.Adj x u)) := by
            intro u hu
            have hxu := (Finset.mem_filter.mp hu).2
            by_cases huy : u = y
            · simp [huy]
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_filter.mpr ⟨?_, hxu⟩
              by_contra huS
              have huP : u ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huS ⊢
                exact ⟨(G.ne_of_adj hxu).symm, huy, huS⟩⟩
              exact (hP_props u huP).1 hxu
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          omega
        have hny_ge2 : 2 ≤ (({a, b, c} : Finset (Fin n)).filter (fun u => G.Adj y u)).card := by
          have hdeg := degree_ge_of_isKConnected h3 y
          have hsub : Finset.univ.filter (fun u => G.Adj y u) ⊆
              insert x (({a, b, c} : Finset (Fin n)).filter (fun u => G.Adj y u)) := by
            intro u hu
            have hyu := (Finset.mem_filter.mp hu).2
            by_cases hux : u = x
            · simp [hux]
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_filter.mpr ⟨?_, hyu⟩
              by_contra huS
              have huP : u ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huS ⊢
                exact ⟨hux, (G.ne_of_adj hyu).symm, huS⟩⟩
              exact (hP_props u huP).2.1 hyu
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          omega
        -- Permute `{a, b, c}` into `(a₁, b₁, c₁)` with `x ∼ a₁, y ∼ a₁, x ∼ b₁, y ∼ c₁`!
        have hex_perm : ∃ a₁ b₁ c₁ : Fin n,
            ({a₁, b₁, c₁} : Finset (Fin n)) = {a, b, c} ∧
            a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁ ∧
            G.Adj x a₁ ∧ G.Adj y a₁ ∧ G.Adj x b₁ ∧ G.Adj y c₁ := by
          have hcx := card_filter_triple hab_ne hac_ne hbc_ne (fun u => G.Adj x u)
          have hcy := card_filter_triple hab_ne hac_ne hbc_ne (fun u => G.Adj y u)
          have hnx' : 2 ≤ (decide (G.Adj x a)).toNat + (decide (G.Adj x b)).toNat + (decide (G.Adj x c)).toNat := by
            rw [← hcx]; convert hnx_ge2
          have hny' : 2 ≤ (decide (G.Adj y a)).toNat + (decide (G.Adj y b)).toNat + (decide (G.Adj y c)).toNat := by
            rw [← hcy]; convert hny_ge2
          have hcov := cover_triple_B1
            (decide (G.Adj x a)) (decide (G.Adj x b)) (decide (G.Adj x c))
            (decide (G.Adj y a)) (decide (G.Adj y b)) (decide (G.Adj y c))
            (by simpa [Bool.or_eq_true] using ha_cov)
            (by simpa [Bool.or_eq_true] using hb_cov)
            (by simpa [Bool.or_eq_true] using hc_cov)
            hnx' hny'
          simp only [decide_eq_true_eq] at hcov
          rcases hcov with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · exact ⟨a, b, c, rfl, hab_ne, hac_ne, hbc_ne, h1, h2, h3, h4⟩
          · exact ⟨a, c, b, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hac_ne, hab_ne, hbc_ne.symm, h1, h2, h3, h4⟩
          · exact ⟨b, a, c, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hab_ne.symm, hbc_ne, hac_ne, h1, h2, h3, h4⟩
          · exact ⟨b, c, a, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hbc_ne, hab_ne.symm, hac_ne.symm, h1, h2, h3, h4⟩
          · exact ⟨c, a, b, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hac_ne.symm, hbc_ne.symm, hab_ne, h1, h2, h3, h4⟩
          · exact ⟨c, b, a, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩, hbc_ne.symm, hac_ne.symm, hab_ne.symm, h1, h2, h3, h4⟩
        rcases hex_perm with ⟨a₁, b₁, c₁, hEq_abc, hab₁, hac₁, hbc₁, hxa₁, hya₁, hxb₁, hyc₁⟩
        have hmem_abc : ∀ q, q ∈ ({a₁, b₁, c₁} : Finset (Fin n)) → q ≠ x ∧ q ≠ y := by
          intro q hq
          rw [hEq_abc] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨hxa_ne.symm, hya_ne.symm⟩
          · exact ⟨hxb_ne.symm, hyb_ne.symm⟩
          · exact ⟨hxc_ne.symm, hyc_ne.symm⟩
        have ha₁_xy := hmem_abc a₁ (by simp)
        have hb₁_xy := hmem_abc b₁ (by simp)
        have hc₁_xy := hmem_abc c₁ (by simp)
        have hP_abc : ∀ p ∈ P, ¬ G.Adj x p ∧ ¬ G.Adj y p ∧ G.Adj p a₁ ∧ G.Adj p b₁ ∧ G.Adj p c₁ := by
          intro p hp
          have hpr := hP_props p hp
          have hadj : ∀ q ∈ ({a₁, b₁, c₁} : Finset (Fin n)), G.Adj p q := by
            intro q hq; rw [hEq_abc] at hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · exact hpr.2.2.1
            · exact hpr.2.2.2.1
            · exact hpr.2.2.2.2
          exact ⟨hpr.1, hpr.2.1, hadj a₁ (by simp), hadj b₁ (by simp), hadj c₁ (by simp)⟩
        have hP_ne1 : ∀ p ∈ P, p ≠ x ∧ p ≠ y ∧ p ≠ a₁ ∧ p ≠ b₁ ∧ p ≠ c₁ := by
          intro p hp
          simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp
          have hnot_in : p ∉ ({a₁, b₁, c₁} : Finset (Fin n)) := by
            rw [hEq_abc]; simp [hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_in
          exact ⟨hp.1, hp.2.1, hnot_in.1, hnot_in.2.1, hnot_in.2.2⟩
        -- Split on `n = 6` vs `n ≥ 7`!
        by_cases hn6eq : n = 6
        · -- `n = 6`: `P` has 1 element `p`, apply 32-mask `decide` verification!
          have hp_ex : P.Nonempty := Finset.card_pos.mp (by omega)
          rcases hp_ex with ⟨p, hpP⟩
          have hp_ne := hP_ne1 p hpP
          have hp_pr := hP_abc p hpP
          have hnd6 : [x, y, a₁, b₁, c₁, p].Nodup := by
            simp [hxy_ne, ha₁_xy.1.symm, ha₁_xy.2.symm, hb₁_xy.1.symm, hb₁_xy.2.symm,
              hc₁_xy.1.symm, hc₁_xy.2.symm, hab₁, hac₁, hbc₁,
              hp_ne.1.symm, hp_ne.2.1.symm, hp_ne.2.2.1.symm, hp_ne.2.2.2.1.symm, hp_ne.2.2.2.2.symm]
          let e6 : Fin 6 ≃ Fin n := equivFin6OfNodup hn6eq x y a₁ b₁ c₁ p hnd6
          let b0 := decide (G.Adj x c₁)
          let b1 := decide (G.Adj y b₁)
          let b2 := decide (G.Adj a₁ b₁)
          let b3 := decide (G.Adj a₁ c₁)
          let b4 := decide (G.Adj b₁ c₁)
          let m : Nat :=
            b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat
          have hbt := bit_test_5 b0 b1 b2 b3 b4
          have hm_lt : m < 32 := hbt.2.2.2.2.2
          have hadj_m : ∀ i j : Fin 6, adjMaskB1 m i j = true ↔ G.Adj (e6 i) (e6 j) := by
            have hb0 : m % 2 = 1 ↔ G.Adj x c₁ := by simpa [b0] using congrArg (· = true) hbt.1
            have hb1 : (m >>> 1) % 2 = 1 ↔ G.Adj y b₁ := by simpa [b1] using congrArg (· = true) hbt.2.1
            have hb2 : (m >>> 2) % 2 = 1 ↔ G.Adj a₁ b₁ := by simpa [b2] using congrArg (· = true) hbt.2.2.1
            have hb3 : (m >>> 3) % 2 = 1 ↔ G.Adj a₁ c₁ := by simpa [b3] using congrArg (· = true) hbt.2.2.2.1
            have hb4 : (m >>> 4) % 2 = 1 ↔ G.Adj b₁ c₁ := by simpa [b4] using congrArg (· = true) hbt.2.2.2.2.1
            intro i j
            fin_cases i <;> fin_cases j <;> simp [adjMaskB1, edgeInList, e6, equivFin6OfNodup]
            all_goals try exact hxy
            all_goals try exact hxy.symm
            all_goals try exact hxa₁
            all_goals try exact hxa₁.symm
            all_goals try exact hya₁
            all_goals try exact hya₁.symm
            all_goals try exact hxb₁
            all_goals try exact hxb₁.symm
            all_goals try exact hyc₁
            all_goals try exact hyc₁.symm
            all_goals try exact hp_pr.2.2.1
            all_goals try exact hp_pr.2.2.1.symm
            all_goals try exact hp_pr.2.2.2.1
            all_goals try exact hp_pr.2.2.2.1.symm
            all_goals try exact hp_pr.2.2.2.2
            all_goals try exact hp_pr.2.2.2.2.symm
            all_goals try exact hp_pr.1
            all_goals try exact fun h => hp_pr.1 h.symm
            all_goals try exact hp_pr.2.1
            all_goals try exact fun h => hp_pr.2.1 h.symm
            all_goals first
              | exact hb0 | exact hb0.trans (G.adj_comm _ _)
              | exact hb1 | exact hb1.trans (G.adj_comm _ _)
              | exact hb2 | exact hb2.trans (G.adj_comm _ _)
              | exact hb3 | exact hb3.trans (G.adj_comm _ _)
              | exact hb4 | exact hb4.trans (G.adj_comm _ _)
          have hdeg3 : minDeg3Bool (adjMaskB1 m) = true := minDeg3Bool_of_is3Conn h3 e6 _ hadj_m
          have hchk := List.all_eq_true.mp all_checkMaskB1 m (List.mem_range.mpr hm_lt)
          simp only [checkMaskB1, hdeg3, Bool.not_true, Bool.false_or, Bool.or_eq_true,
            List.any_eq_true] at hchk
          rcases hchk with (((⟨p, _, hp⟩ | ⟨p, _, hp⟩) | hvc) | hiso)
          · exact absurd (hasMinor_prismPlus_of_subEmb e6 _ hadj_m hp) hPP
          · exact absurd (hasMinor_w5_of_subEmb e6 _ hadj_m hp) hW5
          · exact Or.inl (has3VC_of_bool e6 _ hadj_m hvc)
          · exact Or.inr (isPrism_of_bool e6 _ hadj_m hiso)
        · -- `n ≥ 7`: pick distinct `p₁, p₂ ∈ P` → `Prism⁺` via `({b₁, p₂}, {p₁}, {c₁}, {x}, {a₁}, {y})`!
          have hP2 : 1 < P.card := by omega
          rcases Finset.one_lt_card.mp hP2 with ⟨p₁, hp₁P, p₂, hp₂P, hp₁₂_ne⟩
          have hp₁_ne := hP_ne1 p₁ hp₁P
          have hp₂_ne := hP_ne1 p₂ hp₂P
          have hp₁_pr := hP_abc p₁ hp₁P
          have hp₂_pr := hP_abc p₂ hp₂P
          exact absurd (hasMinor_prismPlus_7 b₁ p₂ p₁ c₁ x a₁ y
            (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  not_false_eq_true, List.nodup_nil, and_true]
                exact ⟨⟨hp₂_ne.2.2.2.1.symm, hp₁_ne.2.2.2.1.symm, hbc₁, hb₁_xy.1, hab₁.symm, hb₁_xy.2⟩,
                  ⟨hp₁₂_ne.symm, hp₂_ne.2.2.2.2, hp₂_ne.1, hp₂_ne.2.2.1, hp₂_ne.2.1⟩,
                  ⟨hp₁_ne.2.2.2.2, hp₁_ne.1, hp₁_ne.2.2.1, hp₁_ne.2.1⟩,
                  ⟨hc₁_xy.1, hac₁.symm, hc₁_xy.2⟩,
                  ⟨ha₁_xy.1.symm, hxy_ne⟩, ha₁_xy.2⟩)
            hp₂_pr.2.2.2.1.symm (Or.inl hp₁_pr.2.2.2.1.symm) hp₁_pr.2.2.2.2 (Or.inr hp₂_pr.2.2.2.2)
            hxa₁ hya₁.symm hxy (Or.inl hxb₁.symm) hp₁_pr.2.2.1 hyc₁.symm (Or.inr hp₂_pr.2.2.1)) hPP
    -- =======================================================================
    -- BRANCH A: `G' ≅ PrismGraph` (`n = 7`) — ALWAYS yields `Prism⁺` minor!
    -- =======================================================================
    · rcases hPrism' with ⟨e₀, he₀⟩
      let e : Fin (n - 1) ≃ Fin 6 := e₀.trans (prismToZero (e₀ xIdx))
      have he_adj : ∀ u v : Fin (n - 1), G'.Adj u v ↔ PrismGraph.Adj (e u) (e v) := by
        intro u v; rw [he₀ u v]; exact (prismToZero_adj (e₀ xIdx) (e₀ u) (e₀ v)).symm
      have he_xIdx : e xIdx = 0 := prismToZero_apply_self (e₀ xIdx)
      let v : Fin 6 → Fin n := fun k => (ec (e.symm k)).val
      have hv_ne_x : ∀ k : Fin 6, k ≠ 0 → v k ≠ x := by
        intro k hk hEq
        have h1 : e.symm k = xIdx := ec.injective (Subtype.ext (by simpa [v, xIdx] using hEq))
        exact hk (by rw [← he_xIdx, ← h1, Equiv.apply_symm_apply])
      have hv_ne_y : ∀ k : Fin 6, v k ≠ y := fun k => (ec (e.symm k)).property
      have hv_inj : Function.Injective v := fun i j hEq =>
        e.symm.injective (ec.injective (Subtype.ext hEq))
      have hv_adj : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (G.Adj (v i) (v j) ↔ PrismGraph.Adj i j) := by
        intro i j hi hj
        have hi' : e.symm i ≠ xIdx := fun h => hi (by rw [← he_xIdx, ← h, Equiv.apply_symm_apply])
        have hj' : e.symm j ≠ xIdx := fun h => hj (by rw [← he_xIdx, ← h, Equiv.apply_symm_apply])
        rw [← hG'_adj_nonx (e.symm i) (e.symm j) hi' hj', he_adj]
        simp
      have hv_xy : ∀ k : Fin 6, k ≠ 0 → (G.Adj x (v k) ∨ G.Adj y (v k) ↔ PrismGraph.Adj 0 k) := by
        intro k hk
        have hk' : e.symm k ≠ xIdx := fun h => hk (by rw [← he_xIdx, ← h, Equiv.apply_symm_apply])
        rw [← hG'_adj_x (e.symm k) hk', he_adj, he_xIdx]
        simp
      -- Edges inside `{v 1, v 2, v 3, v 4, v 5}`:
      have h12 : G.Adj (v 1) (v 2) := (hv_adj 1 2 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h34 : G.Adj (v 3) (v 4) := (hv_adj 3 4 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h45 : G.Adj (v 4) (v 5) := (hv_adj 4 5 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h35 : G.Adj (v 3) (v 5) := (hv_adj 3 5 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h14 : G.Adj (v 1) (v 4) := (hv_adj 1 4 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h25 : G.Adj (v 2) (v 5) := (hv_adj 2 5 (by decide) (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      -- Neighbors of `{x, y}` lie in `{x, y, v 1, v 2, v 3}` and cover `{v 1, v 2, v 3}`!
      have h1_cov : G.Adj x (v 1) ∨ G.Adj y (v 1) := (hv_xy 1 (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h2_cov : G.Adj x (v 2) ∨ G.Adj y (v 2) := (hv_xy 2 (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h3_cov : G.Adj x (v 3) ∨ G.Adj y (v 3) := (hv_xy 3 (by decide)).mpr (by simp [PrismGraph, PrismAdj])
      have h4_no : ¬ (G.Adj x (v 4) ∨ G.Adj y (v 4)) := fun h => by
        have := (hv_xy 4 (by decide)).mp h; simp [PrismGraph, PrismAdj] at this
      have h5_no : ¬ (G.Adj x (v 5) ∨ G.Adj y (v 5)) := fun h => by
        have := (hv_xy 5 (by decide)).mp h; simp [PrismGraph, PrismAdj] at this
      -- Every vertex `w ∈ Fin n` is in `{x, y, v 1, v 2, v 3, v 4, v 5}`!
      have hcov_all : ∀ w : Fin n, w = x ∨ w = y ∨ w = v 1 ∨ w = v 2 ∨ w = v 3 ∨ w = v 4 ∨ w = v 5 := by
        intro w
        by_cases hwy : w = y
        · exact Or.inr (Or.inl hwy)
        · have hwk : w = v (e (ec.symm ⟨w, hwy⟩)) := by simp [v]
          rw [hwk]
          generalize e (ec.symm ⟨w, hwy⟩) = k
          fin_cases k
          · left
            have : e.symm 0 = xIdx := by rw [← he_xIdx, Equiv.symm_apply_apply]
            simp [v, this, hec_xIdx]
          · right; right; left; rfl
          · right; right; right; left; rfl
          · right; right; right; right; left; rfl
          · right; right; right; right; right; left; rfl
          · right; right; right; right; right; right; rfl
      have hnx_ge2 : 2 ≤ (({v 1, v 2, v 3} : Finset (Fin n)).filter (fun u => G.Adj x u)).card := by
        have hdeg := degree_ge_of_isKConnected h3 x
        have hsub : Finset.univ.filter (fun u => G.Adj x u) ⊆
            insert y (({v 1, v 2, v 3} : Finset (Fin n)).filter (fun u => G.Adj x u)) := by
          intro u hu
          have hxu := (Finset.mem_filter.mp hu).2
          rcases hcov_all u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hxu (G.loopless.irrefl _)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hxu⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hxu⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hxu⟩)
          · exact absurd (Or.inl hxu) h4_no
          · exact absurd (Or.inl hxu) h5_no
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        omega
      have hny_ge2 : 2 ≤ (({v 1, v 2, v 3} : Finset (Fin n)).filter (fun u => G.Adj y u)).card := by
        have hdeg := degree_ge_of_isKConnected h3 y
        have hsub : Finset.univ.filter (fun u => G.Adj y u) ⊆
            insert x (({v 1, v 2, v 3} : Finset (Fin n)).filter (fun u => G.Adj y u)) := by
          intro u hu
          have hyu := (Finset.mem_filter.mp hu).2
          rcases hcov_all u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact absurd hyu (G.loopless.irrefl _)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hyu⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hyu⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hyu⟩)
          · exact absurd (Or.inr hyu) h4_no
          · exact absurd (Or.inr hyu) h5_no
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        omega
      -- Helper for distinctness of any permutation of `[x, y, v 1, v 2, v 3, v 4, v 5]`:
      have hdist_v : ∀ i j : Fin 6, i ≠ j → v i ≠ v j := fun _ _ h => hv_inj.ne h
      -- 6 explicit `Prism⁺` witnesses covering every valid `(nx, ny)` combination!
      have hA_w1 : ∀ (X Y : Fin n), G.Adj X Y → (X = x ∧ Y = y ∨ X = y ∧ Y = x) →
          G.Adj X (v 1) → G.Adj X (v 2) → G.Adj Y (v 1) → G.Adj Y (v 3) → HasMinor G PrismPlusGraph := by
        intro X Y hXY hXYe hX1 hX2 hY1 hY3
        have hne : X ≠ Y ∧ (∀ k : Fin 6, k ≠ 0 → v k ≠ X ∧ v k ≠ Y) := by
          rcases hXYe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxy_ne, fun k hk => ⟨hv_ne_x k hk, hv_ne_y k⟩⟩
          · exact ⟨hxy_ne.symm, fun k hk => ⟨hv_ne_y k, hv_ne_x k hk⟩⟩
        exact hasMinor_prismPlus_7 Y (v 3) (v 4) (v 5) X (v 1) (v 2)
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              exact ⟨⟨(hne.2 3 (by decide)).2.symm, (hne.2 4 (by decide)).2.symm, (hne.2 5 (by decide)).2.symm,
                  hne.1.symm, (hne.2 1 (by decide)).2.symm, (hne.2 2 (by decide)).2.symm⟩,
                ⟨hdist_v 3 4 (by decide), hdist_v 3 5 (by decide), (hne.2 3 (by decide)).1, hdist_v 3 1 (by decide), hdist_v 3 2 (by decide)⟩,
                ⟨hdist_v 4 5 (by decide), (hne.2 4 (by decide)).1, hdist_v 4 1 (by decide), hdist_v 4 2 (by decide)⟩,
                ⟨(hne.2 5 (by decide)).1, hdist_v 5 1 (by decide), hdist_v 5 2 (by decide)⟩,
                ⟨(hne.2 1 (by decide)).1.symm, (hne.2 2 (by decide)).1.symm⟩, hdist_v 1 2 (by decide)⟩)
          hY3 (Or.inr h34) h45 (Or.inr h35) hX1 h12 hX2 (Or.inl hXY.symm) h14.symm h25.symm (Or.inl hY1)
      have hA_w2 : ∀ (X Y : Fin n), G.Adj X Y → (X = x ∧ Y = y ∨ X = y ∧ Y = x) →
          G.Adj X (v 1) → G.Adj X (v 2) → G.Adj Y (v 2) → G.Adj Y (v 3) → HasMinor G PrismPlusGraph := by
        intro X Y hXY hXYe hX1 hX2 hY2 hY3
        have hne : X ≠ Y ∧ (∀ k : Fin 6, k ≠ 0 → v k ≠ X ∧ v k ≠ Y) := by
          rcases hXYe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxy_ne, fun k hk => ⟨hv_ne_x k hk, hv_ne_y k⟩⟩
          · exact ⟨hxy_ne.symm, fun k hk => ⟨hv_ne_y k, hv_ne_x k hk⟩⟩
        exact hasMinor_prismPlus_7 Y (v 3) (v 5) (v 4) X (v 2) (v 1)
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              exact ⟨⟨(hne.2 3 (by decide)).2.symm, (hne.2 5 (by decide)).2.symm, (hne.2 4 (by decide)).2.symm,
                  hne.1.symm, (hne.2 2 (by decide)).2.symm, (hne.2 1 (by decide)).2.symm⟩,
                ⟨hdist_v 3 5 (by decide), hdist_v 3 4 (by decide), (hne.2 3 (by decide)).1, hdist_v 3 2 (by decide), hdist_v 3 1 (by decide)⟩,
                ⟨hdist_v 5 4 (by decide), (hne.2 5 (by decide)).1, hdist_v 5 2 (by decide), hdist_v 5 1 (by decide)⟩,
                ⟨(hne.2 4 (by decide)).1, hdist_v 4 2 (by decide), hdist_v 4 1 (by decide)⟩,
                ⟨(hne.2 2 (by decide)).1.symm, (hne.2 1 (by decide)).1.symm⟩, hdist_v 2 1 (by decide)⟩)
          hY3 (Or.inr h35) h45.symm (Or.inr h34) hX2 h12.symm hX1 (Or.inl hXY.symm) h25.symm h14.symm (Or.inl hY2)
      have hA_w3 : ∀ (X Y : Fin n), G.Adj X Y → (X = x ∧ Y = y ∨ X = y ∧ Y = x) →
          G.Adj X (v 1) → G.Adj X (v 3) → G.Adj Y (v 2) → G.Adj Y (v 3) → HasMinor G PrismPlusGraph := by
        intro X Y hXY hXYe hX1 hX3 hY2 hY3
        have hne : X ≠ Y ∧ (∀ k : Fin 6, k ≠ 0 → v k ≠ X ∧ v k ≠ Y) := by
          rcases hXYe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxy_ne, fun k hk => ⟨hv_ne_x k hk, hv_ne_y k⟩⟩
          · exact ⟨hxy_ne.symm, fun k hk => ⟨hv_ne_y k, hv_ne_x k hk⟩⟩
        exact hasMinor_prismPlus_7 (v 1) (v 4) (v 5) (v 2) X (v 3) Y
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              exact ⟨⟨hdist_v 1 4 (by decide), hdist_v 1 5 (by decide), hdist_v 1 2 (by decide),
                  (hne.2 1 (by decide)).1, hdist_v 1 3 (by decide), (hne.2 1 (by decide)).2⟩,
                ⟨hdist_v 4 5 (by decide), hdist_v 4 2 (by decide), (hne.2 4 (by decide)).1, hdist_v 4 3 (by decide), (hne.2 4 (by decide)).2⟩,
                ⟨hdist_v 5 2 (by decide), (hne.2 5 (by decide)).1, hdist_v 5 3 (by decide), (hne.2 5 (by decide)).2⟩,
                ⟨(hne.2 2 (by decide)).1, hdist_v 2 3 (by decide), (hne.2 2 (by decide)).2⟩,
                ⟨(hne.2 3 (by decide)).1.symm, hne.1⟩, (hne.2 3 (by decide)).2⟩)
          h14 (Or.inr h45) h25.symm (Or.inl h12) hX3 hY3.symm hXY (Or.inl hX1.symm) h35.symm hY2.symm (Or.inr h34.symm)
      -- Case-split on the 6 adjacency predicates `x ∼ v1,v2,v3`, `y ∼ v1,v2,v3`!
      have hv12 : v 1 ≠ v 2 := hdist_v 1 2 (by decide)
      have hv13 : v 1 ≠ v 3 := hdist_v 1 3 (by decide)
      have hv23 : v 2 ≠ v 3 := hdist_v 2 3 (by decide)
      have hcx := card_filter_triple hv12 hv13 hv23 (fun u => G.Adj x u)
      have hcy := card_filter_triple hv12 hv13 hv23 (fun u => G.Adj y u)
      have hnx' : 2 ≤ (decide (G.Adj x (v 1))).toNat + (decide (G.Adj x (v 2))).toNat + (decide (G.Adj x (v 3))).toNat := by
        rw [← hcx]; convert hnx_ge2
      have hny' : 2 ≤ (decide (G.Adj y (v 1))).toNat + (decide (G.Adj y (v 2))).toNat + (decide (G.Adj y (v 3))).toNat := by
        rw [← hcy]; convert hny_ge2
      have hcov := cover_triple_A
        (decide (G.Adj x (v 1))) (decide (G.Adj x (v 2))) (decide (G.Adj x (v 3)))
        (decide (G.Adj y (v 1))) (decide (G.Adj y (v 2))) (decide (G.Adj y (v 3)))
        (by simpa [Bool.or_eq_true] using h1_cov)
        (by simpa [Bool.or_eq_true] using h2_cov)
        (by simpa [Bool.or_eq_true] using h3_cov)
        hnx' hny'
      simp only [decide_eq_true_eq] at hcov
      exfalso
      rcases hcov with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact hPP (hA_w1 x y hxy (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 h4)
      · exact hPP (hA_w2 x y hxy (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 h4)
      · exact hPP (hA_w1 y x hxy.symm (Or.inr ⟨rfl, rfl⟩) h1 h2 h3 h4)
      · exact hPP (hA_w2 y x hxy.symm (Or.inr ⟨rfl, rfl⟩) h1 h2 h3 h4)
      · exact hPP (hA_w3 x y hxy (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 h4)
      · exact hPP (hA_w3 y x hxy.symm (Or.inr ⟨rfl, rfl⟩) h1 h2 h3 h4)

end GraphMinorPairEntropy
