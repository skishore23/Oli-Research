import Publication.ChordalPairEntropy.Spec
import Publication.ChordalPairEntropy.OnePageCone
import Publication.ChordalPairEntropy.BinaryRealization
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace ChordalPairEntropy

/-! ### Walks, shortest chordless paths, and chordless cycles -/

/-- A nonempty walk in the induced subgraph `G[A]`. -/
def WalkIn {n : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v ∈ A) ∧ p.IsChain (fun u v => G.Adj u v)

/-- Reachability from `x` to `y` inside `G[A]`. -/
def ReachIn {n : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ p : List (Fin n), WalkIn G A p ∧ p.head? = some x ∧ p.getLast? = some y

lemma reachIn_refl {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ A) : ReachIn G A x x :=
  ⟨[x], ⟨by simp, fun v hv => by rw [List.mem_singleton.mp hv]; exact hx, List.isChain_singleton x⟩, rfl, rfl⟩

lemma reachIn_of_adj {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : G.Adj x y) : ReachIn G A x y :=
  ⟨[x, y], ⟨by simp, fun v hv => by simp at hv; rcases hv with rfl | rfl <;> assumption,
    List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩⟩, rfl, rfl⟩

lemma reachIn_mono {n : Nat} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    {x y : Fin n} (h : ReachIn G A x y) : ReachIn G B x y := by
  rcases h with ⟨p, ⟨hne, hmem, hch⟩, hh, hl⟩
  exact ⟨p, ⟨hne, fun v hv => hAB (hmem v hv), hch⟩, hh, hl⟩

lemma walkIn_reverse {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {p : List (Fin n)}
    (hp : WalkIn G A p) : WalkIn G A p.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hp.1, fun v hv => hp.2.1 v (List.mem_reverse.mp hv), ?_⟩
  rw [List.isChain_reverse]
  exact hp.2.2.imp fun _ _ h => h.symm

lemma reachIn_symm {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (h : ReachIn G A x y) : ReachIn G A y x := by
  rcases h with ⟨p, hp, hh, hl⟩
  refine ⟨p.reverse, walkIn_reverse hp, ?_, ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {p q : List α}
    (hp : p.IsChain R) (hq : q.IsChain R)
    (hlink : ∀ a b, p.getLast? = some a → q.head? = some b → R a b) :
    (p ++ q).IsChain R := by
  induction p with
  | nil => simpa using hq
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases q with
      | nil => exact List.isChain_singleton x
      | cons y ys =>
        exact List.isChain_cons_cons.mpr ⟨hlink x y rfl rfl, hq⟩
    | cons y ys =>
      rcases List.isChain_cons_cons.mp hp with ⟨hxy, htail⟩
      have hrec := ih htail (fun a b ha hb => hlink a b (by simpa using ha) hb)
      exact List.isChain_cons_cons.mpr ⟨hxy, hrec⟩

lemma reachIn_trans {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y z : Fin n}
    (h1 : ReachIn G A x y) (h2 : ReachIn G A y z) : ReachIn G A x z := by
  rcases h1 with ⟨p, hp, hph, hpl⟩
  rcases h2 with ⟨q, hq, hqh, hql⟩
  cases q with
  | nil => exact absurd rfl hq.1
  | cons q0 qs =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    cases qs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hql
      subst hql
      exact ⟨p, hp, hph, hpl⟩
    | cons q1 qs' =>
      rcases List.isChain_cons_cons.mp hq.2.2 with ⟨hq01, hqtail⟩
      refine ⟨p ++ (q1 :: qs'), ⟨by simp [hp.1], ?_, ?_⟩, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hvp | hvq
        · exact hp.2.1 v hvp
        · exact hq.2.1 v (List.mem_cons_of_mem _ hvq)
      · refine isChain_append_of_adj hp.2.2 hqtail fun a b ha hb => ?_
        rw [hpl] at ha; injection ha with ha'; subst ha'
        simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
        exact hq01
      · rwa [List.head?_append_of_ne_nil _ hp.1]
      · simpa [List.getLast?_append_of_ne_nil] using hql

lemma reachIn_mem_left {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (h : ReachIn G A x y) : x ∈ A := by
  rcases h with ⟨p, hp, hph, _⟩
  exact hp.2.1 x (List.mem_of_head? hph)

lemma reachIn_mem_right {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (h : ReachIn G A x y) : y ∈ A :=
  reachIn_mem_left (reachIn_symm h)

/-- Helper: extract index-level adjacency from `List.IsChain`. -/
private lemma isChain_adj_getElem {α : Type*} {R : α → α → Prop} {p : List α}
    (hp : p.IsChain R) {i : Nat} (hi : i + 1 < p.length) :
    R p[i] p[i + 1] := by
  exact List.isChain_iff_getElem.mp hp i hi

private lemma getElem_zero_of_head? {α : Type*} {p : List α} {x : α}
    (h : p.head? = some x) (hp : 0 < p.length) : p[0] = x := by
  have := List.head?_eq_getElem? (l := p)
  rw [h, List.getElem?_eq_getElem hp] at this
  exact Option.some.inj this.symm

private lemma getElem_last_of_getLast? {α : Type*} {p : List α} {y : α}
    (h : p.getLast? = some y) (hp : 0 < p.length) : p[p.length - 1] = y := by
  have := List.getLast?_eq_getElem? (l := p)
  rw [h, List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this.symm

private lemma nodup_getElem_inj {α : Type*} {p : List α} (h : p.Nodup)
    {i j : Nat} (hi : i < p.length) (hj : j < p.length) (hEq : p[i] = p[j]) : i = j :=
  congrArg Fin.val (List.nodup_iff_injective_getElem.mp h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq)

private lemma getElem_congr_idx {α : Type*} {p : List α} {i j : Nat}
    (h : i = j) (hi : i < p.length) (hj : j < p.length) : p[i]'hi = p[j]'hj := by
  subst h; rfl

/-- Shortest walk in `G[A]` between `x` and `y` is simple (`Nodup`) and chordless! -/
lemma exists_chordless_path {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (hreach : ReachIn G A x y) :
    ∃ p : List (Fin n), WalkIn G A p ∧ p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧
      (∀ (i j : Nat) (hi : i < p.length) (hj : j < p.length), i + 1 < j → ¬ G.Adj p[i] p[j]) := by
  classical
  have hex : ∃ L : Nat, ∃ p : List (Fin n), p.length = L ∧ WalkIn G A p ∧
      p.head? = some x ∧ p.getLast? = some y := by
    rcases hreach with ⟨p, hp, hh, hl⟩
    exact ⟨p.length, p, rfl, hp, hh, hl⟩
  let Lmin := Nat.find hex
  have hmin : ∀ L < Lmin, ¬ ∃ p : List (Fin n), p.length = L ∧ WalkIn G A p ∧
      p.head? = some x ∧ p.getLast? = some y := fun L hL => Nat.find_min hex hL
  rcases Nat.find_spec hex with ⟨p, hpLen, hpW, hph, hpl⟩
  have hne : p ≠ [] := hpW.1
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hhead0 : p[0] = x := getElem_zero_of_head? hph hpos
  have hlast0 : p[p.length - 1] = y := getElem_last_of_getLast? hpl hpos
  -- Helper: `p.take (i + 1)` and `p.drop j` are valid walks in `G[A]`
  have take_walk : ∀ i (hi : i < p.length),
      WalkIn G A (p.take (i + 1)) ∧ (p.take (i + 1)).head? = some x ∧
      (p.take (i + 1)).getLast? = some p[i] := by
    intro i hi
    have hlen : (p.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have hne' : p.take (i + 1) ≠ [] := by intro h; simp [h] at hlen
    refine ⟨⟨hne', fun v hv => hpW.2.1 v (List.mem_of_mem_take hv), hpW.2.2.take (i + 1)⟩, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hhead0]
    · rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega), List.getElem_take]
  have drop_walk : ∀ j (hj : j < p.length),
      WalkIn G A (p.drop j) ∧ (p.drop j).head? = some p[j] ∧
      (p.drop j).getLast? = some y := by
    intro j hj
    have hlen : (p.drop j).length = p.length - j := List.length_drop
    have hne' : p.drop j ≠ [] := by intro h; simp [h] at hlen; omega
    refine ⟨⟨hne', fun v hv => hpW.2.1 v (List.mem_of_mem_drop hv), hpW.2.2.drop j⟩, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_drop]
      simp
    · rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (by omega), List.getElem_drop]
      have hidx : j + (p.length - j - 1) = p.length - 1 := by omega
      simp [hidx, hlast0]
  -- Proof of `p.Nodup`: if `p[i] = p[j]` for `i < j`, shortcut via `p.take (i + 1) ++ p.drop (j + 1)`
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    dsimp only at hEq
    apply Fin.ext
    dsimp only
    by_contra hne_ij
    wlog hlt : i < j generalizing i j hi hj
    · exact this j hj i hi hEq.symm (Ne.symm hne_ij) (by omega)
    rcases take_walk i hi with ⟨htW, hth, htl⟩
    by_cases hjlast : j + 1 < p.length
    · rcases drop_walk (j + 1) hjlast with ⟨hdW, hdh, hdl⟩
      have hadj : G.Adj p[i] p[j + 1] := by
        rw [hEq]; exact isChain_adj_getElem hpW.2.2 hjlast
      let q := p.take (i + 1) ++ p.drop (j + 1)
      have hqLen : q.length < Lmin := by
        dsimp only [q]
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
        omega
      refine hmin q.length hqLen ⟨q, rfl, ⟨by simp [q, htW.1], ?_, ?_⟩, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact htW.2.1 v h1
        · exact hdW.2.1 v h2
      · refine isChain_append_of_adj htW.2.2 hdW.2.2 fun a b ha hb => ?_
        rw [htl] at ha; injection ha with ha'; subst ha'
        rw [hdh] at hb; injection hb with hb'; subst hb'
        exact hadj
      · exact (List.head?_append_of_ne_nil _ htW.1).trans hth
      · exact (List.getLast?_append_of_ne_nil _ hdW.1).trans hdl
    · have hj_eq : j = p.length - 1 := by omega
      have hpi_y : p[i] = y := by rw [hEq, getElem_congr_idx hj_eq hj (by omega), hlast0]
      have hqLen : (p.take (i + 1)).length < Lmin := by
        rw [List.length_take_of_le (by omega)]; omega
      exact hmin _ hqLen ⟨p.take (i + 1), rfl, htW, hth, by rw [htl, hpi_y]⟩
  -- Proof of chordlessness: if `G.Adj p[i] p[j]` with `i + 1 < j`, shortcut via `p.take (i+1) ++ p.drop j`
  have hchordless : ∀ (i j : Nat) (hi : i < p.length) (hj : j < p.length),
      i + 1 < j → ¬ G.Adj p[i] p[j] := by
    intro i j hi hj hlt hadj
    rcases take_walk i hi with ⟨htW, hth, htl⟩
    rcases drop_walk j hj with ⟨hdW, hdh, hdl⟩
    let q := p.take (i + 1) ++ p.drop j
    have hqLen : q.length < Lmin := by
      dsimp only [q]
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]
      omega
    refine hmin q.length hqLen ⟨q, rfl, ⟨by simp [q, htW.1], ?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact htW.2.1 v h1
      · exact hdW.2.1 v h2
    · refine isChain_append_of_adj htW.2.2 hdW.2.2 fun a b ha hb => ?_
      rw [htl] at ha; injection ha with ha'; subst ha'
      rw [hdh] at hb; injection hb with hb'; subst hb'
      exact hadj
    · exact (List.head?_append_of_ne_nil _ htW.1).trans hth
    · exact (List.getLast?_append_of_ne_nil _ hdW.1).trans hdl
  exact ⟨p, hpW, hph, hpl, hnodup, hchordless⟩

/-- Wrapper turning `IsChordal G` into contradiction from a chordless cycle list `c`. -/
lemma no_chordless_cycle {n : Nat} {G : SimpleGraph (Fin n)} (hchord : IsChordal G)
    (c : List (Fin n)) (hL : 4 ≤ c.length) (hnodup : c.Nodup)
    (hadj : ∀ i : Fin c.length,
      G.Adj c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega))))
    (hno : ∀ i j : Fin c.length, i ≠ j →
      (i.val + 1) % c.length ≠ j.val → (j.val + 1) % c.length ≠ i.val →
      ¬ G.Adj c[i.val] c[j.val]) : False := by
  let f : Fin c.length → Fin n := fun i => c[i.val]
  have hinj : Function.Injective f := by
    intro i j hEq
    exact Fin.ext (nodup_getElem_inj hnodup i.isLt j.isLt hEq)
  rcases hchord c.length f hL hinj hadj with ⟨i, j, hij, h1, h2, hc⟩
  exact hno i j hij h1 h2 hc

/-- Minimal cardinality separator `S ⊆ U \ {x, y}` between nonadjacent `x, y ∈ U` in a chordal
graph `G` is a clique, and every `s ∈ S` has a neighbor in both `C_x` and `C_y`. -/
lemma minimal_sep_is_clique {n : Nat} {G : SimpleGraph (Fin n)} (hchord : IsChordal G)
    {U : Finset (Fin n)} {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hnadj : ¬ G.Adj x y) :
    ∃ S : Finset (Fin n),
      S ⊆ U ∧ x ∉ S ∧ y ∉ S ∧
      ¬ ReachIn G (U \ S) x y ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∧
      (∀ s ∈ S, (∃ u ∈ U \ S, ReachIn G (U \ S) x u ∧ G.Adj s u) ∧
                (∃ v ∈ U \ S, ReachIn G (U \ S) y v ∧ G.Adj s v)) := by
  classical
  -- `U \ {x, y}` separates `x` and `y` since `¬ G.Adj x y`!
  have hsep_all : ¬ ReachIn G (U \ (U \ {x, y})) x y := by
    rintro ⟨p, hpW, hph, hpl⟩
    have hsub : U \ (U \ {x, y}) ⊆ {x, y} := by
      intro z hz; simp only [Finset.mem_sdiff, not_and, not_not] at hz; exact hz.2 hz.1
    cases p with
    | nil => exact hpW.1 rfl
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hph; subst hph
      cases as with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hpl; exact hxy hpl
      | cons b bs =>
        rcases List.isChain_cons_cons.mp hpW.2.2 with ⟨hab, _⟩
        have hb_mem : b ∈ a :: b :: bs := by simp
        have hb : b ∈ ({a, y} : Finset (Fin n)) := hsub (hpW.2.1 b hb_mem)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact G.ne_of_adj hab rfl
        · exact hnadj hab
  have hex : ∃ k : Nat, ∃ S : Finset (Fin n),
      S.card = k ∧ S ⊆ U ∧ x ∉ S ∧ y ∉ S ∧ ¬ ReachIn G (U \ S) x y := by
    refine ⟨(U \ {x, y}).card, U \ {x, y}, rfl, Finset.sdiff_subset, by simp, by simp, hsep_all⟩
  let kmin := Nat.find hex
  have hmin : ∀ k < kmin, ¬ ∃ S : Finset (Fin n),
      S.card = k ∧ S ⊆ U ∧ x ∉ S ∧ y ∉ S ∧ ¬ ReachIn G (U \ S) x y := fun k hk => Nat.find_min hex hk
  rcases Nat.find_spec hex with ⟨S, hScard, hSU, hxS, hyS, hnoReach⟩
  let Cx : Finset (Fin n) := (U \ S).filter (fun z => ReachIn G (U \ S) x z)
  let Cy : Finset (Fin n) := (U \ S).filter (fun z => ReachIn G (U \ S) y z)
  have hCx_sub : Cx ⊆ U \ S := Finset.filter_subset _ _
  have hCy_sub : Cy ⊆ U \ S := Finset.filter_subset _ _
  have hno_cross_xy : ∀ u ∈ Cx, ∀ v ∈ Cy, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact hnoReach (reachIn_trans h1 (reachIn_trans (reachIn_of_adj (hCx_sub hu) (hCy_sub hv) hadj)
      (reachIn_symm h2)))
  have hCx_disj_Cy : ∀ u ∈ Cx, u ∉ Cy := by
    intro u hu huc
    exact hnoReach (reachIn_trans (Finset.mem_filter.mp hu).2
      (reachIn_symm (Finset.mem_filter.mp huc).2))
  -- Every `s ∈ S` has a neighbor in `Cx` and a neighbor in `Cy`!
  have hfull : ∀ s ∈ S, (∃ u ∈ Cx, G.Adj s u) ∧ (∃ v ∈ Cy, G.Adj s v) := by
    intro s hs
    have hcard_lt : (S.erase s).card < kmin := by
      have hposS : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      rw [Finset.card_erase_of_mem hs]; omega
    have hreach' : ReachIn G (U \ S.erase s) x y := by
      by_contra hnr
      exact hmin _ hcard_lt ⟨S.erase s, rfl, (Finset.erase_subset s S).trans hSU,
        fun h => hxS (Finset.mem_of_mem_erase h),
        fun h => hyS (Finset.mem_of_mem_erase h), hnr⟩
    rcases exists_chordless_path hreach' with ⟨p, hpW, hph, hpl, hpnodup, _⟩
    have hs_mem_p : s ∈ p := by
      by_contra hns
      refine hnoReach ⟨p, ⟨hpW.1, fun v hv => ?_, hpW.2.2⟩, hph, hpl⟩
      have hv' := hpW.2.1 v hv
      simp only [Finset.mem_sdiff, Finset.mem_erase, not_and] at hv' ⊢
      refine ⟨hv'.1, fun hvs => ?_⟩
      by_cases hEq : v = s
      · exact hns (hEq ▸ hv)
      · exact hv'.2 hEq hvs
    rcases List.getElem_of_mem hs_mem_p with ⟨idx, hidx, hps⟩
    have hlen : 0 < p.length := by omega
    have hp0 : p[0] = x := getElem_zero_of_head? hph hlen
    have hplast : p[p.length - 1] = y := getElem_last_of_getLast? hpl hlen
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by omega
      subst this; rw [hp0] at hps; exact hxS (hps ▸ hs)
    have hidx_lt : idx + 1 < p.length := by
      by_contra hge; have heq : idx = p.length - 1 := by omega
      subst heq; rw [hplast] at hps; exact hyS (hps ▸ hs)
    -- Prefix `p.take idx` lies in `U \ S` (since `s` only occurs at `idx` by `p.Nodup`)!
    have hpref_mem : ∀ v ∈ p.take idx, v ∈ U \ S := by
      intro v hv
      rcases List.getElem_of_mem hv with ⟨t, ht, hvt⟩
      have htp : t < p.length := by rw [List.length_take_of_le (by omega)] at ht; omega
      have hvt' : p[t] = v := by simpa [List.getElem_take] using hvt
      have hv_ne_s : v ≠ s := by
        intro hEq; rw [← hvt', ← hps] at hEq
        have := nodup_getElem_inj hpnodup htp hidx hEq
        rw [List.length_take_of_le (by omega)] at ht; omega
      have hv' := hpW.2.1 v (List.mem_of_mem_take hv)
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hv' ⊢
      exact ⟨hv'.1, fun hvs => hv'.2 ⟨hv_ne_s, hvs⟩⟩
    -- Suffix `p.drop (idx + 1)` lies in `U \ S`!
    have hsuff_mem : ∀ v ∈ p.drop (idx + 1), v ∈ U \ S := by
      intro v hv
      rcases List.getElem_of_mem hv with ⟨t, ht, hvt⟩
      rw [List.length_drop] at ht
      have htp : idx + 1 + t < p.length := by omega
      have hvt' : p[idx + 1 + t] = v := by simpa [List.getElem_drop] using hvt
      have hv_ne_s : v ≠ s := by
        intro hEq; rw [← hvt', ← hps] at hEq
        have := nodup_getElem_inj hpnodup htp hidx hEq
        omega
      have hv' := hpW.2.1 v (List.mem_of_mem_drop hv)
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hv' ⊢
      exact ⟨hv'.1, fun hvs => hv'.2 ⟨hv_ne_s, hvs⟩⟩
    constructor
    · -- `u := p[idx - 1] ∈ Cx` is adjacent to `s = p[idx]`!
      have htake_len : (p.take idx).length = idx := List.length_take_of_le (by omega)
      refine ⟨p[idx - 1]'(by omega), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hpref_mem _ (by
          rw [List.mem_iff_getElem]
          exact ⟨idx - 1, by rw [htake_len]; omega, by simp⟩)
      · refine ⟨p.take idx, ⟨?_, hpref_mem, hpW.2.2.take idx⟩, ?_, ?_⟩
        · intro h; simp [h] at htake_len; omega
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hp0]
        · rw [List.getLast?_eq_getElem?, htake_len, List.getElem?_eq_getElem (by omega), List.getElem_take]
      · have := isChain_adj_getElem hpW.2.2 (i := idx - 1) (by omega)
        have heq : idx - 1 + 1 = idx := by omega
        simp only [heq, hps] at this
        exact this.symm
    · -- `v := p[idx + 1] ∈ Cy` is adjacent to `s = p[idx]`!
      have hdrop_len : (p.drop (idx + 1)).length = p.length - (idx + 1) := List.length_drop
      refine ⟨p[idx + 1]'hidx_lt, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hsuff_mem _ (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [hdrop_len]; omega, by simp⟩)
      · refine reachIn_symm ⟨p.drop (idx + 1), ⟨?_, hsuff_mem, hpW.2.2.drop (idx + 1)⟩, ?_, ?_⟩
        · intro h; simp [h] at hdrop_len; omega
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_drop]
        · rw [List.getLast?_eq_getElem?, hdrop_len,
            List.getElem?_eq_getElem (by omega), List.getElem_drop]
          have heq : idx + 1 + (p.length - (idx + 1) - 1) = p.length - 1 := by omega
          simp [heq, hplast]
      · have := isChain_adj_getElem hpW.2.2 hidx_lt
        rwa [hps] at this
  -- Prove `S` is a clique!
  have hS_clique : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → G.Adj s1 s2 := by
    intro s1 hs1 s2 hs2 hne
    by_contra hn12
    rcases (hfull s1 hs1).1 with ⟨u1, hu1, ha1⟩
    rcases (hfull s2 hs2).1 with ⟨u2, hu2, ha2⟩
    rcases (hfull s1 hs1).2 with ⟨v1, hv1, hb1⟩
    rcases (hfull s2 hs2).2 with ⟨v2, hv2, hb2⟩
    -- `Cx` is connected inside `Cx`, so `s1` reaches `s2` inside `insert s1 (insert s2 Cx)`!
    have hCx_conn : ∀ a ∈ Cx, ∀ b ∈ Cx, ReachIn G Cx a b := by
      intro a ha b hb
      -- Any walk in `U \ S` starting at `x` stays entirely inside `Cx`!
      have walk_in_Cx : ∀ z ∈ Cx, ReachIn G Cx x z := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨w, hwW, hwh, hwl⟩
        refine ⟨w, ⟨hwW.1, fun t ht => Finset.mem_filter.mpr ⟨hwW.2.1 t ht, ?_⟩, hwW.2.2⟩, hwh, hwl⟩
        rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
        have htl : (w.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
        refine ⟨w.take (idx + 1), ⟨by intro h; simp [h] at htl,
          fun r hr => hwW.2.1 r (List.mem_of_mem_take hr), hwW.2.2.take (idx + 1)⟩, ?_, ?_⟩
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take,
            getElem_zero_of_head? hwh (by omega)]
        · rw [List.getLast?_eq_getElem?, htl, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega), List.getElem_take]
      exact reachIn_trans (reachIn_symm (walk_in_Cx a ha)) (walk_in_Cx b hb)
    have hCy_conn : ∀ a ∈ Cy, ∀ b ∈ Cy, ReachIn G Cy a b := by
      intro a ha b hb
      have walk_in_Cy : ∀ z ∈ Cy, ReachIn G Cy y z := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨w, hwW, hwh, hwl⟩
        refine ⟨w, ⟨hwW.1, fun t ht => Finset.mem_filter.mpr ⟨hwW.2.1 t ht, ?_⟩, hwW.2.2⟩, hwh, hwl⟩
        rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
        have htl : (w.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
        refine ⟨w.take (idx + 1), ⟨by intro h; simp [h] at htl,
          fun r hr => hwW.2.1 r (List.mem_of_mem_take hr), hwW.2.2.take (idx + 1)⟩, ?_, ?_⟩
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take,
            getElem_zero_of_head? hwh (by omega)]
        · rw [List.getLast?_eq_getElem?, htl, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega), List.getElem_take]
      exact reachIn_trans (reachIn_symm (walk_in_Cy a ha)) (walk_in_Cy b hb)
    let Ax := insert s1 (insert s2 Cx)
    let Ay := insert s1 (insert s2 Cy)
    have hrX : ReachIn G Ax s1 s2 :=
      reachIn_trans (reachIn_of_adj (by simp [Ax]) (by simp [Ax, hu1]) ha1)
        (reachIn_trans (reachIn_mono (fun z hz => by simp [Ax, hz]) (hCx_conn u1 hu1 u2 hu2))
          (reachIn_of_adj (by simp [Ax, hu2]) (by simp [Ax]) ha2.symm))
    have hrY : ReachIn G Ay s2 s1 :=
      reachIn_trans (reachIn_of_adj (by simp [Ay]) (by simp [Ay, hv2]) hb2)
        (reachIn_trans (reachIn_mono (fun z hz => by simp [Ay, hz]) (hCy_conn v2 hv2 v1 hv1))
          (reachIn_of_adj (by simp [Ay, hv1]) (by simp [Ay]) hb1.symm))
    rcases exists_chordless_path hrX with ⟨px, hpxW, hpxh, hpxl, hpxnd, hpxch⟩
    rcases exists_chordless_path hrY with ⟨py, hpyW, hpyh, hpyl, hpynd, hpych⟩
    -- Since `s1 ≠ s2` and `¬ G.Adj s1 s2`, both `px` and `py` have length `≥ 3`!
    have hpx_len : 3 ≤ px.length := by
      have hpos : 0 < px.length := List.length_pos_of_ne_nil hpxW.1
      have h0 : px[0] = s1 := getElem_zero_of_head? hpxh hpos
      have hl : px[px.length - 1] = s2 := getElem_last_of_getLast? hpxl hpos
      by_contra hlt
      by_cases h1 : px.length = 1
      · have h01 : px[px.length - 1] = px[0] := by simp [h1]
        rw [h01, h0] at hl; exact hne hl
      · have h2 : px.length = 2 := by omega
        have hadj01 := isChain_adj_getElem hpxW.2.2 (i := 0) (by omega)
        have h1eq : px[1]'(by omega) = px[px.length - 1] := by simp [h2]
        rw [h0, h1eq, hl] at hadj01; exact hn12 hadj01
    have hpy_len : 3 ≤ py.length := by
      have hpos : 0 < py.length := List.length_pos_of_ne_nil hpyW.1
      have h0 : py[0] = s2 := getElem_zero_of_head? hpyh hpos
      have hl : py[py.length - 1] = s1 := getElem_last_of_getLast? hpyl hpos
      by_contra hlt
      by_cases h1 : py.length = 1
      · have h01 : py[py.length - 1] = py[0] := by simp [h1]
        rw [h01, h0] at hl; exact hne.symm hl
      · have h2 : py.length = 2 := by omega
        have hadj01 := isChain_adj_getElem hpyW.2.2 (i := 0) (by omega)
        have h1eq : py[1]'(by omega) = py[py.length - 1] := by simp [h2]
        rw [h0, h1eq, hl] at hadj01; exact hn12 hadj01.symm
    -- Build the cycle `c := px.dropLast ++ py.dropLast`!
    -- Its length is `(px.length - 1) + (py.length - 1) ≥ 4`, all interior of `px` is in `Cx`,
    -- all interior of `py` is in `Cy`, and `c` has ZERO chords!
    let c := px.dropLast ++ py.dropLast
    have hc_len : c.length = (px.length - 1) + (py.length - 1) := by
      simp [c]
    have hpx0 : px[0]'(by omega) = s1 := getElem_zero_of_head? hpxh (by omega)
    have hpxL : px[px.length - 1]'(by omega) = s2 := getElem_last_of_getLast? hpxl (by omega)
    have hpy0 : py[0]'(by omega) = s2 := getElem_zero_of_head? hpyh (by omega)
    have hpyL : py[py.length - 1]'(by omega) = s1 := getElem_last_of_getLast? hpyl (by omega)
    have hpx_int : ∀ i (hi : 0 < i) (hi' : i < px.length - 1), px[i]'(by omega) ∈ Cx := by
      intro i hi hi'
      have hm := hpxW.2.1 px[i] (List.getElem_mem _)
      simp only [Ax, Finset.mem_insert] at hm
      rcases hm with h1 | h2 | h3
      · exfalso; rw [← hpx0] at h1
        have := nodup_getElem_inj hpxnd (by omega) (by omega) h1; omega
      · exfalso; rw [← hpxL] at h2
        have := nodup_getElem_inj hpxnd (by omega) (by omega) h2; omega
      · exact h3
    have hpy_int : ∀ i (hi : 0 < i) (hi' : i < py.length - 1), py[i]'(by omega) ∈ Cy := by
      intro i hi hi'
      have hm := hpyW.2.1 py[i] (List.getElem_mem _)
      simp only [Ay, Finset.mem_insert] at hm
      rcases hm with h1 | h2 | h3
      · exfalso; rw [← hpyL] at h1
        have := nodup_getElem_inj hpynd (by omega) (by omega) h1; omega
      · exfalso; rw [← hpy0] at h2
        have := nodup_getElem_inj hpynd (by omega) (by omega) h2; omega
      · exact h3
    have hnodup_c : c.Nodup := by
      rw [List.nodup_append]
      refine ⟨hpxnd.sublist (List.dropLast_sublist _), hpynd.sublist (List.dropLast_sublist _), ?_⟩
      intro a ha b hb hEq
      subst hEq
      rcases List.getElem_of_mem ha with ⟨ia, hia, hae⟩
      rcases List.getElem_of_mem hb with ⟨ib, hib, hbe⟩
      rw [List.length_dropLast] at hia hib
      rw [List.getElem_dropLast] at hae hbe
      by_cases hia0 : ia = 0
      · subst hia0; rw [hpx0] at hae; subst hae
        by_cases hib0 : ib = 0
        · subst hib0; rw [hpy0] at hbe; exact hne hbe.symm
        · have hmemCy := hpy_int ib (by omega) hib
          rw [hbe] at hmemCy
          exact (Finset.mem_sdiff.mp (hCy_sub hmemCy)).2 hs1
      · have hmemCx := hpx_int ia (by omega) hia
        rw [hae] at hmemCx
        by_cases hib0 : ib = 0
        · subst hib0; rw [hpy0] at hbe; rw [← hbe] at hmemCx
          exact (Finset.mem_sdiff.mp (hCx_sub hmemCx)).2 hs2
        · have hmemCy := hpy_int ib (by omega) hib
          rw [hbe] at hmemCy
          exact hCx_disj_Cy a hmemCx hmemCy
    -- Helper for indexing into `c`
    have hc_get_l : ∀ i (hi : i < px.length - 1), c[i]'(by omega) = px[i]'(by omega) := by
      intro i hi
      dsimp only [c]
      rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
    have hc_get_r : ∀ i (hi1 : px.length - 1 ≤ i) (hi2 : i < c.length),
        c[i]'hi2 = py[i - (px.length - 1)]'(by omega) := by
      intro i hi1 hi2
      dsimp only [c]
      rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
      simp
    refine no_chordless_cycle hchord c (by omega) hnodup_c ?_ ?_
    · intro i
      set m := px.length - 1
      by_cases h1 : i.val + 1 < m
      · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, hc_get_l i.val (by omega), hc_get_l (i.val + 1) h1]
        exact isChain_adj_getElem hpxW.2.2 (by omega)
      · by_cases h2 : i.val + 1 = m
        · have hmod : (i.val + 1) % c.length = m := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          rw [hc_get_l i.val (by omega), getElem_congr_idx hmod _ (by omega),
            hc_get_r m le_rfl (by omega), getElem_congr_idx (Nat.sub_self m) _ (by omega), hpy0]
          have := isChain_adj_getElem hpxW.2.2 (i := i.val) (by omega)
          rwa [getElem_congr_idx (show i.val + 1 = px.length - 1 from h2) _ (by omega), hpxL] at this
        · by_cases h3 : i.val + 1 < c.length
          · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt h3
            rw [hc_get_r i.val (by omega) i.isLt, getElem_congr_idx hmod _ (by omega),
              hc_get_r (i.val + 1) (by omega) h3]
            have := isChain_adj_getElem hpyW.2.2 (i := i.val - m) (by omega)
            rwa [getElem_congr_idx (show i.val - m + 1 = i.val + 1 - m by omega) _ (by omega)] at this
          · have hlast : i.val + 1 = c.length := by omega
            have hmod : (i.val + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
            rw [hc_get_r i.val (by omega) i.isLt, getElem_congr_idx hmod _ (by omega),
              hc_get_l 0 (by omega), hpx0]
            have := isChain_adj_getElem hpyW.2.2 (i := py.length - 2) (by omega)
            rw [getElem_congr_idx (show i.val - m = py.length - 2 by omega) _ (by omega)]
            rwa [getElem_congr_idx (show py.length - 2 + 1 = py.length - 1 by omega) _ (by omega), hpyL] at this
    · intro i j hij h1 h2 hadj
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm h2 h1 hadj.symm (by omega)
      have hgap : i.val + 1 < j.val := by
        by_contra hle
        have heq : i.val + 1 = j.val := by omega
        apply h1; rw [heq]; exact Nat.mod_eq_of_lt j.isLt
      have hnot_wrap : ¬ (i.val = 0 ∧ j.val = c.length - 1) := by
        rintro ⟨hi0, hjlast⟩
        apply h2; rw [show j.val + 1 = c.length by omega, Nat.mod_self, hi0]
      set m := px.length - 1
      by_cases hj_le : j.val ≤ m
      · -- Both `i, j` lie in `px` (with `j = m` corresponding to `px[m] = s2 = py[0]`)!
        rw [hc_get_l i.val (by omega)] at hadj
        by_cases hjm : j.val < m
        · rw [hc_get_l j.val hjm] at hadj
          exact hpxch i.val j.val (by omega) (by omega) hgap hadj
        · have hj_eq : j.val = m := by omega
          rw [hc_get_r j.val (by omega) j.isLt,
            getElem_congr_idx (show j.val - m = 0 by omega) _ (by omega), hpy0, ← hpxL] at hadj
          exact hpxch i.val (px.length - 1) (by omega) (by omega) (by omega) hadj
      · by_cases hi_ge : m ≤ i.val
        · -- Both `i, j` lie in `py`!
          rw [hc_get_r i.val hi_ge i.isLt, hc_get_r j.val (by omega) j.isLt] at hadj
          exact hpych (i.val - m) (j.val - m) (by omega) (by omega) (by omega) hadj
        · -- `i < m < j`: either `i = 0` (`s1`, end of `py`) or `0 < i < m` (`Cx` vs `Cy`)!
          by_cases hi0 : i.val = 0
          · rw [hc_get_l i.val (by omega), getElem_congr_idx hi0 _ (by omega), hpx0, ← hpyL,
              hc_get_r j.val (by omega) j.isLt] at hadj
            exact hpych (j.val - m) (py.length - 1) (by omega) (by omega) (by omega) hadj.symm
          · rw [hc_get_l i.val (by omega), hc_get_r j.val (by omega) j.isLt] at hadj
            exact hno_cross_xy _ (hpx_int i.val (by omega) (by omega)) _
              (hpy_int (j.val - m) (by omega) (by omega)) hadj
  exact ⟨S, hSU, hxS, hyS, hnoReach, hS_clique, fun s hs =>
    ⟨let ⟨u, hu, ha⟩ := (hfull s hs).1; ⟨u, hCx_sub hu, (Finset.mem_filter.mp hu).2, ha⟩,
     let ⟨v, hv, hb⟩ := (hfull s hs).2; ⟨v, hCy_sub hv, (Finset.mem_filter.mp hv).2, hb⟩⟩⟩

/-- Every connected finite induced subgraph on `≥ 2` vertices has a non-cut-vertex other than
any specified root `r` (specifically, any vertex at maximum distance from `r`). -/
private lemma exists_noncut_ne {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (hconn : ∀ u ∈ A, ∀ v ∈ A, ReachIn G A u v) (r : Fin n) (hr : r ∈ A) (hcard : 2 ≤ A.card) :
    ∃ a ∈ A, a ≠ r ∧ ∀ u ∈ A.erase a, ∀ v ∈ A.erase a, ReachIn G (A.erase a) u v := by
  classical
  -- Define `dist z` = minimum length of a walk in `G[A]` from `r` to `z`
  have hex : ∀ z ∈ A, ∃ L : Nat, ∃ p : List (Fin n),
      p.length = L ∧ WalkIn G A p ∧ p.head? = some r ∧ p.getLast? = some z := by
    intro z hz
    rcases hconn r hr z hz with ⟨p, hp, hh, hl⟩
    exact ⟨p.length, p, rfl, hp, hh, hl⟩
  let dist : Fin n → Nat := fun z =>
    if hz : z ∈ A then Nat.find (hex z hz) else 0
  have hAne : A.Nonempty := ⟨r, hr⟩
  rcases Finset.exists_max_image A dist hAne with ⟨a, haA, hmax⟩
  -- `dist r = 1`, while any `z ≠ r` in `A` has `dist z ≥ 2`, so `a ≠ r`!
  have hdr : dist r = 1 := by
    simp only [dist, hr, ↓reduceDIte]
    have h1 : ∃ p : List (Fin n), p.length = 1 ∧ WalkIn G A p ∧ p.head? = some r ∧ p.getLast? = some r :=
      ⟨[r], rfl, ⟨by simp, fun v hv => by rw [List.mem_singleton.mp hv]; exact hr, List.isChain_singleton r⟩, rfl, rfl⟩
    have hle : Nat.find (hex r hr) ≤ 1 := Nat.find_min' (hex r hr) h1
    rcases Nat.find_spec (hex r hr) with ⟨p, hpL, hpW, _, _⟩
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hpW.1
    omega
  have hge2 : ∀ z ∈ A, z ≠ r → 2 ≤ dist z := by
    intro z hz hzr
    simp only [dist, hz, ↓reduceDIte]
    rcases Nat.find_spec (hex z hz) with ⟨p, hpL, hpW, hph, hpl⟩
    cases p with
    | nil => exact absurd rfl hpW.1
    | cons u us =>
      cases us with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hph
        simp only [List.getLast?_singleton, Option.some.injEq] at hpl
        exact absurd (hpl.symm.trans hph) hzr
      | cons _ _ => simp at hpL; omega
  have ha_ne_r : a ≠ r := by
    intro har
    have hother : ∃ z ∈ A, z ≠ r := by
      have : 1 < A.card := by omega
      rcases Finset.one_lt_card.mp this with ⟨u, hu, v, hv, huv⟩
      by_cases hur : u = r
      · exact ⟨v, hv, fun h => huv (hur.trans h.symm)⟩
      · exact ⟨u, hu, hur⟩
    rcases hother with ⟨z, hzA, hzr⟩
    have h1 := hmax z hzA
    have h2 := hge2 z hzA hzr
    rw [har, hdr] at h1; omega
  -- For every `z ∈ A.erase a`, its shortest path from `r` cannot contain `a`!
  have hreach_r : ∀ z ∈ A.erase a, ReachIn G (A.erase a) r z := by
    intro z hz
    have hzA : z ∈ A := Finset.mem_of_mem_erase hz
    have hza : z ≠ a := Finset.ne_of_mem_erase hz
    rcases Nat.find_spec (hex z hzA) with ⟨p, hpL, hpW, hph, hpl⟩
    have ha_not : a ∉ p := by
      intro hap
      rcases List.getElem_of_mem hap with ⟨idx, hidx, hpa⟩
      have hidx_lt : idx + 1 < p.length := by
        by_contra hge
        have heq : idx = p.length - 1 := by omega
        have hlast : p[p.length - 1] = z := getElem_last_of_getLast? hpl (by omega)
        subst heq; rw [hlast] at hpa; exact hza hpa
      -- Prefix `p.take (idx + 1)` is a walk from `r` to `a` of length `idx + 1 < p.length = dist z`!
      have hda_le : dist a ≤ idx + 1 := by
        simp only [dist, haA, ↓reduceDIte]
        have htl : (p.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
        refine Nat.find_min' (hex a haA) ⟨p.take (idx + 1), htl,
          ⟨by intro h; simp [h] at htl,
           fun v hv => hpW.2.1 v (List.mem_of_mem_take hv), hpW.2.2.take (idx + 1)⟩, ?_, ?_⟩
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take,
            getElem_zero_of_head? hph (by omega)]
        · rw [List.getLast?_eq_getElem?, htl, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega), List.getElem_take, hpa]
      have hdz : dist z = p.length := by simp only [dist, hzA, ↓reduceDIte]; exact hpL.symm
      have hma := hmax z hzA
      omega
    exact ⟨p, ⟨hpW.1, fun v hv => Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hv), hpW.2.1 v hv⟩,
      hpW.2.2⟩, hph, hpl⟩
  exact ⟨a, haA, ha_ne_r, fun u hu v hv => reachIn_trans (reachIn_symm (hreach_r u hu)) (hreach_r v hv)⟩

/-- Core chordal lemma: if `S` is a clique and `C` is a nonempty connected set disjoint from `S`
such that every `s ∈ S` has a neighbor in `C`, then some single `w ∈ C` is adjacent to all of `S`. -/
lemma exists_complete_neighbor_in_full_comp {n : Nat} {G : SimpleGraph (Fin n)}
    (hchord : IsChordal G) {S C : Finset (Fin n)}
    (hS_clique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (hdisj : ∀ u ∈ C, u ∉ S)
    (hCne : C.Nonempty)
    (hCconn : ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v)
    (hfull : ∀ s ∈ S, ∃ w ∈ C, G.Adj s w) :
    ∃ w ∈ C, ∀ s ∈ S, G.Adj w s := by
  classical
  have hex : ∃ k : Nat, ∃ A : Finset (Fin n),
      A.card = k ∧ A ⊆ C ∧ A.Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ A, ReachIn G A u v) ∧
      (∀ s ∈ S, ∃ w ∈ A, G.Adj s w) :=
    ⟨C.card, C, rfl, Finset.Subset.refl C, hCne, hCconn, hfull⟩
  let kmin := Nat.find hex
  have hmin : ∀ k < kmin, ¬ ∃ A : Finset (Fin n),
      A.card = k ∧ A ⊆ C ∧ A.Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ A, ReachIn G A u v) ∧
      (∀ s ∈ S, ∃ w ∈ A, G.Adj s w) := fun k hk => Nat.find_min hex hk
  rcases Nat.find_spec hex with ⟨A, hAcard, hAC, hAne, hAconn, hAfull⟩
  by_cases h1 : A.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨w, rfl⟩
    refine ⟨w, hAC (Finset.mem_singleton_self w), fun s hs => ?_⟩
    rcases hAfull s hs with ⟨w', hw', hadj⟩
    rw [Finset.mem_singleton.mp hw'] at hadj
    exact hadj.symm
  · -- `A.card ≥ 2`: pick two distinct non-cut-vertices `a ≠ b` of `G[A]`!
    have h2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
    rcases hAne with ⟨r, hrA⟩
    rcases exists_noncut_ne hAconn r hrA h2 with ⟨a, haA, _, ha_conn⟩
    rcases exists_noncut_ne hAconn a haA h2 with ⟨b, hbA, hba, hb_conn⟩
    -- By minimality of `A`, `A.erase a` misses some `sa ∈ S`, and `A.erase b` misses some `sb ∈ S`!
    have hmiss : ∀ x ∈ A, (∀ u ∈ A.erase x, ∀ v ∈ A.erase x, ReachIn G (A.erase x) u v) →
        ∃ s ∈ S, G.Adj s x ∧ ∀ w ∈ A, w ≠ x → ¬ G.Adj s w := by
      intro x hxA hxconn
      have hcard_lt : (A.erase x).card < kmin := by
        rw [Finset.card_erase_of_mem hxA, hAcard]; omega
      have hne' : (A.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega)
      have hnotfull : ¬ (∀ s ∈ S, ∃ w ∈ A.erase x, G.Adj s w) := fun hf =>
        hmin _ hcard_lt ⟨A.erase x, rfl, (Finset.erase_subset x A).trans hAC, hne', hxconn, hf⟩
      push Not at hnotfull
      rcases hnotfull with ⟨s, hsS, hsno⟩
      rcases hAfull s hsS with ⟨w, hwA, hsw⟩
      have hwx : w = x := by
        by_contra hne
        exact hsno w (Finset.mem_erase.mpr ⟨hne, hwA⟩) hsw
      subst hwx
      exact ⟨s, hsS, hsw, fun u huA hux => hsno u (Finset.mem_erase.mpr ⟨hux, huA⟩)⟩
    rcases hmiss a haA ha_conn with ⟨sa, hsaS, hsa_a, hsa_uniq⟩
    rcases hmiss b hbA hb_conn with ⟨sb, hsbS, hsb_b, hsb_uniq⟩
    have hsab : sa ≠ sb := by
      intro hEq; subst hEq
      exact hsa_uniq b hbA hba hsb_b
    -- Take a shortest chordless path `p` in `G[A]` from `a` to `b` (`p.length ≥ 2`)!
    rcases exists_chordless_path (hAconn a haA b hbA) with ⟨p, hpW, hph, hpl, hpnodup, hpch⟩
    have hp_len : 2 ≤ p.length := by
      cases p with
      | nil => exact absurd rfl hpW.1
      | cons u us =>
        cases us with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hph
          simp only [List.getLast?_singleton, Option.some.injEq] at hpl
          exact absurd (hpl.symm.trans hph) hba
        | cons _ _ => simp
    have hp0 : p[0]'(by omega) = a := getElem_zero_of_head? hph (by omega)
    have hpL : p[p.length - 1]'(by omega) = b := getElem_last_of_getLast? hpl (by omega)
    -- Cycle `c := sa :: (p ++ [sb])` has length `p.length + 2 ≥ 4` and ZERO chords!
    let c := sa :: (p ++ [sb])
    have hc_len : c.length = p.length + 2 := by simp [c]
    have hnodup_c : c.Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hpnodup, List.nodup_singleton sb, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => hdisj sa (hAC (hpW.2.1 sa h)) hsaS, hsab⟩
      · intro u hu v hv hEq; subst hEq
        rw [List.mem_singleton.mp hv] at hu
        exact hdisj sb (hAC (hpW.2.1 sb hu)) hsbS
    have hc0 : c[0]'(by omega) = sa := rfl
    have hcp : ∀ i (hi : i < p.length), c[i + 1]'(by omega) = p[i]'hi := by
      intro i hi
      dsimp only [c]
      rw [List.getElem_cons_succ, List.getElem_append_left hi]
    have hcLast : c[p.length + 1]'(by omega) = sb := by
      dsimp only [c]
      rw [List.getElem_cons_succ, List.getElem_append_right le_rfl]
      simp
    exfalso
    refine no_chordless_cycle hchord c (by omega) hnodup_c ?_ ?_
    · intro i
      by_cases h0 : i.val = 0
      · have hmod : (i.val + 1) % c.length = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
        rw [getElem_congr_idx h0 _ (by omega), hc0, getElem_congr_idx hmod _ (by omega),
          hcp 0 (by omega), hp0]
        exact hsa_a
      · by_cases hmid : i.val < p.length
        · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [getElem_congr_idx (show i.val = (i.val - 1) + 1 by omega) _ (by omega),
            hcp (i.val - 1) (by omega), getElem_congr_idx hmod _ (by omega), hcp i.val hmid]
          have := isChain_adj_getElem hpW.2.2 (i := i.val - 1) (by omega)
          rwa [getElem_congr_idx (show i.val - 1 + 1 = i.val by omega) _ (by omega)] at this
        · by_cases hp_end : i.val = p.length
          · have hmod : (i.val + 1) % c.length = p.length + 1 := by
              rw [hp_end]; exact Nat.mod_eq_of_lt (by omega)
            rw [getElem_congr_idx (show i.val = (p.length - 1) + 1 by omega) _ (by omega),
              hcp (p.length - 1) (by omega), hpL, getElem_congr_idx hmod _ (by omega), hcLast]
            exact hsb_b.symm
          · have hlast : i.val = p.length + 1 := by omega
            have hmod : (i.val + 1) % c.length = 0 := by rw [show i.val + 1 = c.length by omega, Nat.mod_self]
            rw [getElem_congr_idx hlast _ (by omega), hcLast, getElem_congr_idx hmod _ (by omega), hc0]
            exact hS_clique sb hsbS sa hsaS hsab.symm
    · intro i j hij h1 h2 hadj
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm h2 h1 hadj.symm (by omega)
      have hgap : i.val + 1 < j.val := by
        by_contra hle; apply h1
        rw [show i.val + 1 = j.val by omega]; exact Nat.mod_eq_of_lt j.isLt
      have hnot_wrap : ¬ (i.val = 0 ∧ j.val = p.length + 1) := by
        rintro ⟨hi0, hjL⟩; apply h2
        rw [show j.val + 1 = c.length by omega, Nat.mod_self, hi0]
      by_cases hi0 : i.val = 0
      · -- `i = 0` (`sa`), `2 ≤ j ≤ p.length`, so `c[j] = p[j - 1] ∈ A`, `j - 1 > 0` ⇒ `p[j - 1] ≠ a`!
        have hj_le : j.val ≤ p.length := by omega
        rw [getElem_congr_idx hi0 _ (by omega), hc0,
          getElem_congr_idx (show j.val = (j.val - 1) + 1 by omega) _ (by omega),
          hcp (j.val - 1) (by omega)] at hadj
        have hne_a : p[j.val - 1]'(by omega) ≠ a := by
          intro hEq; rw [← hp0] at hEq
          have := nodup_getElem_inj hpnodup (by omega) (by omega) hEq; omega
        exact hsa_uniq _ (hpW.2.1 _ (List.getElem_mem _)) hne_a hadj
      · by_cases hjL : j.val = p.length + 1
        · -- `1 ≤ i ≤ p.length - 1`, `j = p.length + 1` (`sb`), so `c[i] = p[i - 1] ≠ b`!
          rw [getElem_congr_idx hjL _ (by omega), hcLast,
            getElem_congr_idx (show i.val = (i.val - 1) + 1 by omega) _ (by omega),
            hcp (i.val - 1) (by omega)] at hadj
          have hne_b : p[i.val - 1]'(by omega) ≠ b := by
            intro hEq; rw [← hpL] at hEq
            have := nodup_getElem_inj hpnodup (by omega) (by omega) hEq; omega
          exact hsb_uniq _ (hpW.2.1 _ (List.getElem_mem _)) hne_b hadj.symm
        · -- Both `i, j ∈ [1, p.length]`, chord of `p`!
          rw [getElem_congr_idx (show i.val = (i.val - 1) + 1 by omega) _ (by omega),
            hcp (i.val - 1) (by omega),
            getElem_congr_idx (show j.val = (j.val - 1) + 1 by omega) _ (by omega),
            hcp (j.val - 1) (by omega)] at hadj
          exact hpch (i.val - 1) (j.val - 1) (by omega) (by omega) (by omega) hadj

/-! ### Section 6: 3-case strong induction realizing any `{K₅, H₆}`-free chordal graph -/

/-- Helper: any clique of size `≥ 5` yields `HasInducedK5 G`. -/
private lemma hasInducedK5_of_clique_ge5 {n : Nat} {G : SimpleGraph (Fin n)} {K : Finset (Fin n)}
    (hcard : 5 ≤ K.card) (hclique : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    HasInducedK5 G := by
  classical
  have h5 : ∃ T ⊆ K, T.card = 5 := Finset.exists_subset_card_eq hcard
  rcases h5 with ⟨T, hTK, hTcard⟩
  let e : Fin 5 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨fun i => (e i).val, fun i j hEq => e.injective (Subtype.ext hEq), fun i j hij => ?_⟩
  exact hclique _ (hTK (e i).property) _ (hTK (e j).property) (fun h => hij (e.injective (Subtype.ext h)))

open Classical in
/-- Helper: extract a connected component of `G[A]` containing `z₀ ∈ A`. -/
private lemma component_props {n : Nat} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {z₀ : Fin n}
    (hz₀ : z₀ ∈ A) :
    let C := A.filter (fun z => ReachIn G A z₀ z)
    z₀ ∈ C ∧ C ⊆ A ∧
    (∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v) ∧
    (∀ u ∈ C, ∀ v ∈ A, v ∉ C → ¬ G.Adj u v) := by
  intro C
  have hsub : C ⊆ A := Finset.filter_subset _ _
  refine ⟨Finset.mem_filter.mpr ⟨hz₀, reachIn_refl hz₀⟩, hsub, ?_, ?_⟩
  · have hfrom0 : ∀ z ∈ C, ReachIn G C z₀ z := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨p, hpW, hph, hpl⟩
      refine ⟨p, ⟨hpW.1, fun t ht => Finset.mem_filter.mpr ⟨hpW.2.1 t ht, ?_⟩, hpW.2.2⟩, hph, hpl⟩
      rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
      have htl : (p.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
      refine ⟨p.take (idx + 1), ⟨by intro h; simp [h] at htl,
        fun r hr => hpW.2.1 r (List.mem_of_mem_take hr), hpW.2.2.take (idx + 1)⟩, ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take,
          getElem_zero_of_head? hph (by omega)]
      · rw [List.getLast?_eq_getElem?, htl, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega), List.getElem_take]
    intro u hu v hv
    exact reachIn_trans (reachIn_symm (hfrom0 u hu)) (hfrom0 v hv)
  · intro u hu v hv hvC hadj
    exact hvC (Finset.mem_filter.mpr ⟨hv,
      reachIn_trans (Finset.mem_filter.mp hu).2 (reachIn_of_adj (hsub hu) hv hadj)⟩)

/-- Every induced subgraph `G[U]` of a `{K₅, H₆}`-free chordal graph admits a binary subspace
realization of any rational full polymatroid `h`. -/
theorem realize_induced {n : Nat} (G : SimpleGraph (Fin n))
    (hchord : IsChordal G) (hK5 : ¬ HasInducedK5 G) (hH6 : ¬ HasInducedH6 G)
    {h : Finset (Fin n) → ℚ} (hh : IsRatPolymatroid h) :
    ∀ U : Finset (Fin n), Nonempty (BinRealization G U h) := by
  classical
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    -- Case 1: `U` is a clique (then `U.card ≤ 4` since `¬ HasInducedK5 G`).
    by_cases hUclique : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v
    · have hle4 : U.card ≤ 4 := by
        by_contra hgt; exact hK5 (hasInducedK5_of_clique_ge5 (by omega) hUclique)
      by_cases hle2 : U.card ≤ 2
      · exact realize_card_le2 G U hh hle2
      · by_cases h3 : U.card = 3
        · rcases Finset.card_eq_three.mp h3 with ⟨v0, v1, v2, h01, h02, h12, rfl⟩
          have hbook := realize_book G v0 v1 v2 h01 h02 h12 ∅ (by simp) (by simp) (by simp)
            (fun _ hx => by simp at hx) hh
          simpa using hbook
        · have h4 : U.card = 4 := by omega
          rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨d, hdU⟩
          have h3' : (U.erase d).card = 3 := by rw [Finset.card_erase_of_mem hdU, h4]
          rcases Finset.card_eq_three.mp h3' with ⟨v0, v1, v2, h01, h02, h12, hEq3⟩
          have hd0 : v0 ≠ d := fun h => by
            have := h ▸ (hEq3 ▸ Finset.mem_insert_self v0 {v1, v2}); exact (Finset.mem_erase.mp this).1 rfl
          have hd1 : v1 ≠ d := fun h => by
            have : v1 ∈ U.erase d := hEq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v1 {v2})
            exact (Finset.mem_erase.mp this).1 h
          have hd2 : v2 ≠ d := fun h => by
            have : v2 ∈ U.erase d := hEq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
            exact (Finset.mem_erase.mp this).1 h
          have hUeq : ({v0, v1, v2} : Finset (Fin n)) ∪ {d} = U := by
            rw [← hEq3, Finset.union_singleton, Finset.insert_erase hdU]
          rw [← hUeq]
          exact realize_book G v0 v1 v2 h01 h02 h12 {d}
            (by simp [hd0]) (by simp [hd1]) (by simp [hd2])
            (fun x hx y hy hadj => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hadj
              exact G.ne_of_adj hadj rfl) hh
    -- Case 2: `U` admits a proper clique separation of size `≤ 2`.
    by_cases hsep2 : ∃ U₁ U₂ : Finset (Fin n),
        U₁ ∪ U₂ = U ∧ U₁.card < U.card ∧ U₂.card < U.card ∧
        (U₁ ∩ U₂).card ≤ 2 ∧
        (∀ u ∈ U₁ ∩ U₂, ∀ v ∈ U₁ ∩ U₂, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ U₁, ∀ v ∈ U₂, u ∉ U₂ → v ∉ U₁ → ¬ G.Adj u v)
    · rcases hsep2 with ⟨U₁, U₂, hUeq, hlt1, hlt2, hIcard, hIcl, hnoC⟩
      rw [← hUeq]
      exact realize_glue_le2
        (ih U₁.card (by omega) U₁ rfl)
        (ih U₂.card (by omega) U₂ rfl)
        hIcard hIcl hnoC
    -- Case 3: `U` is not a clique and has NO clique separator of size `≤ 2`!
    -- Prove that `G[U]` is a single book `{v0, v1, v2} ∪ P`!
    push Not at hUclique
    rcases hUclique with ⟨x, hxU, y, hyU, hxy, hnadj⟩
    rcases minimal_sep_is_clique hchord hxU hyU hxy hnadj with
      ⟨S, hSU, hxS, hyS, hnoReach, hScl, hSfull⟩
    -- Helper: any clique `K ⊆ U` separating a nonempty `C ⊆ U \ K` from some `z ∈ U \ (C ∪ K)`
    -- must have `K.card ≥ 3` (by `¬ hsep2`)!
    have sep_ge3 : ∀ (K C : Finset (Fin n)),
        K ⊆ U → C ⊆ U \ K → C.Nonempty → (∃ z ∈ U \ K, z ∉ C) →
        (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) →
        (∀ u ∈ C, ∀ v ∈ U \ K, v ∉ C → ¬ G.Adj u v) →
        3 ≤ K.card := by
      intro K C hKU hCU hCne ⟨z, hzUK, hzC⟩ hKcl hCsep
      by_contra hlt3
      apply hsep2
      let U₁ := C ∪ K
      let U₂ := U \ C
      have hC_sub_U : C ⊆ U := hCU.trans Finset.sdiff_subset
      have hCK_disj : ∀ u ∈ C, u ∉ K := fun u hu => (Finset.mem_sdiff.mp (hCU hu)).2
      have hUeq : U₁ ∪ U₂ = U := by
        ext w; simp only [U₁, U₂, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((hwC | hwK) | ⟨hwU, _⟩)
          · exact hC_sub_U hwC
          · exact hKU hwK
          · exact hwU
        · intro hwU
          by_cases hwC : w ∈ C
          · exact Or.inl (Or.inl hwC)
          · exact Or.inr ⟨hwU, hwC⟩
      have hInter : U₁ ∩ U₂ = K := by
        ext w; simp only [U₁, U₂, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwC | hwK, _, hnwC⟩
          · exact absurd hwC hnwC
          · exact hwK
        · intro hwK
          exact ⟨Or.inr hwK, hKU hwK, fun hwC => hCK_disj w hwC hwK⟩
      have hlt1 : U₁.card < U.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.union_subset hC_sub_U hKU)]
        refine ⟨z, (Finset.mem_sdiff.mp hzUK).1, ?_⟩
        simp only [Finset.mem_union, not_or]
        exact ⟨hzC, (Finset.mem_sdiff.mp hzUK).2⟩
      have hlt2 : U₂.card < U.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        rcases hCne with ⟨c0, hc0⟩
        exact ⟨c0, hC_sub_U hc0, by simp [hc0]⟩
      refine ⟨U₁, U₂, hUeq, hlt1, hlt2, by rw [hInter]; omega, by rw [hInter]; exact hKcl, ?_⟩
      intro u hu1 v hv2 hnu2 hnv1
      have huC : u ∈ C := by
        rcases Finset.mem_union.mp hu1 with h | h
        · exact h
        · exfalso; apply hnu2; exact Finset.mem_sdiff.mpr ⟨hKU h, fun hc => hCK_disj u hc h⟩
      have hvUK : v ∈ U \ K := by
        have hvU := (Finset.mem_sdiff.mp hv2).1
        refine Finset.mem_sdiff.mpr ⟨hvU, fun hvK => hnv1 (Finset.mem_union_right C hvK)⟩
      have hvC : v ∉ C := (Finset.mem_sdiff.mp hv2).2
      exact hCsep u huC v hvUK hvC
    -- `S` has size exactly 3!
    have hxUS : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
    have hyUS : y ∈ U \ S := Finset.mem_sdiff.mpr ⟨hyU, hyS⟩
    rcases component_props (G := G) hxUS with ⟨hxCx, hCx_sub, hCx_conn, hCx_sep⟩
    have hy_not_Cx : y ∉ (U \ S).filter (fun z => ReachIn G (U \ S) x z) := by
      simp [hnoReach]
    have hS_ge3 : 3 ≤ S.card :=
      sep_ge3 S _ hSU hCx_sub ⟨x, hxCx⟩ ⟨y, hyUS, hy_not_Cx⟩ hScl hCx_sep
    have hS_le3 : S.card ≤ 3 := by
      -- `Cx` is a full component of `S`, so `∃ wx ∈ Cx` adjacent to all of `S`!
      have hCx_full : ∀ s ∈ S, ∃ w ∈ (U \ S).filter (fun z => ReachIn G (U \ S) x z), G.Adj s w := by
        intro s hs; rcases (hSfull s hs).1 with ⟨u, hu, hr, hadj⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hr⟩, hadj⟩
      rcases exists_complete_neighbor_in_full_comp hchord hScl
        (fun u hu => (Finset.mem_sdiff.mp (hCx_sub hu)).2) ⟨x, hxCx⟩ hCx_conn hCx_full with
        ⟨wx, hwxC, hwxS⟩
      by_contra hge4
      have hwx_not_S : wx ∉ S := (Finset.mem_sdiff.mp (hCx_sub hwxC)).2
      have h5card : 5 ≤ (insert wx S).card := by rw [Finset.card_insert_of_notMem hwx_not_S]; omega
      refine hK5 (hasInducedK5_of_clique_ge5 h5card fun u hu v hv huv => ?_)
      rcases Finset.mem_insert.mp hu with rfl | huS
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact absurd rfl huv
        · exact hwxS v hvS
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact (hwxS u huS).symm
        · exact hScl u huS v hvS huv
    have hS_eq3 : S.card = 3 := by omega
    rcases Finset.card_eq_three.mp hS_eq3 with ⟨v0, v1, v2, h01, h02, h12, hSeq⟩
    let P := U \ S
    -- Prove `P` is an independent set (otherwise construct an induced `H₆`)!
    have hPindep : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := by
      intro u huP v hvP hadj_uv
      rcases component_props (G := G) huP with ⟨huC, hC_sub, hC_conn, hC_sep⟩
      set C := P.filter (fun z => ReachIn G P u z)
      have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvP, reachIn_of_adj huP hvP hadj_uv⟩
      -- Pick `z₀ ∈ {x, y} \ C` (cannot have both `x, y ∈ C` since `S` separates `x` and `y`)!
      have hex_out : ∃ z₀ ∈ P, z₀ ∉ C := by
        by_cases hxC : x ∈ C
        · refine ⟨y, hyUS, fun hyC => hnoReach ?_⟩
          exact reachIn_trans (reachIn_symm (Finset.mem_filter.mp hxC).2) (Finset.mem_filter.mp hyC).2
        · exact ⟨x, hxUS, hxC⟩
      rcases hex_out with ⟨z₀, hz₀P, hz₀C⟩
      -- Helper: any component `K` of `P` with an outside vertex in `P \ K` must be full for `S`!
      have comp_full : ∀ (K : Finset (Fin n)), K ⊆ P → K.Nonempty → (∃ z ∈ P, z ∉ K) →
          (∀ a ∈ K, ∀ b ∈ P, b ∉ K → ¬ G.Adj a b) →
          ∀ s ∈ S, ∃ w ∈ K, G.Adj s w := by
        intro K hKP hKne ⟨z, hzP, hzK⟩ hKsep
        let SK := S.filter (fun s => ∃ w ∈ K, G.Adj s w)
        have hSK_sub_S : SK ⊆ S := Finset.filter_subset _ _
        have hSK_ge3 : 3 ≤ SK.card := by
          refine sep_ge3 SK K (hSK_sub_S.trans hSU)
            (fun a ha => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hKP ha)).1,
              fun h => (Finset.mem_sdiff.mp (hKP ha)).2 (hSK_sub_S h)⟩)
            hKne ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzP).1,
              fun h => (Finset.mem_sdiff.mp hzP).2 (hSK_sub_S h)⟩, hzK⟩
            (fun a ha b hb hab => hScl a (hSK_sub_S ha) b (hSK_sub_S hb) hab)
            (fun a ha b hbUK hbK hab => ?_)
          have hbU := (Finset.mem_sdiff.mp hbUK).1
          have hbSK := (Finset.mem_sdiff.mp hbUK).2
          by_cases hbS : b ∈ S
          · exact hbSK (Finset.mem_filter.mpr ⟨hbS, a, ha, hab.symm⟩)
          · exact hKsep a ha b (Finset.mem_sdiff.mpr ⟨hbU, hbS⟩) hbK hab
        have hSK_eq_S : SK = S := Finset.eq_of_subset_of_card_le hSK_sub_S (by omega)
        intro s hsS
        rw [← hSK_eq_S] at hsS
        exact (Finset.mem_filter.mp hsS).2
      -- Both `C` and the component `C'` of `z₀` in `P` are full components of `S`!
      have hC_full := comp_full C hC_sub ⟨u, huC⟩ ⟨z₀, hz₀P, hz₀C⟩ hC_sep
      rcases exists_complete_neighbor_in_full_comp hchord hScl
        (fun a ha => (Finset.mem_sdiff.mp (hC_sub ha)).2) ⟨u, huC⟩ hC_conn hC_full with
        ⟨w, hwC, hwS⟩
      rcases component_props (G := G) hz₀P with ⟨hz₀C', hC'_sub, hC'_conn, hC'_sep⟩
      set C' := P.filter (fun z => ReachIn G P z₀ z)
      have hC'_disj_C : ∀ a ∈ C', a ∉ C := by
        intro a haC' haC
        exact hz₀C (Finset.mem_filter.mpr ⟨hz₀P,
          reachIn_trans (Finset.mem_filter.mp haC).2 (reachIn_symm (Finset.mem_filter.mp haC').2)⟩)
      have hC'_full := comp_full C' hC'_sub ⟨z₀, hz₀C'⟩ ⟨u, huP, fun huC' => hC'_disj_C u huC' huC⟩ hC'_sep
      rcases exists_complete_neighbor_in_full_comp hchord hScl
        (fun a ha => (Finset.mem_sdiff.mp (hC'_sub ha)).2) ⟨z₀, hz₀C'⟩ hC'_conn hC'_full with
        ⟨u', hu'C', hu'S⟩
      -- Since `u, v ∈ C` and `u ≠ v` (`G.Adj u v`), `C.erase w` is nonempty!
      have hCe_ne : (C.erase w).Nonempty := by
        by_cases huw : u = w
        · exact ⟨v, Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hadj_uv (huw.trans h.symm), hvC⟩⟩
        · exact ⟨u, Finset.mem_erase.mpr ⟨huw, huC⟩⟩
      rcases hCe_ne with ⟨d₀, hd₀⟩
      rcases component_props (G := G) hd₀ with ⟨hd₀D, hD_sub, hD_conn, hD_sep⟩
      set D := (C.erase w).filter (fun z => ReachIn G (C.erase w) d₀ z)
      -- Let `K4 := insert w S` and `T := K4.filter (fun z => ∃ d ∈ D, G.Adj z d)`!
      let K4 := insert w S
      have hw_not_S : w ∉ S := (Finset.mem_sdiff.mp (hC_sub hwC)).2
      have hK4_card : K4.card = 4 := by rw [Finset.card_insert_of_notMem hw_not_S, hS_eq3]
      have hK4_cl : ∀ a ∈ K4, ∀ b ∈ K4, a ≠ b → G.Adj a b := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact absurd rfl hab
          · exact hwS b hbS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact (hwS a haS).symm
          · exact hScl a haS b hbS hab
      let T := K4.filter (fun z => ∃ d ∈ D, G.Adj z d)
      have hT_sub : T ⊆ K4 := Finset.filter_subset _ _
      have hK4_sub_U : K4 ⊆ U := Finset.insert_subset (Finset.mem_sdiff.mp (hC_sub hwC)).1 hSU
      have hD_sub_C : D ⊆ C := hD_sub.trans (Finset.erase_subset w C)
      have hD_disj_K4 : ∀ a ∈ D, a ∉ K4 := by
        intro a haD haK4
        rcases Finset.mem_insert.mp haK4 with rfl | haS
        · exact (Finset.mem_erase.mp (hD_sub haD)).1 rfl
        · exact (Finset.mem_sdiff.mp (hC_sub (hD_sub_C haD))).2 haS
      have hD_sep_U : ∀ a ∈ D, ∀ b ∈ U \ T, b ∉ D → ¬ G.Adj a b := by
        intro a haD b hbUT hbD hab
        have hbU := (Finset.mem_sdiff.mp hbUT).1
        have hbT := (Finset.mem_sdiff.mp hbUT).2
        by_cases hbK4 : b ∈ K4
        · exact hbT (Finset.mem_filter.mpr ⟨hbK4, a, haD, hab.symm⟩)
        · have hbP : b ∈ P := Finset.mem_sdiff.mpr ⟨hbU, fun h => hbK4 (Finset.mem_insert_of_mem h)⟩
          have hbC : b ∈ C := by
            by_contra hnbC; exact hC_sep a (hD_sub_C haD) b hbP hnbC hab
          have hbw : b ≠ w := fun h => hbK4 (h ▸ Finset.mem_insert_self w S)
          exact hD_sep a haD b (Finset.mem_erase.mpr ⟨hbw, hbC⟩) hbD hab
      -- `T` separates `D` from `u' ∈ C' ⊆ U \ (D ∪ T)`, so `3 ≤ T.card`!
      have hu'_not_T : u' ∉ T := fun h => by
        rcases Finset.mem_insert.mp (hT_sub h) with rfl | hu'S'
        · exact hC'_disj_C u' hu'C' hwC
        · exact (Finset.mem_sdiff.mp (hC'_sub hu'C')).2 hu'S'
      have hu'_not_D : u' ∉ D := fun h => hC'_disj_C u' hu'C' (hD_sub_C h)
      have hT_ge3 : 3 ≤ T.card :=
        sep_ge3 T D (hT_sub.trans hK4_sub_U)
          (fun a ha => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hC_sub (hD_sub_C ha))).1,
            fun h => hD_disj_K4 a ha (hT_sub h)⟩)
          ⟨d₀, hd₀D⟩
          ⟨u', Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hC'_sub hu'C')).1, hu'_not_T⟩, hu'_not_D⟩
          (fun a ha b hb hab => hK4_cl a (hT_sub ha) b (hT_sub hb) hab)
          hD_sep_U
      -- By full-component lemma, `∃ d ∈ D` adjacent to all of `T`!
      rcases exists_complete_neighbor_in_full_comp hchord
        (fun a ha b hb hab => hK4_cl a (hT_sub ha) b (hT_sub hb) hab)
        (fun a haD haT => hD_disj_K4 a haD (hT_sub haT))
        ⟨d₀, hd₀D⟩ hD_conn (fun t ht => (Finset.mem_filter.mp ht).2) with ⟨d, hdD, hdT⟩
      -- If `T.card = 4`, `insert d T` is a `K₅`!
      have hT_le3 : T.card ≤ 3 := by
        by_contra hge4
        have hd_not_T : d ∉ T := fun h => hD_disj_K4 d hdD (hT_sub h)
        have h5 : 5 ≤ (insert d T).card := by rw [Finset.card_insert_of_notMem hd_not_T]; omega
        refine hK5 (hasInducedK5_of_clique_ge5 h5 fun a ha b hb hab => ?_)
        rcases Finset.mem_insert.mp ha with rfl | haT
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact absurd rfl hab
          · exact hdT b hbT
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact (hdT a haT).symm
          · exact hK4_cl a (hT_sub haT) b (hT_sub hbT) hab
      have hT_eq3 : T.card = 3 := by omega
      -- Moreover `w ∈ T` (shortest path in `C` from `d₀` to `w` enters `w` from `D`)!
      have hwT : w ∈ T := by
        rcases exists_chordless_path (hC_conn d₀ (Finset.mem_of_mem_erase hd₀) w hwC) with
          ⟨q, hqW, hqh, hql, hqnd, _⟩
        have hqlen : 2 ≤ q.length := by
          cases q with
          | nil => exact absurd rfl hqW.1
          | cons a as =>
            cases as with
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hqh
              simp only [List.getLast?_singleton, Option.some.injEq] at hql
              exact absurd (hql.symm.trans hqh) (Finset.ne_of_mem_erase hd₀).symm
            | cons _ _ => simp
        have hqL : q[q.length - 1]'(by omega) = w := getElem_last_of_getLast? hql (by omega)
        have hq0 : q[0]'(by omega) = d₀ := getElem_zero_of_head? hqh (by omega)
        -- `q.dropLast` stays in `C.erase w` (by `q.Nodup`), so its last vertex `q[q.length - 2]` lies in `D` and is adjacent to `w`!
        have hqDL_mem : ∀ z ∈ q.dropLast, z ∈ C.erase w := by
          intro z hz
          rcases List.getElem_of_mem hz with ⟨idx, hidx, hqz⟩
          rw [List.length_dropLast] at hidx
          rw [List.getElem_dropLast] at hqz
          refine Finset.mem_erase.mpr ⟨?_, hqW.2.1 z (List.mem_of_mem_dropLast hz)⟩
          intro hzw; rw [hzw, ← hqL] at hqz
          have := nodup_getElem_inj hqnd (by omega) (by omega) hqz; omega
        have hprev_D : q[q.length - 2]'(by omega) ∈ D := by
          have hdl : q.dropLast.length = q.length - 1 := List.length_dropLast
          refine Finset.mem_filter.mpr ⟨hqDL_mem _ (by
            rw [List.mem_iff_getElem]
            exact ⟨q.length - 2, by rw [hdl]; omega, by rw [List.getElem_dropLast]⟩), ?_⟩
          refine ⟨q.dropLast, ⟨by intro h; simp [h] at hdl; omega,
            hqDL_mem, hqW.2.2.dropLast⟩, ?_, ?_⟩
          · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
              List.getElem_dropLast, hq0]
          · rw [List.getLast?_eq_getElem?, hdl,
              List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
            have : q.length - 1 - 1 = q.length - 2 := by omega
            simp [this]
        have hadj_w : G.Adj w (q[q.length - 2]'(by omega)) := by
          have := isChain_adj_getElem hqW.2.2 (i := q.length - 2) (by omega)
          rw [getElem_congr_idx (show q.length - 2 + 1 = q.length - 1 by omega) _ (by omega), hqL] at this
          exact this.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self w S, _, hprev_D, hadj_w⟩
      -- Since `T ⊂ K4` with `|K4| = 4`, `|T| = 3`, `w ∈ T`, `K4 \ T` has one element `a ∈ S`,
      -- and `S \ {a} = {c1, c2}` gives `T = {w, c1, c2}`!
      have hKT_card : (K4 \ T).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hK4_card, hT_eq3]
      rcases Finset.card_eq_one.mp hKT_card with ⟨a, haKT⟩
      have haK4 : a ∈ K4 := (Finset.mem_sdiff.mp (haKT ▸ Finset.mem_singleton_self a)).1
      have haT : a ∉ T := (Finset.mem_sdiff.mp (haKT ▸ Finset.mem_singleton_self a)).2
      have haw : a ≠ w := fun h => haT (h ▸ hwT)
      have haS : a ∈ S := by
        rcases Finset.mem_insert.mp haK4 with rfl | h
        · exact absurd rfl haw
        · exact h
      have hSa_card : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS, hS_eq3]
      rcases Finset.card_eq_two.mp hSa_card with ⟨c1, c2, hc12, hSa_eq⟩
      have hc1S : c1 ∈ S := Finset.mem_of_mem_erase (hSa_eq ▸ Finset.mem_insert_self c1 {c2})
      have hc2S : c2 ∈ S := Finset.mem_of_mem_erase (hSa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c2))
      have hc1a : c1 ≠ a := Finset.ne_of_mem_erase (hSa_eq ▸ Finset.mem_insert_self c1 {c2})
      have hc2a : c2 ≠ a := Finset.ne_of_mem_erase (hSa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c2))
      have hc1T : c1 ∈ T := by
        by_contra hnc1
        have : c1 ∈ K4 \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hc1S, hnc1⟩
        rw [haKT, Finset.mem_singleton] at this; exact hc1a this
      have hc2T : c2 ∈ T := by
        by_contra hnc2
        have : c2 ∈ K4 \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hc2S, hnc2⟩
        rw [haKT, Finset.mem_singleton] at this; exact hc2a this
      -- Now `![a, w, c1, c2, u', d]` is an exact induced `H₆`!
      let g : Fin 6 → Fin n := ![a, w, c1, c2, u', d]
      have hd_not_a : ¬ G.Adj a d := fun h => haT (Finset.mem_filter.mpr ⟨haK4, d, hdD, h⟩)
      have hu'_not_w : ¬ G.Adj u' w := fun h => hC'_sep u' hu'C' w (hC_sub hwC) (fun hwC' => hC'_disj_C w hwC' hwC) h
      have hu'_not_d : ¬ G.Adj u' d := fun h => hC'_sep u' hu'C' d (hC_sub (hD_sub_C hdD)) (fun hdC' => hC'_disj_C d hdC' (hD_sub_C hdD)) h
      have hginj : Function.Injective g := by
        have hw_c1 : w ≠ c1 := fun h => hw_not_S (h ▸ hc1S)
        have hw_c2 : w ≠ c2 := fun h => hw_not_S (h ▸ hc2S)
        have hu'_S : ∀ s ∈ S, u' ≠ s := fun s hs h => (Finset.mem_sdiff.mp (hC'_sub hu'C')).2 (h ▸ hs)
        have hd_S : ∀ s ∈ S, d ≠ s := fun s hs h => hD_disj_K4 d hdD (h ▸ Finset.mem_insert_of_mem hs)
        have hu'_w : u' ≠ w := fun h => hC'_disj_C u' hu'C' (h ▸ hwC)
        have hd_w : d ≠ w := fun h => hD_disj_K4 d hdD (h ▸ Finset.mem_insert_self w S)
        have hu'_d : u' ≠ d := fun h => hC'_disj_C u' hu'C' (h ▸ hD_sub_C hdD)
        intro i j hEq
        fin_cases i <;> fin_cases j <;> simp [g] at hEq ⊢
        all_goals first
          | exact absurd hEq haw | exact absurd hEq.symm haw
          | exact absurd hEq hc1a.symm | exact absurd hEq.symm hc1a.symm
          | exact absurd hEq hc2a.symm | exact absurd hEq.symm hc2a.symm
          | exact absurd hEq hc12 | exact absurd hEq.symm hc12
          | exact absurd hEq hw_c1 | exact absurd hEq.symm hw_c1
          | exact absurd hEq hw_c2 | exact absurd hEq.symm hw_c2
          | exact absurd hEq (hu'_S a haS).symm | exact absurd hEq (hu'_S a haS)
          | exact absurd hEq (hu'_S c1 hc1S).symm | exact absurd hEq (hu'_S c1 hc1S)
          | exact absurd hEq (hu'_S c2 hc2S).symm | exact absurd hEq (hu'_S c2 hc2S)
          | exact absurd hEq (hd_S a haS).symm | exact absurd hEq (hd_S a haS)
          | exact absurd hEq (hd_S c1 hc1S).symm | exact absurd hEq (hd_S c1 hc1S)
          | exact absurd hEq (hd_S c2 hc2S).symm | exact absurd hEq (hd_S c2 hc2S)
          | exact absurd hEq hu'_w.symm | exact absurd hEq hu'_w
          | exact absurd hEq hd_w.symm | exact absurd hEq hd_w
          | exact absurd hEq hu'_d | exact absurd hEq.symm hu'_d
      apply hH6
      refine ⟨g, hginj, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [g, H6Adj]
      all_goals first
        | exact hd_not_a | exact fun h => hd_not_a h.symm
        | exact hu'_not_w | exact fun h => hu'_not_w h.symm
        | exact hu'_not_d | exact fun h => hu'_not_d h.symm
        | exact hK4_cl a haK4 w (Finset.mem_insert_self w S) haw
        | exact (hK4_cl a haK4 w (Finset.mem_insert_self w S) haw).symm
        | exact hScl a haS c1 hc1S hc1a.symm | exact hScl c1 hc1S a haS hc1a
        | exact hScl a haS c2 hc2S hc2a.symm | exact hScl c2 hc2S a haS hc2a
        | exact hScl c1 hc1S c2 hc2S hc12 | exact hScl c2 hc2S c1 hc1S hc12.symm
        | exact hwS c1 hc1S | exact (hwS c1 hc1S).symm
        | exact hwS c2 hc2S | exact (hwS c2 hc2S).symm
        | exact hu'S a haS | exact (hu'S a haS).symm
        | exact hu'S c1 hc1S | exact (hu'S c1 hc1S).symm
        | exact hu'S c2 hc2S | exact (hu'S c2 hc2S).symm
        | exact hdT w hwT | exact (hdT w hwT).symm
        | exact hdT c1 hc1T | exact (hdT c1 hc1T).symm
        | exact hdT c2 hc2T | exact (hdT c2 hc2T).symm
    -- Now `U = {v0, v1, v2} ∪ P` is a book with `P` independent and disjoint from `S`!
    have hUP : ({v0, v1, v2} : Finset (Fin n)) ∪ P = U := by
      rw [← hSeq, Finset.union_sdiff_of_subset hSU]
    rw [← hUP]
    exact realize_book G v0 v1 v2 h01 h02 h12 P
      (fun h => (Finset.mem_sdiff.mp h).2 (by rw [hSeq]; simp))
      (fun h => (Finset.mem_sdiff.mp h).2 (by rw [hSeq]; simp))
      (fun h => (Finset.mem_sdiff.mp h).2 (by rw [hSeq]; simp))
      hPindep hh

/-- Positive direction of the chordal pairwise-entropy classification: if `G` is chordal and
contains neither `K₅` nor `H₆` as an induced subgraph, then `P(G) ⊆ E(G)`. -/
theorem pairPolymatroid_sub_pairEntropyClosure {n : Nat} {G : SimpleGraph (Fin n)}
    (hchord : IsChordal G) (hK5 : ¬ HasInducedK5 G) (hH6 : ¬ HasInducedH6 G)
    (f : Finset (Fin n) → ℝ) (hf : InPairPolymatroid G f) :
    InPairEntropyClosure G f := by
  rcases hf with ⟨h, hh, hagree⟩
  intro ε hε
  rcases exists_rat_polymatroid_approx hh (show 0 < ε / 2 by linarith) with ⟨q, hqpoly, hqclose⟩
  have hR := realize_induced G hchord hK5 hH6 hqpoly Finset.univ
  have hqE := realization_to_entropy_closure hR
  rcases hqE (ε / 2) (by linarith) with ⟨m, p, X, hp, happrox⟩
  refine ⟨m, p, X, hp, fun S hobs => ?_⟩
  have h1 := happrox S hobs
  have h2 := hqclose S
  rw [hagree S hobs] at h2
  have htri : |subsetEntropy p X S - f S| ≤
      |subsetEntropy p X S - (q S : ℝ)| + |(q S : ℝ) - f S| := abs_sub_le _ _ _
  linarith

end ChordalPairEntropy
