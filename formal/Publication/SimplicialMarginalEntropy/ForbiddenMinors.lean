import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Publication.ChordalPairEntropy.EntropyCore
import Publication.GraphMinorPairEntropy.ForbiddenMinors
import Publication.SimplicialMarginalEntropy.Spec

namespace SimplicialMarginalEntropy

open scoped BigOperators
open Filter Topology

/-! ### Exact definitional bridges to `ChordalPairEntropy` and `GraphMinorPairEntropy` -/

lemma isPolymatroid_iff_chordal {n : Nat} {h : Finset (Fin n) → ℝ} :
    IsPolymatroid h ↔ ChordalPairEntropy.IsPolymatroid h := Iff.rfl

lemma isProbDist_iff_chordal {m : Nat} {p : Fin m → ℝ} :
    IsProbDist p ↔ ChordalPairEntropy.IsProbDist p := Iff.rfl

lemma subsetEntropy_eq_chordal {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) :
    subsetEntropy p X S = ChordalPairEntropy.subsetEntropy p X S := rfl

lemma subsetEntropy_eq_graph {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) :
    subsetEntropy p X S = GraphMinorPairEntropy.subsetEntropy p X S := rfl

/-! ### Closure inclusion `E(M) ⊆ P(M)` via compactness -/

/-- Every scenario entropy-closure point lies in the scenario Shannon polymatroid cone. -/
theorem scenarioEntropyClosure_sub_scenarioPolymatroid {n : Nat}
    (M : Finset (Finset (Fin n))) (hM : IsMarginalScenario M)
    (f : Finset (Fin n) → ℝ) (hf : InScenarioEntropyClosure M f) :
    InScenarioPolymatroid M f := by
  classical
  have hseq : ∀ k : ℕ, ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧ ∀ S ∈ M, |subsetEntropy p X S - f S| < 1 / ((k : ℝ) + 1) :=
    fun k => hf (1 / ((k : ℝ) + 1)) (by positivity)
  choose m p X hp hclose using hseq
  -- Zero out unobserved vertices `{v} ∉ M` without changing any `S ∈ M`!
  let X' : ∀ k : ℕ, Fin n → Fin (m k) → Nat := fun k v ω =>
    if ({v} : Finset (Fin n)) ∈ M then X k v ω else 0
  have hX'_eq : ∀ k (S : Finset (Fin n)), S ∈ M →
      subsetEntropy (p k) (X' k) S = subsetEntropy (p k) (X k) S := by
    intro k S hSM
    have hobs : restrictObs (X' k) S = restrictObs (X k) S := by
      funext ω v
      by_cases hv : v ∈ S
      · have hsing : ({v} : Finset (Fin n)) ∈ M :=
          hM {v} S (Finset.singleton_subset_iff.mpr hv) hSM
        simp [restrictObs, X', hv, hsing]
      · simp [restrictObs, hv]
    simp only [subsetEntropy, hobs]
  have hX'_unobs : ∀ k (v : Fin n), ({v} : Finset (Fin n)) ∉ M →
      subsetEntropy (p k) (X' k) {v} = 0 := by
    intro k v hv
    have hconst : restrictObs (X' k) {v} = restrictObs (X' k) ∅ := by
      funext ω w
      by_cases hw : w = v
      · subst hw; simp [restrictObs, X', hv]
      · simp [restrictObs, hw]
    have h1 : subsetEntropy (p k) (X' k) {v} = subsetEntropy (p k) (X' k) ∅ := by
      simp only [subsetEntropy, hconst]
    rw [h1, subsetEntropy_eq_chordal]
    exact ChordalPairEntropy.subsetEntropy_empty (hp k) (X' k)
  let h : ℕ → Finset (Fin n) → ℝ := fun k => subsetEntropy (p k) (X' k)
  let B : ℝ := ∑ v : Fin n, (|f {v}| + 1)
  have hB_mem : ∀ k : ℕ, h k ∈ Set.pi Set.univ (fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) B) := by
    intro k S _
    have hpoly : ChordalPairEntropy.IsPolymatroid (h k) :=
      ChordalPairEntropy.subsetEntropy_isPolymatroid (hp k) (X' k)
    refine ⟨ChordalPairEntropy.polymatroid_nonneg hpoly S, ?_⟩
    calc h k S ≤ ∑ v ∈ S, h k {v} := ChordalPairEntropy.polymatroid_le_sum_singletons hpoly S
      _ ≤ ∑ v ∈ S, (|f {v}| + 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : ({v} : Finset (Fin n)) ∈ M
          · have hc := hclose k {v} hv
            rw [← hX'_eq k {v} hv] at hc
            have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            have h2 := (abs_lt.mp hc).2
            have h3 := le_abs_self (f {v})
            dsimp only [h]; linarith
          · dsimp only [h]; rw [hX'_unobs k v hv]; positivity
      _ ≤ ∑ v : Fin n, (|f {v}| + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => ?_
          positivity
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  rcases hcomp.tendsto_subseq hB_mem with ⟨hlim, _, φ, hφ_mono, hφ_lim⟩
  have hpt : ∀ S : Finset (Fin n), Tendsto (fun k => h (φ k) S) atTop (𝓝 (hlim S)) := fun S =>
    (continuous_apply S).continuousAt.tendsto.comp hφ_lim
  refine ⟨hlim, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hzero : ∀ k, h (φ k) ∅ = 0 := fun k =>
      ChordalPairEntropy.subsetEntropy_empty (hp (φ k)) (X' (φ k))
    have ht0 : Tendsto (fun k => h (φ k) ∅) atTop (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpt ∅) ht0
  · intro S T hST
    exact le_of_tendsto_of_tendsto (hpt S) (hpt T)
      (Eventually.of_forall fun k => ChordalPairEntropy.subsetEntropy_mono (hp (φ k)) (X' (φ k)) hST)
  · intro S T
    exact le_of_tendsto_of_tendsto ((hpt (S ∪ T)).add (hpt (S ∩ T)))
      ((hpt S).add (hpt T))
      (Eventually.of_forall fun k => ChordalPairEntropy.subsetEntropy_submod (hp (φ k)) (X' (φ k)) S T)
  · intro S hSM
    have hdist : Tendsto (fun k => h (φ k) S) atTop (𝓝 (f S)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have h1 := hclose (φ k) S hSM
      rw [← hX'_eq (φ k) S hSM] at h1
      have hφge : k ≤ φ k := hφ_mono.id_le k
      have hK_lt : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : (1 : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        have h3 : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk hφge
        nlinarith
      exact lt_trans h1 hK_lt
    exact tendsto_nhds_unique (hpt S) hdist

/-! ### Minor-closedness of `E(M) = P(M)` for arbitrary-dimension simplicial complexes -/

/-- Drop a walk prefix to start at the first occurrence of a repeated vertex, producing a
duplicate-free walk inside the same support (reused for walk length `≤ n`). -/
private def walkDrop {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v) (x : Fin n), x ∈ p.support →
      { q : G.Walk x v // q.length ≤ p.length ∧ ∀ z ∈ q.support, z ∈ p.support }
  | _, _, .nil, _, hx => by
    have hEq : _ = _ := List.mem_singleton.mp (by simpa using hx)
    subst hEq
    exact ⟨.nil, le_rfl, fun z hz => hz⟩
  | u, _, .cons hadj p', x, hx => by
    by_cases hxu : x = u
    · subst hxu
      exact ⟨.cons hadj p', le_rfl, fun z hz => hz⟩
    · have hx' : x ∈ p'.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        exact hx.resolve_left hxu
      rcases walkDrop p' x hx' with ⟨q, hlen, hsub⟩
      exact ⟨q, le_trans hlen (Nat.le_succ _),
        fun z hz => by simp [SimpleGraph.Walk.support_cons, hsub z hz]⟩

private lemma walk_exists_nodup {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.support.Nodup ∧ ∀ z ∈ q.support, z ∈ p.support := by
  suffices ∀ (k : Nat) {u v : Fin n} (p : G.Walk u v), p.length ≤ k →
      ∃ q : G.Walk u v, q.support.Nodup ∧ ∀ z ∈ q.support, z ∈ p.support from
    this p.length p le_rfl
  intro k
  induction k with
  | zero =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp, fun z hz => hz⟩
    | cons _ _ => simp at hp
  | succ k ih =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp, fun z hz => hz⟩
    | @cons u w v hadj p' =>
      by_cases hu : u ∈ p'.support
      · rcases walkDrop p' u hu with ⟨q0, hlen0, hsub0⟩
        have hq0_le : q0.length ≤ k := by simp at hp; omega
        rcases ih q0 hq0_le with ⟨q, hnd, hsub⟩
        exact ⟨q, hnd, fun z hz => by simp [SimpleGraph.Walk.support_cons, hsub0 z (hsub z hz)]⟩
      · have hp'_le : p'.length ≤ k := by simp at hp; omega
        rcases ih p' hp'_le with ⟨q', hnd', hsub'⟩
        refine ⟨.cons hadj q', ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨fun hmem => hu (hsub' u hmem), hnd'⟩
        · intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact by simp [SimpleGraph.Walk.support_cons]
          · exact by simp [SimpleGraph.Walk.support_cons, hsub' z hz']

/-- Replacing one element `u` by `v` inside a joint entropy `H(insert u S)` changes the entropy
by at most `D`, whenever `H({u, v}) - H({u}) ≤ D` and `H({u, v}) - H({v}) ≤ D`. -/
private lemma abs_sub_insert_le {n : Nat} {H : Finset (Fin n) → ℝ} (hH : IsPolymatroid H)
    (S : Finset (Fin n)) (u v : Fin n) (D : ℝ)
    (h1 : H {u, v} - H {u} ≤ D) (h2 : H {u, v} - H {v} ≤ D) :
    |H (insert u S) - H (insert v S)| ≤ D := by
  have hsub_u : H (insert u (insert v S)) - H (insert u S) ≤ D := by
    have hsm := hH.2.2 {u, v} (insert u S)
    have hunion : ({u, v} : Finset (Fin n)) ∪ insert u S = insert u (insert v S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hinter : ({u} : Finset (Fin n)) ⊆ ({u, v} : Finset (Fin n)) ∩ insert u S := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; simp
    have hmono := hH.2.1 _ _ hinter
    rw [hunion] at hsm; linarith
  have hsub_v : H (insert u (insert v S)) - H (insert v S) ≤ D := by
    have hsm := hH.2.2 {u, v} (insert v S)
    have hunion : ({u, v} : Finset (Fin n)) ∪ insert v S = insert u (insert v S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hinter : ({v} : Finset (Fin n)) ⊆ ({u, v} : Finset (Fin n)) ∩ insert v S := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; simp
    have hmono := hH.2.1 _ _ hinter
    rw [hunion] at hsm; linarith
  have hm1 : H (insert u S) ≤ H (insert u (insert v S)) :=
    hH.2.1 _ _ (by intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto)
  have hm2 : H (insert v S) ≤ H (insert u (insert v S)) :=
    hH.2.1 _ _ (Finset.subset_insert u _)
  rw [abs_le]
  constructor <;> linarith

/-- Replacing an entire subset `A.image r` by `A.image g` inside `H(· ∪ T)` changes the entropy
by at most `A.card * D`. -/
private lemma abs_sub_image_union_le {n k : Nat} {H : Finset (Fin n) → ℝ} (hH : IsPolymatroid H)
    (A : Finset (Fin k)) (r g : Fin k → Fin n) (D : ℝ)
    (hstep : ∀ w ∈ A, H {r w, g w} - H {r w} ≤ D ∧ H {r w, g w} - H {g w} ≤ D) :
    ∀ T : Finset (Fin n),
      |H (A.image r ∪ T) - H (A.image g ∪ T)| ≤ (A.card : ℝ) * D := by
  classical
  induction A using Finset.induction_on with
  | empty => intro T; simp
  | @insert a s ha ih =>
    intro T
    have hstep_s : ∀ w ∈ s, H {r w, g w} - H {r w} ≤ D ∧ H {r w, g w} - H {g w} ≤ D :=
      fun w hw => hstep w (Finset.mem_insert_of_mem hw)
    have hstep_a := hstep a (Finset.mem_insert_self a s)
    have h1 : |H (insert (r a) (s.image r ∪ T)) - H (insert (g a) (s.image r ∪ T))| ≤ D :=
      abs_sub_insert_le hH (s.image r ∪ T) (r a) (g a) D hstep_a.1 hstep_a.2
    have h2 : |H (s.image r ∪ insert (g a) T) - H (s.image g ∪ insert (g a) T)| ≤ (s.card : ℝ) * D :=
      ih hstep_s (insert (g a) T)
    have heq1 : (insert a s).image r ∪ T = insert (r a) (s.image r ∪ T) := by
      rw [Finset.image_insert, Finset.insert_union]
    have heq2 : (insert a s).image g ∪ T = s.image g ∪ insert (g a) T := by
      rw [Finset.image_insert, Finset.insert_union, Finset.union_insert]
    have heq3 : insert (g a) (s.image r ∪ T) = s.image r ∪ insert (g a) T := by
      rw [Finset.union_insert]
    rw [heq1, heq2, Finset.card_insert_of_notMem ha]
    push_cast
    have htri := abs_sub_le (H (insert (r a) (s.image r ∪ T)))
      (H (insert (g a) (s.image r ∪ T))) (H (s.image g ∪ insert (g a) T))
    rw [heq3] at htri h1
    linarith

/-- Walk-chaining bound on a polymatroid: if `H({x, y}) - H({x}) ≤ 2δ` and `H({x, y}) - H({y}) ≤ 2δ`
for every step `x - y` along a walk `q : G.Walk u v`, then `H({u, v}) - H({u}) ≤ 2 * q.length * δ`. -/
private lemma walk_cond_le {n : Nat} {G : SimpleGraph (Fin n)} {H : Finset (Fin n) → ℝ}
    (hH : IsPolymatroid H) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {u v : Fin n} (q : G.Walk u v),
      (∀ a b : Fin n, G.Adj a b → a ∈ q.support → b ∈ q.support →
        H {a, b} - H {a} ≤ 2 * δ ∧ H {a, b} - H {b} ≤ 2 * δ) →
      H {u, v} - H {u} ≤ 2 * (q.length : ℝ) * δ ∧
      H {u, v} - H {v} ≤ 2 * (q.length : ℝ) * δ
  | u, _, .nil, _ => by
    simp only [Finset.pair_eq_singleton, sub_self, SimpleGraph.Walk.length_nil, Nat.cast_zero,
      mul_zero, zero_mul, le_refl, and_self]
  | u, v, .cons (v := w) hadj q', hstep => by
    have hstep' : ∀ a b, G.Adj a b → a ∈ q'.support → b ∈ q'.support →
        H {a, b} - H {a} ≤ 2 * δ ∧ H {a, b} - H {b} ≤ 2 * δ :=
      fun a b hab ha hb => hstep a b hab
        (by simp [SimpleGraph.Walk.support_cons, ha])
        (by simp [SimpleGraph.Walk.support_cons, hb])
    have ih := walk_cond_le hH hδ q' hstep'
    have hfirst := hstep u w hadj (by simp [SimpleGraph.Walk.support_cons])
      (by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support])
    have htri_u : H {u, v} - H {u} ≤ (H {u, w} - H {u}) + (H {w, v} - H {w}) := by
      have hm : H {u, v} ≤ H {u, w, v} := hH.2.1 _ _ (by intro x hx; simp at hx ⊢; tauto)
      have hs := hH.2.2 {u, w} {w, v}
      have hun : ({u, w} : Finset (Fin n)) ∪ {w, v} = {u, w, v} := by ext x; simp
      have hin : ({w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ {w, v} := by
        intro x hx; rw [Finset.mem_singleton.mp hx]; simp
      have hmi := hH.2.1 _ _ hin
      rw [hun] at hs; linarith
    have htri_v : H {u, v} - H {v} ≤ (H {u, w} - H {w}) + (H {w, v} - H {v}) := by
      have hm : H {u, v} ≤ H {u, w, v} := hH.2.1 _ _ (by intro x hx; simp at hx ⊢; tauto)
      have hs := hH.2.2 {u, w} {w, v}
      have hun : ({u, w} : Finset (Fin n)) ∪ {w, v} = {u, w, v} := by ext x; simp
      have hin : ({w} : Finset (Fin n)) ⊆ ({u, w} : Finset (Fin n)) ∩ {w, v} := by
        intro x hx; rw [Finset.mem_singleton.mp hx]; simp
      have hmi := hH.2.1 _ _ hin
      rw [hun] at hs; linarith
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

/-- **Minor-closedness of `E(M) = P(M)`:** If `N` is a simplicial minor of `M` (both marginal
scenarios), then `E(M) = P(M)` implies `E(N) = P(N)`. -/
theorem scenarioEntropyEq_of_hasSimplicialMinor {n k : Nat}
    {M : Finset (Finset (Fin n))} {N : Finset (Finset (Fin k))}
    (hM_scen : IsMarginalScenario M) (hN_scen : IsMarginalScenario N)
    (hMN : HasSimplicialMinor M N)
    (hM_eq : ∀ f : Finset (Fin n) → ℝ, InScenarioPolymatroid M f ↔ InScenarioEntropyClosure M f) :
    ∀ f : Finset (Fin k) → ℝ, InScenarioPolymatroid N f ↔ InScenarioEntropyClosure N f := by
  classical
  rcases hMN with ⟨B, hB_ne, hB_disj, hB_conn, hB_face⟩
  intro f
  constructor
  · intro hfP
    rcases hfP with ⟨h, hh, hagree⟩
    -- Pull `h` back to `Fin n` via `Φ S = {w | (S ∩ B w).Nonempty}`!
    let Φ : Finset (Fin n) → Finset (Fin k) := fun S =>
      Finset.univ.filter (fun w => (S ∩ B w).Nonempty)
    let htilde : Finset (Fin n) → ℝ := fun S => h (Φ S)
    have hΦ_empty : Φ ∅ = ∅ := by ext w; simp [Φ]
    have hΦ_mono : ∀ S T : Finset (Fin n), S ⊆ T → Φ S ⊆ Φ T := by
      intro S T hST w hw
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨x, hx⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hST (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
    have hΦ_union : ∀ S T : Finset (Fin n), Φ (S ∪ T) = Φ S ∪ Φ T := by
      intro S T; ext w
      simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxUT, hxB⟩
        rcases Finset.mem_union.mp hxUT with hxS | hxT
        · exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hxS, hxB⟩⟩
        · exact Or.inr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxB⟩⟩
      · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
            (Finset.mem_inter.mp hx).2⟩⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
            (Finset.mem_inter.mp hx).2⟩⟩
    have hΦ_inter : ∀ S T : Finset (Fin n), Φ (S ∩ T) ⊆ Φ S ∩ Φ T := by
      intro S T w hw
      exact Finset.mem_inter.mpr
        ⟨hΦ_mono _ _ Finset.inter_subset_left hw, hΦ_mono _ _ Finset.inter_subset_right hw⟩
    have htilde_poly : IsPolymatroid htilde := by
      refine ⟨by simp [htilde, hΦ_empty, hh.1],
              fun S T hST => hh.2.1 _ _ (hΦ_mono S T hST),
              fun S T => ?_⟩
      have h1 := hh.2.2 (Φ S) (Φ T)
      have h2 := hh.2.1 _ _ (hΦ_inter S T)
      dsimp only [htilde]; rw [hΦ_union]; linarith
    have htilde_clos : InScenarioEntropyClosure M htilde :=
      (hM_eq htilde).mp ⟨htilde, htilde_poly, fun _ _ => rfl⟩
    -- Pick one representative `r w ∈ B w` for each `w : Fin k`
    choose r hr using hB_ne
    intro ε hε
    let δ : ℝ := ε / (2 * (k : ℝ) * (n : ℝ) + 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨m, p, X, hp, hX⟩ := htilde_clos δ hδ_pos
    let Y : Fin k → Fin m → Nat := fun w => X (r w)
    refine ⟨m, p, Y, hp, fun F hFN => ?_⟩
    obtain ⟨g, hgB, hgM⟩ := hB_face F hFN
    have hΦ_img : Φ (F.image g) = F := by
      ext w
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxImg, hxBw⟩
        rcases Finset.mem_image.mp hxImg with ⟨w', hw'F, rfl⟩
        by_cases hww : w' = w
        · rwa [← hww]
        · exact absurd (hgB w' hw'F) (Finset.disjoint_left.mp (hB_disj w' w hww) · |> fun h =>
            absurd hxBw h)
      · intro hwF
        exact ⟨g w, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem g hwF, hgB w hwF⟩⟩
    have hfg_close : |subsetEntropy p X (F.image g) - f F| < δ := by
      have h1 := hX (F.image g) hgM
      have h2 : htilde (F.image g) = f F := by
        dsimp only [htilde]; rw [hΦ_img]; exact hagree F hFN
      rwa [h2] at h1
    have hYF_eq : subsetEntropy p Y F = subsetEntropy p X (F.image r) := by
      rw [subsetEntropy_eq_graph, subsetEntropy_eq_graph]
      exact GraphMinorPairEntropy.subsetEntropy_comp p X r F
    -- For each `w ∈ F`, bound `H({r w, g w}) - H({r w})` and `H({r w, g w}) - H({g w})` by `2 * n * δ`!
    have hH_poly : IsPolymatroid (subsetEntropy p X) :=
      ChordalPairEntropy.subsetEntropy_isPolymatroid hp X
    have hstep_w : ∀ w ∈ F,
        subsetEntropy p X {r w, g w} - subsetEntropy p X {r w} ≤ 2 * (n : ℝ) * δ ∧
        subsetEntropy p X {r w, g w} - subsetEntropy p X {g w} ≤ 2 * (n : ℝ) * δ := by
      intro w hwF
      obtain ⟨pw, hpw⟩ := hB_conn w (r w) (hr w) (g w) (hgB w hwF)
      obtain ⟨q, hq_nd, hq_sub⟩ := walk_exists_nodup pw
      have hq_len : q.length ≤ n := by
        have h1 : q.support.length ≤ Fintype.card (Fin n) := hq_nd.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1
        omega
      have hq_inB : ∀ z ∈ q.support, z ∈ B w := fun z hz => hpw z (hq_sub z hz)
      have hstep_edge : ∀ a b : Fin n, (oneSkeleton M).Adj a b →
          a ∈ q.support → b ∈ q.support →
          subsetEntropy p X {a, b} - subsetEntropy p X {a} ≤ 2 * δ ∧
          subsetEntropy p X {a, b} - subsetEntropy p X {b} ≤ 2 * δ := by
        intro a b hab ha hb
        have habM : ({a, b} : Finset (Fin n)) ∈ M := hab.2
        have haM : ({a} : Finset (Fin n)) ∈ M :=
          hM_scen {a} {a, b} (by intro x hx; simp at hx ⊢; left; exact hx) habM
        have hbM : ({b} : Finset (Fin n)) ∈ M :=
          hM_scen {b} {a, b} (by intro x hx; simp at hx ⊢; right; exact hx) habM
        have hΦ_sing : ∀ z ∈ B w, Φ {z} = {w} := by
          intro z hz; ext w'
          simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨x, hx⟩
            rcases Finset.mem_inter.mp hx with ⟨hxz, hxB⟩
            rw [Finset.mem_singleton.mp hxz] at hxB
            by_contra hne
            exact Finset.disjoint_left.mp (hB_disj w w' (Ne.symm hne)) hz hxB
          · rintro rfl
            exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self z, hz⟩⟩
        have hΦ_ab : Φ {a, b} = {w} := by
          have : ({a, b} : Finset (Fin n)) = {a} ∪ {b} := by ext x; simp
          rw [this, hΦ_union, hΦ_sing a (hq_inB a ha), hΦ_sing b (hq_inB b hb), Finset.union_idempotent]
        have hcab := abs_lt.mp (hX {a, b} habM)
        have hca := abs_lt.mp (hX {a} haM)
        have hcb := abs_lt.mp (hX {b} hbM)
        have hta : htilde {a} = h {w} := by dsimp only [htilde]; rw [hΦ_sing a (hq_inB a ha)]
        have htb : htilde {b} = h {w} := by dsimp only [htilde]; rw [hΦ_sing b (hq_inB b hb)]
        have htab : htilde {a, b} = h {w} := by dsimp only [htilde]; rw [hΦ_ab]
        rw [hta] at hca; rw [htb] at hcb; rw [htab] at hcab
        constructor <;> linarith
      have hwc := walk_cond_le hH_poly (le_of_lt hδ_pos) q hstep_edge
      have hle_n : 2 * (q.length : ℝ) * δ ≤ 2 * (n : ℝ) * δ := by
        have hqn : (q.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_len
        nlinarith
      exact ⟨le_trans hwc.1 hle_n, le_trans hwc.2 hle_n⟩
    have hswap := abs_sub_image_union_le hH_poly F r g (2 * (n : ℝ) * δ) hstep_w ∅
    simp only [Finset.union_empty] at hswap
    have hF_le_k : (F.card : ℝ) ≤ (k : ℝ) := by
      have : F.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ F
      exact_mod_cast this
    have hswap_bound : |subsetEntropy p X (F.image r) - subsetEntropy p X (F.image g)| ≤
        2 * (k : ℝ) * (n : ℝ) * δ := by
      have h1 : (F.card : ℝ) * (2 * (n : ℝ) * δ) ≤ (k : ℝ) * (2 * (n : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right hF_le_k (by positivity)
      linarith
    rw [hYF_eq]
    have htri := abs_sub_le (subsetEntropy p X (F.image r)) (subsetEntropy p X (F.image g)) (f F)
    have hfinal : 2 * (k : ℝ) * (n : ℝ) * δ + δ < ε := by
      have hden : (0 : ℝ) < 2 * (k : ℝ) * (n : ℝ) + 2 := by positivity
      have hmul : (2 * (k : ℝ) * (n : ℝ) + 2) * δ = ε := by
        dsimp only [δ]; field_simp [ne_of_gt hden]
      linarith
    linarith
  · exact scenarioEntropyClosure_sub_scenarioPolymatroid N hN_scen f

/-! ### The five forbidden marginal scenarios fail `E(M) = P(M)` -/

/-- Bridge: any graph-scenario `M` whose observed subsets are exactly `∅` plus singletons and edges
of `G` inherits failure of `E(G) = P(G)` from `GraphMinorPairEntropy`. -/
private lemma not_scenarioEq_of_not_graphEq {n : Nat} {G : SimpleGraph (Fin n)}
    {M : Finset (Finset (Fin n))}
    (hGM : ∀ S : Finset (Fin n), S ∈ M ↔ S = ∅ ∨ GraphMinorPairEntropy.Observed G S)
    (hfail : ¬ (∀ f : Finset (Fin n) → ℝ,
      GraphMinorPairEntropy.InPairPolymatroid G f ↔ GraphMinorPairEntropy.InPairEntropyClosure G f)) :
    ¬ (∀ f : Finset (Fin n) → ℝ, InScenarioPolymatroid M f ↔ InScenarioEntropyClosure M f) := by
  intro hall
  apply hfail
  intro f
  let f0 : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else f S
  have hP : GraphMinorPairEntropy.InPairPolymatroid G f ↔ InScenarioPolymatroid M f0 := by
    constructor
    · rintro ⟨h, hh, hag⟩
      refine ⟨h, hh, fun S hSM => ?_⟩
      rcases (hGM S).mp hSM with rfl | hobs
      · simp [f0, hh.1]
      · have hne : S ≠ ∅ := by
          rcases hobs with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩ <;> simp
        simp [f0, hne, hag S hobs]
    · rintro ⟨h, hh, hag⟩
      refine ⟨h, hh, fun S hobs => ?_⟩
      have hne : S ≠ ∅ := by
        rcases hobs with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩ <;> simp
      have h1 := hag S ((hGM S).mpr (Or.inr hobs))
      simpa [f0, hne] using h1
  have hE : GraphMinorPairEntropy.InPairEntropyClosure G f ↔ InScenarioEntropyClosure M f0 := by
    constructor
    · intro hclos ε hε
      obtain ⟨m, p, X, hp, hX⟩ := hclos ε hε
      refine ⟨m, p, X, hp, fun S hSM => ?_⟩
      rcases (hGM S).mp hSM with rfl | hobs
      · have h0 : subsetEntropy p X ∅ = 0 := by
          rw [subsetEntropy_eq_chordal]; exact ChordalPairEntropy.subsetEntropy_empty hp X
        simpa [f0, h0] using hε
      · have hne : S ≠ ∅ := by
          rcases hobs with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩ <;> simp
        simpa [f0, hne, subsetEntropy_eq_graph] using hX S hobs
    · intro hclos ε hε
      obtain ⟨m, p, X, hp, hX⟩ := hclos ε hε
      refine ⟨m, p, X, hp, fun S hobs => ?_⟩
      have hne : S ≠ ∅ := by
        rcases hobs with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩ <;> simp
      simpa [f0, hne, subsetEntropy_eq_graph] using hX S ((hGM S).mpr (Or.inr hobs))
  exact hP.trans ((hall f0).trans hE.symm)

theorem not_scenarioEntropyEq_K5 :
    ¬ (∀ f : Finset (Fin 5) → ℝ,
        InScenarioPolymatroid K5Scenario f ↔ InScenarioEntropyClosure K5Scenario f) := by
  refine not_scenarioEq_of_not_graphEq (G := GraphMinorPairEntropy.K5Graph) ?_
    GraphMinorPairEntropy.not_pairEntropyEq_K5
  intro S
  constructor
  · intro hS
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
  · rintro (rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · decide
    · fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;> try (exact absurd rfl huv)
      all_goals decide

theorem not_scenarioEntropyEq_W5 :
    ¬ (∀ f : Finset (Fin 6) → ℝ,
        InScenarioPolymatroid W5Scenario f ↔ InScenarioEntropyClosure W5Scenario f) := by
  refine not_scenarioEq_of_not_graphEq (G := GraphMinorPairEntropy.W5Graph) ?_
    GraphMinorPairEntropy.not_pairEntropyEq_W5
  intro S
  constructor
  · intro hS
    simp only [W5Scenario, downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hsub_edge : ∃ a b : Fin 6, GraphMinorPairEntropy.W5Graph.Adj a b ∧ S ⊆ {a, b} := by
      rcases hS with h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, 1, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨0, 2, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨0, 3, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨0, 4, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨0, 5, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨1, 2, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨2, 3, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨3, 4, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨4, 5, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
      · exact ⟨5, 1, by simp [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj], h⟩
    rcases hsub_edge with ⟨a, b, hab, hSub⟩
    have hcard : S.card ≤ 2 := le_trans (Finset.card_le_card hSub) Finset.card_le_two
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        exact Or.inr (Or.inl ⟨v, rfl⟩)
      · have h2 : S.card = 2 := by omega
        have hEq : S = {a, b} := Finset.eq_of_subset_of_card_le hSub
          (by rw [Finset.card_pair (GraphMinorPairEntropy.W5Graph.ne_of_adj hab)]; omega)
        exact Or.inr (Or.inr ⟨a, b, hab, hEq⟩)
  · rintro (rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · decide
    · fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;>
        simp only [GraphMinorPairEntropy.W5Graph, GraphMinorPairEntropy.W5Adj] at huv <;>
        try contradiction
      all_goals decide

theorem not_scenarioEntropyEq_PrismPlus :
    ¬ (∀ f : Finset (Fin 6) → ℝ,
        InScenarioPolymatroid PrismPlusScenario f ↔ InScenarioEntropyClosure PrismPlusScenario f) := by
  refine not_scenarioEq_of_not_graphEq (G := GraphMinorPairEntropy.PrismPlusGraph) ?_
    GraphMinorPairEntropy.not_pairEntropyEq_PrismPlus
  intro S
  constructor
  · intro hS
    simp only [PrismPlusScenario, downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hsub_edge : ∃ a b : Fin 6, GraphMinorPairEntropy.PrismPlusGraph.Adj a b ∧ S ⊆ {a, b} := by
      rcases hS with h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, 1, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨1, 2, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨0, 2, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨3, 4, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨4, 5, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨3, 5, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨0, 3, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨1, 4, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨2, 5, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
      · exact ⟨0, 4, by simp [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj], h⟩
    rcases hsub_edge with ⟨a, b, hab, hSub⟩
    have hcard : S.card ≤ 2 := le_trans (Finset.card_le_card hSub) Finset.card_le_two
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
        exact Or.inr (Or.inl ⟨v, rfl⟩)
      · have h2 : S.card = 2 := by omega
        have hEq : S = {a, b} := Finset.eq_of_subset_of_card_le hSub
          (by rw [Finset.card_pair (GraphMinorPairEntropy.PrismPlusGraph.ne_of_adj hab)]; omega)
        exact Or.inr (Or.inr ⟨a, b, hab, hEq⟩)
  · rintro (rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · decide
    · fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;>
        simp only [GraphMinorPairEntropy.PrismPlusGraph, GraphMinorPairEntropy.PrismPlusAdj] at huv <;>
        try contradiction
      all_goals decide

/-- Zhang–Yeung lifted to any 4 vertices `(a, b, c, d)` of `Fin n`. -/
private lemma zhang_yeung_at {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) (a b c d : Fin n) :
    let H := subsetEntropy p X
    H {a} + 2 * H {c} + 2 * H {d} - 3 * H {c, d} + H {a, b} +
      4 * H {a, c, d} + H {b, c, d} -
      3 * H {a, c} - 3 * H {a, d} - H {b, c} - H {b, d} ≤ 0 := by
  let g : Fin 4 → Fin n := ![a, b, c, d]
  have hzy := ChordalPairEntropy.zhang_yeung hp (fun i => X (g i))
  have hcomp : ∀ S : Finset (Fin 4),
      ChordalPairEntropy.subsetEntropy p (fun i => X (g i)) S = subsetEntropy p X (S.image g) :=
    fun S => by
      rw [← subsetEntropy_eq_chordal, subsetEntropy_eq_graph, subsetEntropy_eq_graph]
      exact GraphMinorPairEntropy.subsetEntropy_comp p X g S
  have h0 : ({0} : Finset (Fin 4)).image g = {a} := by ext z; simp [g]
  have h2 : ({2} : Finset (Fin 4)).image g = {c} := by ext z; simp [g]
  have h3 : ({3} : Finset (Fin 4)).image g = {d} := by ext z; simp [g]
  have h01 : ({0, 1} : Finset (Fin 4)).image g = {a, b} := by ext z; simp [g]
  have h02 : ({0, 2} : Finset (Fin 4)).image g = {a, c} := by ext z; simp [g]
  have h03 : ({0, 3} : Finset (Fin 4)).image g = {a, d} := by ext z; simp [g]
  have h12 : ({1, 2} : Finset (Fin 4)).image g = {b, c} := by ext z; simp [g]
  have h13 : ({1, 3} : Finset (Fin 4)).image g = {b, d} := by ext z; simp [g]
  have h23 : ({2, 3} : Finset (Fin 4)).image g = {c, d} := by ext z; simp [g]
  have h023 : ({0, 2, 3} : Finset (Fin 4)).image g = {a, c, d} := by ext z; simp [g]
  have h123 : ({1, 2, 3} : Finset (Fin 4)).image g = {b, c, d} := by ext z; simp [g]
  dsimp only at hzy ⊢
  rw [hcomp {0}, hcomp {2}, hcomp {3}, hcomp {2, 3}, hcomp {0, 1},
      hcomp {0, 2, 3}, hcomp {1, 2, 3}, hcomp {0, 2}, hcomp {0, 3},
      hcomp {1, 2}, hcomp {1, 3},
      h0, h2, h3, h23, h01, h023, h123, h02, h03, h12, h13] at hzy
  exact hzy

/-- Direct Zhang–Yeung functional on `Z₄` (`Fin 4`). -/
def z4Func (h : Finset (Fin 4) → ℝ) : ℝ :=
  -h {0} - 2 * h {2} - 2 * h {3} - h {0, 1} + 3 * h {0, 2} + 3 * h {0, 3} +
    h {1, 2} + h {1, 3} + 3 * h {2, 3} - 4 * h {0, 2, 3} - h {1, 2, 3}

/-- `Z₄` fails `E(Z₄) = P(Z₄)`: `z4Func ≥ 0` on every finite distribution (Zhang–Yeung),
while `core4Poly` evaluates to `-1`. -/
theorem not_scenarioEntropyEq_Z4 :
    ¬ (∀ f : Finset (Fin 4) → ℝ,
        InScenarioPolymatroid Z4Scenario f ↔ InScenarioEntropyClosure Z4Scenario f) := by
  intro hall
  let f : Finset (Fin 4) → ℝ := ChordalPairEntropy.core4Poly
  have hf_poly : InScenarioPolymatroid Z4Scenario f :=
    ⟨f, ChordalPairEntropy.core4Poly_isPolymatroid, fun _ _ => rfl⟩
  have hf_clos : InScenarioEntropyClosure Z4Scenario f := (hall f).mp hf_poly
  have hval : z4Func f = -1 := by
    have h0  : f {0} = 2 := by simp [f, ChordalPairEntropy.core4Poly]
    have h2  : f {2} = 2 := by simp [f, ChordalPairEntropy.core4Poly]
    have h3  : f {3} = 2 := by simp [f, ChordalPairEntropy.core4Poly]
    have h01 : f {0, 1} = 4 := by simp [f, ChordalPairEntropy.core4Poly]
    have h02 : f {0, 2} = 3 := by simp [f, ChordalPairEntropy.core4Poly]; decide
    have h03 : f {0, 3} = 3 := by simp [f, ChordalPairEntropy.core4Poly]; decide
    have h12 : f {1, 2} = 3 := by simp [f, ChordalPairEntropy.core4Poly]; decide
    have h13 : f {1, 3} = 3 := by simp [f, ChordalPairEntropy.core4Poly]; decide
    have h23 : f {2, 3} = 3 := by simp [f, ChordalPairEntropy.core4Poly]; decide
    have h023 : f {0, 2, 3} = 4 := by simp [f, ChordalPairEntropy.core4Poly]
    have h123 : f {1, 2, 3} = 4 := by simp [f, ChordalPairEntropy.core4Poly]
    dsimp only [z4Func]
    rw [h0, h2, h3, h01, h02, h03, h12, h13, h23, h023, h123]
    norm_num
  obtain ⟨m, p, X, hp, hX⟩ := hf_clos (1 / 100) (by norm_num)
  have hzy := zhang_yeung_at hp X 0 1 2 3
  have e0   := abs_lt.1 (hX {0} (by decide))
  have e2   := abs_lt.1 (hX {2} (by decide))
  have e3   := abs_lt.1 (hX {3} (by decide))
  have e01  := abs_lt.1 (hX {0, 1} (by decide))
  have e02  := abs_lt.1 (hX {0, 2} (by decide))
  have e03  := abs_lt.1 (hX {0, 3} (by decide))
  have e12  := abs_lt.1 (hX {1, 2} (by decide))
  have e13  := abs_lt.1 (hX {1, 3} (by decide))
  have e23  := abs_lt.1 (hX {2, 3} (by decide))
  have e023 := abs_lt.1 (hX {0, 2, 3} (by decide))
  have e123 := abs_lt.1 (hX {1, 2, 3} (by decide))
  dsimp only [z4Func] at hval
  dsimp only at hzy
  linarith

/-- Observed-coordinate Zhang–Yeung functional on `W₄⁺` (`Fin 5`). -/
def w4PlusFunc (h : Finset (Fin 5) → ℝ) : ℝ :=
  -2 * h {0} - h {1} - 2 * h {2} - h {3} + 3 * h {0, 1} + 3 * h {0, 2} + 3 * h {1, 2} -
    h {0, 3} + h {2, 3} + h {0, 4} - h {1, 4} + h {3, 4} - 4 * h {0, 1, 2}

lemma w4PlusFunc_nonneg_of_dist {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 5 → Fin m → Nat) :
    0 ≤ w4PlusFunc (subsetEntropy p X) := by
  let H := subsetEntropy p X
  have hH : IsPolymatroid H := ChordalPairEntropy.subsetEntropy_isPolymatroid hp X
  -- ZY(A=1, B=4, C=0, D=2) + 3 elementary Shannon steps eliminating `{2, 4}` and `{0, 2, 4}`!
  have hzy := zhang_yeung_at hp X 1 4 0 2
  have hs1 := hH.2.2 {2, 3} {3, 4}
  have hs2 := hH.2.2 {2, 3, 4} {0, 2, 4}
  have hm3 := hH.2.1 {0, 3} {0, 2, 3, 4} (by decide)
  have hu1 : ({2, 3} : Finset (Fin 5)) ∪ {3, 4} = {2, 3, 4} := by decide
  have hi1 : ({2, 3} : Finset (Fin 5)) ∩ {3, 4} = {3} := by decide
  have hu2 : ({2, 3, 4} : Finset (Fin 5)) ∪ {0, 2, 4} = {0, 2, 3, 4} := by decide
  have hi2 : ({2, 3, 4} : Finset (Fin 5)) ∩ {0, 2, 4} = {2, 4} := by decide
  have c10 : ({1, 0} : Finset (Fin 5)) = {0, 1} := by decide
  have c40 : ({4, 0} : Finset (Fin 5)) = {0, 4} := by decide
  have c42 : ({4, 2} : Finset (Fin 5)) = {2, 4} := by decide
  have c102 : ({1, 0, 2} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have c402 : ({4, 0, 2} : Finset (Fin 5)) = {0, 2, 4} := by decide
  rw [hu1, hi1] at hs1
  rw [hu2, hi2] at hs2
  dsimp only at hzy
  rw [c10, c40, c42, c102, c402] at hzy
  dsimp only [w4PlusFunc, H] at *
  simp only [subsetEntropy_eq_graph] at *
  linarith

/-- `W₄⁺` fails `E(W₄⁺) = P(W₄⁺)`: `w4PlusFunc ≥ 0` on every finite distribution,
while the `core4Poly` pullback `0 ↦ C, 1 ↦ A, 2 ↦ D, 3 ↦ BD, 4 ↦ B` evaluates to `-1`. -/
theorem not_scenarioEntropyEq_W4Plus :
    ¬ (∀ f : Finset (Fin 5) → ℝ,
        InScenarioPolymatroid W4PlusScenario f ↔ InScenarioEntropyClosure W4PlusScenario f) := by
  intro hall
  let φ : Fin 5 → Finset (Fin 4) := ![{2}, {0}, {3}, {1, 3}, {1}]
  let f : Finset (Fin 5) → ℝ := fun S => ChordalPairEntropy.core4Poly (S.biUnion φ)
  have hf_poly : InScenarioPolymatroid W4PlusScenario f :=
    ⟨f, ChordalPairEntropy.pullback_isPolymatroid φ, fun _ _ => rfl⟩
  have hf_clos : InScenarioEntropyClosure W4PlusScenario f := (hall f).mp hf_poly
  have hval : w4PlusFunc f = -1 := by
    have h0  : f {0} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h1  : f {1} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h2  : f {2} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h3  : f {3} = 3 := by simp [f, φ, ChordalPairEntropy.core4Poly]; decide
    have h01 : f {0, 1} = 3 := by
      have : ({0, 1} : Finset (Fin 5)).biUnion φ = {0, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h02 : f {0, 2} = 3 := by
      have : ({0, 2} : Finset (Fin 5)).biUnion φ = {2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h12 : f {1, 2} = 3 := by
      have : ({1, 2} : Finset (Fin 5)).biUnion φ = {0, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h03 : f {0, 3} = 4 := by
      have : ({0, 3} : Finset (Fin 5)).biUnion φ = {1, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h23 : f {2, 3} = 3 := by
      have : ({2, 3} : Finset (Fin 5)).biUnion φ = {1, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h04 : f {0, 4} = 3 := by
      have : ({0, 4} : Finset (Fin 5)).biUnion φ = {1, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h14 : f {1, 4} = 4 := by
      have : ({1, 4} : Finset (Fin 5)).biUnion φ = {0, 1} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h34 : f {3, 4} = 3 := by
      have : ({3, 4} : Finset (Fin 5)).biUnion φ = {1, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h012 : f {0, 1, 2} = 4 := by
      have : ({0, 1, 2} : Finset (Fin 5)).biUnion φ = {0, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    dsimp only [w4PlusFunc]
    rw [h0, h1, h2, h3, h01, h02, h12, h03, h23, h04, h14, h34, h012]
    norm_num
  obtain ⟨m, p, X, hp, hX⟩ := hf_clos (1 / 100) (by norm_num)
  have hnn := w4PlusFunc_nonneg_of_dist hp X
  have e0   := abs_lt.1 (hX {0} (by decide))
  have e1   := abs_lt.1 (hX {1} (by decide))
  have e2   := abs_lt.1 (hX {2} (by decide))
  have e3   := abs_lt.1 (hX {3} (by decide))
  have e01  := abs_lt.1 (hX {0, 1} (by decide))
  have e02  := abs_lt.1 (hX {0, 2} (by decide))
  have e12  := abs_lt.1 (hX {1, 2} (by decide))
  have e03  := abs_lt.1 (hX {0, 3} (by decide))
  have e23  := abs_lt.1 (hX {2, 3} (by decide))
  have e04  := abs_lt.1 (hX {0, 4} (by decide))
  have e14  := abs_lt.1 (hX {1, 4} (by decide))
  have e34  := abs_lt.1 (hX {3, 4} (by decide))
  have e012 := abs_lt.1 (hX {0, 1, 2} (by decide))
  dsimp only [w4PlusFunc] at hnn hval
  linarith

private lemma downwardClosure_isMarginalScenario {k : Nat} (facets : List (Finset (Fin k))) :
    IsMarginalScenario (downwardClosure facets) := by
  intro S T hST hT
  simp only [downwardClosure, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
    decide_eq_true_eq] at hT ⊢
  rcases hT with ⟨F, hF, hTF⟩
  exact ⟨F, hF, Finset.Subset.trans hST hTF⟩

/-- Necessary direction of the classification: if `P(M) = E(M)` for a marginal scenario `M`,
then `M` avoids all five forbidden simplicial minors `K₅`, `W₅`, `Prism⁺`, `W₄⁺`, and `Z₄`. -/
theorem no_forbidden_minors_of_scenarioEntropyEq {n : Nat} {M : Finset (Finset (Fin n))}
    (hM_scen : IsMarginalScenario M)
    (hM_eq : ∀ f : Finset (Fin n) → ℝ, InScenarioPolymatroid M f ↔ InScenarioEntropyClosure M f) :
    ¬ HasSimplicialMinor M K5Scenario ∧
    ¬ HasSimplicialMinor M W5Scenario ∧
    ¬ HasSimplicialMinor M PrismPlusScenario ∧
    ¬ HasSimplicialMinor M W4PlusScenario ∧
    ¬ HasSimplicialMinor M Z4Scenario :=
  ⟨fun h => not_scenarioEntropyEq_K5
      (scenarioEntropyEq_of_hasSimplicialMinor hM_scen (downwardClosure_isMarginalScenario _) h hM_eq),
   fun h => not_scenarioEntropyEq_W5
      (scenarioEntropyEq_of_hasSimplicialMinor hM_scen (downwardClosure_isMarginalScenario _) h hM_eq),
   fun h => not_scenarioEntropyEq_PrismPlus
      (scenarioEntropyEq_of_hasSimplicialMinor hM_scen (downwardClosure_isMarginalScenario _) h hM_eq),
   fun h => not_scenarioEntropyEq_W4Plus
      (scenarioEntropyEq_of_hasSimplicialMinor hM_scen (downwardClosure_isMarginalScenario _) h hM_eq),
   fun h => not_scenarioEntropyEq_Z4
      (scenarioEntropyEq_of_hasSimplicialMinor hM_scen (downwardClosure_isMarginalScenario _) h hM_eq)⟩

end SimplicialMarginalEntropy
