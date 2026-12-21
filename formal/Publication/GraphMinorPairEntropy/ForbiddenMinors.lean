import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Publication.ChordalPairEntropy.EntropyCore
import Publication.GraphMinorPairEntropy.Spec

namespace GraphMinorPairEntropy

open scoped BigOperators

/-! ### Exact definitional bridges to `ChordalPairEntropy` -/

lemma observed_iff_chordal {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} :
    Observed G S ↔ ChordalPairEntropy.Observed G S := Iff.rfl

lemma isPolymatroid_iff_chordal {n : Nat} {h : Finset (Fin n) → ℝ} :
    IsPolymatroid h ↔ ChordalPairEntropy.IsPolymatroid h := Iff.rfl

lemma inPairPolymatroid_iff_chordal {n : Nat} {G : SimpleGraph (Fin n)} {f : Finset (Fin n) → ℝ} :
    InPairPolymatroid G f ↔ ChordalPairEntropy.InPairPolymatroid G f := Iff.rfl

lemma isProbDist_iff_chordal {m : Nat} {p : Fin m → ℝ} :
    IsProbDist p ↔ ChordalPairEntropy.IsProbDist p := Iff.rfl

lemma subsetEntropy_eq_chordal {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) :
    subsetEntropy p X S = ChordalPairEntropy.subsetEntropy p X S := rfl

lemma inPairEntropyClosure_iff_chordal {n : Nat} {G : SimpleGraph (Fin n)} {f : Finset (Fin n) → ℝ} :
    InPairEntropyClosure G f ↔ ChordalPairEntropy.InPairEntropyClosure G f := Iff.rfl

/-- Every pairwise entropy-closure point lies in the pairwise Shannon polymatroid cone. -/
theorem pairEntropyClosure_sub_pairPolymatroid {n : Nat} (G : SimpleGraph (Fin n))
    (f : Finset (Fin n) → ℝ) :
    InPairEntropyClosure G f → InPairPolymatroid G f :=
  ChordalPairEntropy.pairEntropyClosure_sub_pairPolymatroid G f

/-! ### Helper lemmas for subset entropy under coordinate reindexing and walks -/

/-- Reindexing random variables along `g : Fin k → Fin n` preserves joint Shannon entropy:
`subsetEntropy p (fun w => X (g w)) S = subsetEntropy p X (S.image g)`. -/
lemma subsetEntropy_comp {n k m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (g : Fin k → Fin n) (S : Finset (Fin k)) :
    subsetEntropy p (fun w => X (g w)) S = subsetEntropy p X (S.image g) := by
  classical
  -- Map each observed tuple `y : Fin n → Nat` on `S.image g` to `fun w => if w ∈ S then y (g w) else 0`
  let φ : (Fin n → Nat) → (Fin k → Nat) := fun y w => if w ∈ S then y (g w) else 0
  have hcomp : ∀ ω : Fin m,
      restrictObs (fun w => X (g w)) S ω = φ (restrictObs X (S.image g) ω) := by
    intro ω
    funext w
    by_cases hw : w ∈ S
    · have hgw : g w ∈ S.image g := Finset.mem_image_of_mem g hw
      simp [restrictObs, φ, hw, hgw]
    · simp [restrictObs, φ, hw]
  have hinj : Set.InjOn φ (Finset.univ.image (restrictObs X (S.image g)) : Set (Fin n → Nat)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases Finset.mem_image.1 hy₁ with ⟨ω₁, _, rfl⟩
    rcases Finset.mem_image.1 hy₂ with ⟨ω₂, _, rfl⟩
    funext u
    by_cases hu : u ∈ S.image g
    · rcases Finset.mem_image.1 hu with ⟨w, hw, rfl⟩
      have hwEq := congrFun hEq w
      simpa [φ, restrictObs, hw, hu] using hwEq
    · simp [restrictObs, hu]
  have himg : Finset.univ.image (restrictObs (fun w => X (g w)) S) =
      (Finset.univ.image (restrictObs X (S.image g))).image φ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨restrictObs X (S.image g) ω, ⟨ω, rfl⟩, (hcomp ω).symm⟩
    · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
      exact ⟨ω, hcomp ω⟩
  unfold subsetEntropy
  congr 1
  rw [himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcomp ω]
  constructor
  · intro h
    exact hinj (Finset.mem_image_of_mem _ (Finset.mem_univ ω)) hy h
  · intro h
    rw [h]

/-- Conditional entropy lipshitz bound: for any polymatroid `H`, swapping `a` for `b`
inside `{a, z}` changes `H` by at most `max (H {a, b} - H {a}) (H {a, b} - H {b})`. -/
lemma polymatroid_pair_swap_bound {n : Nat} {H : Finset (Fin n) → ℝ}
    (hH : IsPolymatroid H) {a b z : Fin n} {δ : ℝ}
    (hab_a : H {a, b} - H {a} ≤ δ) (hab_b : H {a, b} - H {b} ≤ δ) :
    |H {a, z} - H {b, z}| ≤ δ := by
  have h1 : H {a, z} - H {b, z} ≤ H {a, b} - H {b} := by
    have hsub := hH.2.2 {a, b} {b, z}
    have hu : ({a, b} : Finset (Fin n)) ∪ {b, z} = {a, b, z} := by ext x; simp
    have hi : ({b} : Finset (Fin n)) ⊆ {a, b} ∩ {b, z} := by intro x hx; simp at hx ⊢; tauto
    have hm1 := hH.2.1 _ _ hi
    have hm2 := hH.2.1 {a, z} {a, b, z} (by intro x hx; simp at hx ⊢; tauto)
    rw [hu] at hsub
    linarith
  have h2 : H {b, z} - H {a, z} ≤ H {a, b} - H {a} := by
    have hsub := hH.2.2 {a, b} {a, z}
    have hu : ({a, b} : Finset (Fin n)) ∪ {a, z} = {a, b, z} := by ext x; simp
    have hi : ({a} : Finset (Fin n)) ⊆ {a, b} ∩ {a, z} := by intro x hx; simp at hx ⊢; tauto
    have hm1 := hH.2.1 _ _ hi
    have hm2 := hH.2.1 {b, z} {a, b, z} (by intro x hx; simp at hx ⊢; tauto)
    rw [hu] at hsub
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Along a walk `p : G.Walk u v` whose edges all satisfy `H {a, b} - H {a} ≤ 2δ` and
`H {a, b} - H {b} ≤ 2δ`, replacing `u` by `v` in `{u, z}` shifts `H` by at most `2 * p.length * δ`. -/
lemma walk_pair_shift {n : Nat} {G : SimpleGraph (Fin n)} {H : Finset (Fin n) → ℝ}
    (hH : IsPolymatroid H) {B : Finset (Fin n)} {δ : ℝ}
    (hedge : ∀ a ∈ B, ∀ b ∈ B, G.Adj a b → H {a, b} - H {a} ≤ 2 * δ ∧ H {a, b} - H {b} ≤ 2 * δ)
    {u v : Fin n} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ B) (z : Fin n) :
    |H {u, z} - H {v, z}| ≤ 2 * (p.length : ℝ) * δ := by
  induction p with
  | nil =>
    simp
  | @cons a b c hadj p' ih =>
    have haB : a ∈ B := hp a (SimpleGraph.Walk.start_mem_support _)
    have hbB : b ∈ B := hp b (by simp [SimpleGraph.Walk.support_cons])
    have hp' : ∀ x ∈ p'.support, x ∈ B := fun x hx =>
      hp x (by simp [SimpleGraph.Walk.support_cons, hx])
    have hstep : |H {a, z} - H {b, z}| ≤ 2 * δ :=
      polymatroid_pair_swap_bound hH (hedge a haB b hbB hadj).1 (hedge a haB b hbB hadj).2
    have hrest := ih hp'
    have htri : |H {a, z} - H {c, z}| ≤ |H {a, z} - H {b, z}| + |H {b, z} - H {c, z}| := by
      have heq : H {a, z} - H {c, z} = (H {a, z} - H {b, z}) + (H {b, z} - H {c, z}) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hlen : ((SimpleGraph.Walk.cons hadj p').length : ℝ) = (p'.length : ℝ) + 1 := by
      simp [SimpleGraph.Walk.length_cons]
    rw [hlen]
    linarith

/-- Drop the prefix of a walk up to an occurrence of `a` in its support. -/
private def walkDrop {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v) (a : Fin n), a ∈ p.support →
      { q : G.Walk a v // q.support <:+ p.support }
  | _, _, .nil, a, ha =>
      by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
        subst ha
        exact ⟨.nil, List.suffix_rfl⟩
  | u, v, .cons hadj p', a, ha =>
      if h : u = a then by
        subst h
        exact ⟨.cons hadj p', List.suffix_rfl⟩
      else by
        have ha' : a ∈ p'.support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
          exact ha.resolve_left (Ne.symm h)
        let ⟨q, hq⟩ := walkDrop p' a ha'
        exact ⟨q, hq.trans (by rw [SimpleGraph.Walk.support_cons]; exact List.suffix_cons u p'.support)⟩

/-- Every walk contains a walk between the same endpoints with duplicate-free support
contained in the original support. -/
private lemma walk_exists_nodup {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v),
      ∃ q : G.Walk u v, q.support.Nodup ∧ ∀ x ∈ q.support, x ∈ p.support := by
  classical
  intro u v p
  induction p with
  | nil =>
    exact ⟨.nil, by simp, fun _ hx => hx⟩
  | @cons a b c hadj p' ih =>
    rcases ih with ⟨q', hnodup, hsub⟩
    by_cases ha : a ∈ q'.support
    · rcases walkDrop q' a ha with ⟨q, hqsuf⟩
      refine ⟨q, hnodup.sublist hqsuf.sublist, fun x hx => ?_⟩
      exact List.mem_cons_of_mem a (hsub x (hqsuf.subset hx))
    · refine ⟨SimpleGraph.Walk.cons hadj q', ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons]
        exact List.nodup_cons.2 ⟨ha, hnodup⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_cons] at hx ⊢
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hsub x hx')

/-! ### Minor-closedness of the pairwise-entropy equality property -/

/-- Branch-set minor-closedness: if `H` is a minor of `G` and `P(G) = E(G)`, then `P(H) = E(H)`. -/
theorem pairEntropyEq_of_hasMinor {n k : Nat} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
    (hmin : HasMinor G H)
    (hG : ∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) :
    ∀ f : Finset (Fin k) → ℝ, InPairPolymatroid H f ↔ InPairEntropyClosure H f := by
  classical
  rcases hmin with ⟨B, hB_ne, hB_disj, hB_conn, hB_edge⟩
  intro f
  refine ⟨?_, pairEntropyClosure_sub_pairPolymatroid H f⟩
  rintro ⟨h, hh, hf_eq⟩
  -- Pull `h` back to `Fin n` via `Φ(S) = {w | (B w ∩ S).Nonempty}`
  let Φ : Finset (Fin n) → Finset (Fin k) :=
    fun S => Finset.univ.filter (fun w => (B w ∩ S).Nonempty)
  have hΦ_empty : Φ ∅ = ∅ := by ext w; simp [Φ]
  have hΦ_mono : ∀ S T, S ⊆ T → Φ S ⊆ Φ T := by
    intro S T hST w hw
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨x, hx⟩
    exact ⟨x, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hST (Finset.mem_inter.1 hx).2⟩⟩
  have hΦ_union : ∀ S T, Φ (S ∪ T) = Φ S ∪ Φ T := by
    intro S T; ext w
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxB, hxS | hxT⟩
      · exact Or.inl ⟨x, hxB, hxS⟩
      · exact Or.inr ⟨x, hxB, hxT⟩
    · rintro (⟨x, hxB, hxS⟩ | ⟨x, hxB, hxT⟩)
      · exact ⟨x, hxB, Or.inl hxS⟩
      · exact ⟨x, hxB, Or.inr hxT⟩
  have hΦ_inter : ∀ S T, Φ (S ∩ T) ⊆ Φ S ∩ Φ T := fun S T =>
    Finset.subset_inter (hΦ_mono _ _ Finset.inter_subset_left)
      (hΦ_mono _ _ Finset.inter_subset_right)
  let htilde : Finset (Fin n) → ℝ := fun S => h (Φ S)
  have htilde_poly : IsPolymatroid htilde := by
    refine ⟨by simp [htilde, hΦ_empty, hh.1], ?_, ?_⟩
    · intro S T hST; exact hh.2.1 _ _ (hΦ_mono S T hST)
    · intro S T
      dsimp only [htilde]
      rw [hΦ_union]
      have h1 := hh.2.1 _ _ (hΦ_inter S T)
      have h2 := hh.2.2 (Φ S) (Φ T)
      linarith
  have hΦ_mem : ∀ w u, u ∈ B w → Φ {u} = {w} := by
    intro w u hu
    ext w'
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨x, hxBw', hxu⟩
      subst hxu
      by_contra hne
      exact Finset.disjoint_left.1 (hB_disj w' w hne) hxBw' hu
    · rintro rfl
      exact ⟨u, hu, rfl⟩
  have hΦ_pair : ∀ w₁ w₂ u v, u ∈ B w₁ → v ∈ B w₂ → Φ {u, v} = {w₁, w₂} := by
    intro w₁ w₂ u v hu hv
    have hpair : ({u, v} : Finset (Fin n)) = {u} ∪ {v} := by ext x; simp
    rw [hpair, hΦ_union, hΦ_mem w₁ u hu, hΦ_mem w₂ v hv]
    ext x; simp
  have htilde_clos : InPairEntropyClosure G htilde :=
    (hG htilde).1 ⟨htilde, htilde_poly, fun _ _ => rfl⟩
  -- Pick one representative `rep w ∈ B w` for each `w : Fin k`
  choose rep hrep using hB_ne
  intro ε hε
  let δ : ℝ := ε / (4 * (n : ℝ) + 2)
  have hden : 0 < 4 * (n : ℝ) + 2 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨m, p, X, hp, hX⟩ := htilde_clos δ hδ
  have hXpoly : IsPolymatroid (subsetEntropy p X) :=
    ChordalPairEntropy.subsetEntropy_isPolymatroid hp X
  -- Bound edge differences inside each `B w`
  have hedge_Bw : ∀ w, ∀ a ∈ B w, ∀ b ∈ B w, G.Adj a b →
      subsetEntropy p X {a, b} - subsetEntropy p X {a} ≤ 2 * δ ∧
      subsetEntropy p X {a, b} - subsetEntropy p X {b} ≤ 2 * δ := by
    intro w a ha b hb hadj
    have hEa : |subsetEntropy p X {a} - htilde {a}| < δ :=
      hX {a} (Or.inl ⟨a, rfl⟩)
    have hEb : |subsetEntropy p X {b} - htilde {b}| < δ :=
      hX {b} (Or.inl ⟨b, rfl⟩)
    have hEab : |subsetEntropy p X {a, b} - htilde {a, b}| < δ :=
      hX {a, b} (Or.inr ⟨a, b, hadj, rfl⟩)
    have hta : htilde {a} = h {w} := by simp [htilde, hΦ_mem w a ha]
    have htb : htilde {b} = h {w} := by simp [htilde, hΦ_mem w b hb]
    have htab : htilde {a, b} = h {w} := by
      simp [htilde, hΦ_pair w w a b ha hb]
    rw [hta] at hEa; rw [htb] at hEb; rw [htab] at hEab
    rw [abs_lt] at hEa hEb hEab
    constructor <;> linarith
  -- Bound shift between any two vertices `u, v ∈ B w` using a duplicate-free walk (length ≤ n)
  have hshift_Bw : ∀ w, ∀ u ∈ B w, ∀ v ∈ B w, ∀ z : Fin n,
      |subsetEntropy p X {u, z} - subsetEntropy p X {v, z}| ≤ 2 * (n : ℝ) * δ := by
    intro w u hu v hv z
    obtain ⟨walk, hwalk⟩ := hB_conn w u hu v hv
    obtain ⟨path, hpath_nodup, hpath_sub⟩ := walk_exists_nodup walk
    have hpath_sup : ∀ x ∈ path.support, x ∈ B w := fun x hx =>
      hwalk x (hpath_sub x hx)
    have hpath_len : path.length ≤ n := by
      have hcard : path.support.length ≤ Fintype.card (Fin n) := hpath_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
      omega
    have h1 := walk_pair_shift hXpoly (hedge_Bw w) path hpath_sup z
    have hlenR : (path.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpath_len
    nlinarith
  -- Define `Y w := X (rep w)`
  refine ⟨m, p, fun w => X (rep w), hp, ?_⟩
  intro S hS
  rw [← hf_eq S hS]
  rcases hS with ⟨w, rfl⟩ | ⟨w₁, w₂, hadjH, rfl⟩
  · have himg : ({w} : Finset (Fin k)).image rep = {rep w} := by simp
    rw [subsetEntropy_comp, himg]
    have h1 := hX {rep w} (Or.inl ⟨rep w, rfl⟩)
    have htw : htilde {rep w} = h {w} := by simp [htilde, hΦ_mem w (rep w) (hrep w)]
    rw [htw] at h1
    have hδ_le : δ < ε := by
      rw [show δ = ε / (4 * (n : ℝ) + 2) from rfl, div_lt_iff₀ hden]
      nlinarith
    linarith
  · have himg : ({w₁, w₂} : Finset (Fin k)).image rep = {rep w₁, rep w₂} := by
      ext x; simp
    rw [subsetEntropy_comp, himg]
    obtain ⟨u, hu, v, hv, hadjG⟩ := hB_edge w₁ w₂ hadjH
    have hs1 := hshift_Bw w₁ (rep w₁) (hrep w₁) u hu (rep w₂)
    have hs2 := hshift_Bw w₂ (rep w₂) (hrep w₂) v hv u
    have hcomm1 : ({rep w₂, u} : Finset (Fin n)) = {u, rep w₂} := Finset.pair_comm _ _
    have hcomm2 : ({v, u} : Finset (Fin n)) = {u, v} := Finset.pair_comm _ _
    rw [hcomm1, hcomm2] at hs2
    have hEuv : |subsetEntropy p X {u, v} - htilde {u, v}| < δ :=
      hX {u, v} (Or.inr ⟨u, v, hadjG, rfl⟩)
    have htuv : htilde {u, v} = h {w₁, w₂} := by
      simp [htilde, hΦ_pair w₁ w₂ u v hu hv]
    rw [htuv] at hEuv
    have htri : |subsetEntropy p X {rep w₁, rep w₂} - h {w₁, w₂}| ≤
        |subsetEntropy p X {rep w₁, rep w₂} - subsetEntropy p X {u, rep w₂}| +
        |subsetEntropy p X {u, rep w₂} - subsetEntropy p X {u, v}| +
        |subsetEntropy p X {u, v} - h {w₁, w₂}| := by
      have heq : subsetEntropy p X {rep w₁, rep w₂} - h {w₁, w₂} =
          (subsetEntropy p X {rep w₁, rep w₂} - subsetEntropy p X {u, rep w₂}) +
          ((subsetEntropy p X {u, rep w₂} - subsetEntropy p X {u, v}) +
           (subsetEntropy p X {u, v} - h {w₁, w₂})) := by ring
      rw [heq]
      calc |(subsetEntropy p X {rep w₁, rep w₂} - subsetEntropy p X {u, rep w₂}) +
              ((subsetEntropy p X {u, rep w₂} - subsetEntropy p X {u, v}) +
               (subsetEntropy p X {u, v} - h {w₁, w₂}))|
          ≤ |subsetEntropy p X {rep w₁, rep w₂} - subsetEntropy p X {u, rep w₂}| +
            |(subsetEntropy p X {u, rep w₂} - subsetEntropy p X {u, v}) +
             (subsetEntropy p X {u, v} - h {w₁, w₂})| := abs_add_le _ _
        _ ≤ _ := by linarith [abs_add_le (subsetEntropy p X {u, rep w₂} - subsetEntropy p X {u, v})
                                (subsetEntropy p X {u, v} - h {w₁, w₂})]
    have hbound : 4 * (n : ℝ) * δ + δ < ε := by
      have hmul : (4 * (n : ℝ) + 2) * δ = ε := by
        dsimp only [δ]; field_simp [ne_of_gt hden]
      linarith
    linarith

/-! ### Zhang–Yeung separations for the three 10-edge forbidden minors: `K₅`, `W₅`, `Prism⁺` -/

/-- Auxiliary 3-star submodularity inequality: for any polymatroid `H` and any `a, c, d, x`,
`H {a, d} - H {a, c, d} ≤ H {x, a} + H {x, d} - H {x} - H {x, c}`. -/
private lemma star3_submod {n : Nat} {H : Finset (Fin n) → ℝ} (hH : IsPolymatroid H)
    (a c d x : Fin n) :
    H {a, d} - H {a, c, d} ≤ H {x, a} + H {x, d} - H {x} - H {x, c} := by
  have h1 := hH.2.2 {x, a, d} {a, c, d}
  have hu1 : ({x, a, d} : Finset (Fin n)) ∪ {a, c, d} = {x, a, c, d} := by ext z; simp; tauto
  have hi1 : ({a, d} : Finset (Fin n)) ⊆ {x, a, d} ∩ {a, c, d} := by
    intro z hz; simp at hz ⊢; tauto
  have hm1 := hH.2.1 _ _ hi1
  have hm2 := hH.2.1 {x, c} {x, a, c, d} (by intro z hz; simp at hz ⊢; tauto)
  have h2 := hH.2.2 {x, a} {x, d}
  have hu2 : ({x, a} : Finset (Fin n)) ∪ {x, d} = {x, a, d} := by ext z; simp
  have hi2 : ({x} : Finset (Fin n)) ⊆ {x, a} ∩ {x, d} := by intro z hz; simp at hz ⊢; tauto
  have hm3 := hH.2.1 _ _ hi2
  rw [hu1] at h1
  rw [hu2] at h2
  linarith

/-- Triangle elimination inequality: `H {a, b} + H {d} ≤ H {a, d} + H {b, d}`. -/
private lemma pair_triangle_submod {n : Nat} {H : Finset (Fin n) → ℝ} (hH : IsPolymatroid H)
    (a b d : Fin n) :
    H {a, b} + H {d} ≤ H {a, d} + H {b, d} := by
  have h1 := hH.2.2 {a, d} {b, d}
  have hu : ({a, d} : Finset (Fin n)) ∪ {b, d} = {a, b, d} := by ext z; simp; tauto
  have hi : ({d} : Finset (Fin n)) ⊆ {a, d} ∩ {b, d} := by intro z hz; simp at hz ⊢; tauto
  have hm1 := hH.2.1 _ _ hi
  have hm2 := hH.2.1 {a, b} {a, b, d} (by intro z hz; simp at hz ⊢; tauto)
  rw [hu] at h1
  linarith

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
    fun S => subsetEntropy_comp p X g S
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

/-- `K₅` fails pairwise-entropy equality (direct wrapper around Claim #14). -/
theorem not_pairEntropyEq_K5 :
    ¬ (∀ f : Finset (Fin 5) → ℝ, InPairPolymatroid K5Graph f ↔ InPairEntropyClosure K5Graph f) := by
  have hK5 : ChordalPairEntropy.HasInducedK5 K5Graph :=
    ⟨id, Function.injective_id, fun _ _ hne => hne⟩
  exact ChordalPairEntropy.not_eq_of_hasInducedK5 hK5

/-- Observed-coordinate Zhang–Yeung functional on `W₅` (apex `0`, 5-cycle `1-2-3-4-5-1`). -/
def w5Func (h : Finset (Fin 6) → ℝ) : ℝ :=
  -2 * h {0} - 2 * h {1} - 3 * h {2} - 4 * h {3} - h {4} - h {0, 1} + 3 * h {0, 2} -
    4 * h {0, 3} + 3 * h {0, 4} + h {0, 5} + 2 * h {1, 2} + 4 * h {2, 3} + 4 * h {3, 4} -
    2 * h {4, 5} + 2 * h {1, 5}

lemma w5Func_nonneg_of_dist {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 6 → Fin m → Nat) :
    0 ≤ w5Func (subsetEntropy p X) := by
  let H := subsetEntropy p X
  have hH : IsPolymatroid H := ChordalPairEntropy.subsetEntropy_isPolymatroid hp X
  -- ZY(A=4, B=5, C=0, D=2)
  have hzy := zhang_yeung_at hp X 4 5 0 2
  have hs3 := star3_submod hH 4 0 2 3
  have hs1 := star3_submod hH 5 0 2 1
  have htri_245 := pair_triangle_submod hH 4 5 2
  have htri_125 := pair_triangle_submod hH 2 5 1
  -- Commute unordered pairs/triples so `linarith` sees matching atoms
  have c40 : ({4, 0} : Finset (Fin 6)) = {0, 4} := Finset.pair_comm _ _
  have c50 : ({5, 0} : Finset (Fin 6)) = {0, 5} := Finset.pair_comm _ _
  have c30 : ({3, 0} : Finset (Fin 6)) = {0, 3} := Finset.pair_comm _ _
  have c10 : ({1, 0} : Finset (Fin 6)) = {0, 1} := Finset.pair_comm _ _
  have c32 : ({3, 2} : Finset (Fin 6)) = {2, 3} := Finset.pair_comm _ _
  have c52 : ({5, 2} : Finset (Fin 6)) = {2, 5} := Finset.pair_comm _ _
  have c42 : ({4, 2} : Finset (Fin 6)) = {2, 4} := Finset.pair_comm _ _
  have c21 : ({2, 1} : Finset (Fin 6)) = {1, 2} := Finset.pair_comm _ _
  have c51 : ({5, 1} : Finset (Fin 6)) = {1, 5} := Finset.pair_comm _ _
  dsimp only at hzy
  rw [c40, c50, c42, c52] at hzy
  rw [c42, c32, c30] at hs3
  rw [c52, c10] at hs1
  rw [c42, c52] at htri_245
  rw [c21, c51] at htri_125
  dsimp only [w5Func, H] at *
  linarith

/-- `W₅` fails pairwise-entropy equality: `w5Func` is `≥ 0` on `E(W₅)` but `-1` on a
polymatroid pullback of `core4Poly`. -/
theorem not_pairEntropyEq_W5 :
    ¬ (∀ f : Finset (Fin 6) → ℝ, InPairPolymatroid W5Graph f ↔ InPairEntropyClosure W5Graph f) := by
  intro hall
  -- Pullback `0 ↦ {2}=C, 1 ↦ {1,3}=BD, 2 ↦ {3}=D, 3 ↦ {0,3}=AD, 4 ↦ {0}=A, 5 ↦ {1}=B`
  let φ : Fin 6 → Finset (Fin 4) := ![{2}, {1, 3}, {3}, {0, 3}, {0}, {1}]
  let f : Finset (Fin 6) → ℝ := fun S => ChordalPairEntropy.core4Poly (S.biUnion φ)
  have hf_poly : InPairPolymatroid W5Graph f :=
    ⟨f, ChordalPairEntropy.pullback_isPolymatroid φ, fun _ _ => rfl⟩
  have hf_clos : InPairEntropyClosure W5Graph f := (hall f).1 hf_poly
  -- Evaluate `w5Func f = -1`
  have hval : w5Func f = -1 := by
    have h0  : f {0} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h1  : f {1} = 3 := by
      simp [f, φ, ChordalPairEntropy.core4Poly]; decide
    have h2  : f {2} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h3  : f {3} = 3 := by
      simp [f, φ, ChordalPairEntropy.core4Poly]; decide
    have h4  : f {4} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h01 : f {0, 1} = 4 := by
      have : ({0, 1} : Finset (Fin 6)).biUnion φ = {1, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h02 : f {0, 2} = 3 := by
      have : ({0, 2} : Finset (Fin 6)).biUnion φ = {2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h03 : f {0, 3} = 4 := by
      have : ({0, 3} : Finset (Fin 6)).biUnion φ = {0, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h04 : f {0, 4} = 3 := by
      have : ({0, 4} : Finset (Fin 6)).biUnion φ = {0, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h05 : f {0, 5} = 3 := by
      have : ({0, 5} : Finset (Fin 6)).biUnion φ = {1, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h12 : f {1, 2} = 3 := by
      have : ({1, 2} : Finset (Fin 6)).biUnion φ = {1, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h23 : f {2, 3} = 3 := by
      have : ({2, 3} : Finset (Fin 6)).biUnion φ = {0, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h34 : f {3, 4} = 3 := by
      have : ({3, 4} : Finset (Fin 6)).biUnion φ = {0, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h45 : f {4, 5} = 4 := by
      have : ({4, 5} : Finset (Fin 6)).biUnion φ = {0, 1} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h15 : f {1, 5} = 3 := by
      have : ({1, 5} : Finset (Fin 6)).biUnion φ = {1, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    dsimp only [w5Func]
    rw [h0, h1, h2, h3, h4, h01, h02, h03, h04, h05, h12, h23, h34, h45, h15]
    norm_num
  -- Approximate `f` to accuracy `1 / 100`
  obtain ⟨m, p, X, hp, hX⟩ := hf_clos (1 / 100) (by norm_num)
  have hnn := w5Func_nonneg_of_dist hp X
  have e0  := abs_lt.1 (hX {0} (Or.inl ⟨0, rfl⟩))
  have e1  := abs_lt.1 (hX {1} (Or.inl ⟨1, rfl⟩))
  have e2  := abs_lt.1 (hX {2} (Or.inl ⟨2, rfl⟩))
  have e3  := abs_lt.1 (hX {3} (Or.inl ⟨3, rfl⟩))
  have e4  := abs_lt.1 (hX {4} (Or.inl ⟨4, rfl⟩))
  have e01 := abs_lt.1 (hX {0, 1} (Or.inr ⟨0, 1, by simp [W5Graph, W5Adj], rfl⟩))
  have e02 := abs_lt.1 (hX {0, 2} (Or.inr ⟨0, 2, by simp [W5Graph, W5Adj], rfl⟩))
  have e03 := abs_lt.1 (hX {0, 3} (Or.inr ⟨0, 3, by simp [W5Graph, W5Adj], rfl⟩))
  have e04 := abs_lt.1 (hX {0, 4} (Or.inr ⟨0, 4, by simp [W5Graph, W5Adj], rfl⟩))
  have e05 := abs_lt.1 (hX {0, 5} (Or.inr ⟨0, 5, by simp [W5Graph, W5Adj], rfl⟩))
  have e12 := abs_lt.1 (hX {1, 2} (Or.inr ⟨1, 2, by simp [W5Graph, W5Adj], rfl⟩))
  have e23 := abs_lt.1 (hX {2, 3} (Or.inr ⟨2, 3, by simp [W5Graph, W5Adj], rfl⟩))
  have e34 := abs_lt.1 (hX {3, 4} (Or.inr ⟨3, 4, by simp [W5Graph, W5Adj], rfl⟩))
  have e45 := abs_lt.1 (hX {4, 5} (Or.inr ⟨4, 5, by simp [W5Graph, W5Adj], rfl⟩))
  have e15 := abs_lt.1 (hX {1, 5} (Or.inr ⟨1, 5, by simp [W5Graph, W5Adj], rfl⟩))
  dsimp only [w5Func] at hnn hval
  linarith

/-- Observed-coordinate Zhang–Yeung functional on `Prism⁺`. -/
def prismPlusFunc (h : Finset (Fin 6) → ℝ) : ℝ :=
  -2 * h {0} - 4 * h {1} - h {2} - h {3} - 3 * h {4} - 4 * h {0, 1} + 4 * h {1, 2} +
    3 * h {0, 2} - h {3, 4} + 2 * h {4, 5} + h {3, 5} + h {0, 3} + 4 * h {1, 4} -
    2 * h {2, 5} + 3 * h {0, 4}

lemma prismPlusFunc_nonneg_of_dist {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 6 → Fin m → Nat) :
    0 ≤ prismPlusFunc (subsetEntropy p X) := by
  let H := subsetEntropy p X
  have hH : IsPolymatroid H := ChordalPairEntropy.subsetEntropy_isPolymatroid hp X
  -- ZY(A=2, B=5, C=0, D=4)
  have hzy := zhang_yeung_at hp X 2 5 0 4
  have hs1 := star3_submod hH 2 0 4 1
  have hs3 := star3_submod hH 5 4 0 3
  have htri_245 := pair_triangle_submod hH 2 5 4
  -- Commute unordered pairs/triples
  have c20 : ({2, 0} : Finset (Fin 6)) = {0, 2} := Finset.pair_comm _ _
  have c50 : ({5, 0} : Finset (Fin 6)) = {0, 5} := Finset.pair_comm _ _
  have c54 : ({5, 4} : Finset (Fin 6)) = {4, 5} := Finset.pair_comm _ _
  have c10 : ({1, 0} : Finset (Fin 6)) = {0, 1} := Finset.pair_comm _ _
  have c30 : ({3, 0} : Finset (Fin 6)) = {0, 3} := Finset.pair_comm _ _
  have c540 : ({5, 4, 0} : Finset (Fin 6)) = {5, 0, 4} := by ext z; simp; tauto
  dsimp only at hzy
  rw [c20, c50, c54] at hzy
  rw [c10] at hs1
  rw [c50, c30, c540] at hs3
  rw [c54] at htri_245
  dsimp only [prismPlusFunc, H] at *
  linarith

/-- `Prism⁺` fails pairwise-entropy equality: `prismPlusFunc` is `≥ 0` on `E(Prism⁺)` but `-1`
on a polymatroid pullback of `core4Poly`. -/
theorem not_pairEntropyEq_PrismPlus :
    ¬ (∀ f : Finset (Fin 6) → ℝ,
        InPairPolymatroid PrismPlusGraph f ↔ InPairEntropyClosure PrismPlusGraph f) := by
  intro hall
  -- Pullback `0 ↦ {2}=C, 1 ↦ {0,3}=AD, 2 ↦ {0}=A, 3 ↦ {1,2}=BC, 4 ↦ {3}=D, 5 ↦ {1}=B`
  let φ : Fin 6 → Finset (Fin 4) := ![{2}, {0, 3}, {0}, {1, 2}, {3}, {1}]
  let f : Finset (Fin 6) → ℝ := fun S => ChordalPairEntropy.core4Poly (S.biUnion φ)
  have hf_poly : InPairPolymatroid PrismPlusGraph f :=
    ⟨f, ChordalPairEntropy.pullback_isPolymatroid φ, fun _ _ => rfl⟩
  have hf_clos : InPairEntropyClosure PrismPlusGraph f := (hall f).1 hf_poly
  have hval : prismPlusFunc f = -1 := by
    have h0  : f {0} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h1  : f {1} = 3 := by
      simp [f, φ, ChordalPairEntropy.core4Poly]; decide
    have h2  : f {2} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h3  : f {3} = 3 := by
      simp [f, φ, ChordalPairEntropy.core4Poly]; decide
    have h4  : f {4} = 2 := by simp [f, φ, ChordalPairEntropy.core4Poly]
    have h01 : f {0, 1} = 4 := by
      have : ({0, 1} : Finset (Fin 6)).biUnion φ = {0, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h12 : f {1, 2} = 3 := by
      have : ({1, 2} : Finset (Fin 6)).biUnion φ = {0, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h02 : f {0, 2} = 3 := by
      have : ({0, 2} : Finset (Fin 6)).biUnion φ = {0, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h34 : f {3, 4} = 4 := by
      have : ({3, 4} : Finset (Fin 6)).biUnion φ = {1, 2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h45 : f {4, 5} = 3 := by
      have : ({4, 5} : Finset (Fin 6)).biUnion φ = {1, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h35 : f {3, 5} = 3 := by
      have : ({3, 5} : Finset (Fin 6)).biUnion φ = {1, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h03 : f {0, 3} = 3 := by
      have : ({0, 3} : Finset (Fin 6)).biUnion φ = {1, 2} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h14 : f {1, 4} = 3 := by
      have : ({1, 4} : Finset (Fin 6)).biUnion φ = {0, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    have h25 : f {2, 5} = 4 := by
      have : ({2, 5} : Finset (Fin 6)).biUnion φ = {0, 1} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]
    have h04 : f {0, 4} = 3 := by
      have : ({0, 4} : Finset (Fin 6)).biUnion φ = {2, 3} := by decide
      simp [f, this, ChordalPairEntropy.core4Poly]; decide
    dsimp only [prismPlusFunc]
    rw [h0, h1, h2, h3, h4, h01, h12, h02, h34, h45, h35, h03, h14, h25, h04]
    norm_num
  obtain ⟨m, p, X, hp, hX⟩ := hf_clos (1 / 100) (by norm_num)
  have hnn := prismPlusFunc_nonneg_of_dist hp X
  have e0  := abs_lt.1 (hX {0} (Or.inl ⟨0, rfl⟩))
  have e1  := abs_lt.1 (hX {1} (Or.inl ⟨1, rfl⟩))
  have e2  := abs_lt.1 (hX {2} (Or.inl ⟨2, rfl⟩))
  have e3  := abs_lt.1 (hX {3} (Or.inl ⟨3, rfl⟩))
  have e4  := abs_lt.1 (hX {4} (Or.inl ⟨4, rfl⟩))
  have e01 := abs_lt.1 (hX {0, 1} (Or.inr ⟨0, 1, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e12 := abs_lt.1 (hX {1, 2} (Or.inr ⟨1, 2, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e02 := abs_lt.1 (hX {0, 2} (Or.inr ⟨0, 2, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e34 := abs_lt.1 (hX {3, 4} (Or.inr ⟨3, 4, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e45 := abs_lt.1 (hX {4, 5} (Or.inr ⟨4, 5, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e35 := abs_lt.1 (hX {3, 5} (Or.inr ⟨3, 5, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e03 := abs_lt.1 (hX {0, 3} (Or.inr ⟨0, 3, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e14 := abs_lt.1 (hX {1, 4} (Or.inr ⟨1, 4, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e25 := abs_lt.1 (hX {2, 5} (Or.inr ⟨2, 5, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  have e04 := abs_lt.1 (hX {0, 4} (Or.inr ⟨0, 4, by simp [PrismPlusGraph, PrismPlusAdj], rfl⟩))
  dsimp only [prismPlusFunc] at hnn hval
  linarith

/-- Necessary direction of the classification: if `P(G) = E(G)`, then `G` avoids `K₅`, `W₅`,
and `Prism⁺` as minors. -/
theorem no_forbidden_minors_of_pairEntropyEq {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : ∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) :
    ¬ HasMinor G K5Graph ∧ ¬ HasMinor G W5Graph ∧ ¬ HasMinor G PrismPlusGraph :=
  ⟨fun h => not_pairEntropyEq_K5 (pairEntropyEq_of_hasMinor h hG),
   fun h => not_pairEntropyEq_W5 (pairEntropyEq_of_hasMinor h hG),
   fun h => not_pairEntropyEq_PrismPlus (pairEntropyEq_of_hasMinor h hG)⟩

end GraphMinorPairEntropy
