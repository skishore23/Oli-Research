import Publication.ChordalPairEntropy.Spec
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ChordalPairEntropy

open scoped BigOperators
open Filter Topology

/-! ### Elementary fiber-mass and `negMulLog` helpers -/

/-- Probability mass of the fiber `{ω | restrictObs X S ω = y}`. -/
def fiberMass {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) (y : Fin n → Nat) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => restrictObs X S ω = y), p ω

lemma fiberMass_nonneg {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) (S : Finset (Fin n)) (y : Fin n → Nat) :
    0 ≤ fiberMass p X S y :=
  Finset.sum_nonneg fun ω _ => hp.1 ω

lemma sum_fiberMass {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) :
    ∑ y ∈ Finset.univ.image (restrictObs X S), fiberMass p X S y = ∑ ω : Fin m, p ω := by
  unfold fiberMass
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictObs X S)
    (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]

lemma sum_fiberMass_eq_one {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) (S : Finset (Fin n)) :
    ∑ y ∈ Finset.univ.image (restrictObs X S), fiberMass p X S y = 1 := by
  rw [sum_fiberMass, hp.2]

/-- Project an observation tuple onto a subset `S` (zeroing outside `S`). -/
def projObs {n : Nat} (S : Finset (Fin n)) (y : Fin n → Nat) : Fin n → Nat :=
  fun v => if v ∈ S then y v else 0

lemma projObs_restrictObs_of_subset {n m : Nat} (X : Fin n → Fin m → Nat)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (ω : Fin m) :
    projObs S (restrictObs X T ω) = restrictObs X S ω := by
  funext v
  simp only [projObs, restrictObs]
  by_cases hv : v ∈ S
  · simp [hv, hST hv]
  · simp [hv]

lemma fiberMass_subset_eq_sum {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (y : Fin n → Nat) :
    fiberMass p X S y =
      ∑ z ∈ (Finset.univ.image (restrictObs X T)).filter (fun z => projObs S z = y),
        fiberMass p X T z := by
  unfold fiberMass
  have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω => restrictObs X S ω = y),
      restrictObs X T ω ∈
        (Finset.univ.image (restrictObs X T)).filter (fun z => projObs S z = y) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hω ⊢
    exact ⟨⟨ω, rfl⟩, by rw [projObs_restrictObs_of_subset X hST, hω]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [Finset.mem_filter] at hz
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← projObs_restrictObs_of_subset X hST, h, hz.2]

lemma fiberMass_le_of_subset {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) {S T : Finset (Fin n)} (hST : S ⊆ T) (ω : Fin m) :
    fiberMass p X T (restrictObs X T ω) ≤ fiberMass p X S (restrictObs X S ω) := by
  rw [fiberMass_subset_eq_sum p X hST]
  refine Finset.single_le_sum (fun z _ => fiberMass_nonneg hp X T z) ?_
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨ω, rfl⟩, projObs_restrictObs_of_subset X hST ω⟩

lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp
  simp only [Real.negMulLog]
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha' (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb' (by linarith)
  nlinarith

lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc Real.negMulLog (f a + ∑ i ∈ s, f i)
        ≤ Real.negMulLog (f a) + Real.negMulLog (∑ i ∈ s, f i) := negMulLog_add_le ha0 hs0
      _ ≤ Real.negMulLog (f a) + ∑ i ∈ s, Real.negMulLog (f i) := by
          linarith [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### Shannon entropy is a polymatroid -/

lemma subsetEntropy_eq_div {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) :
    subsetEntropy p X S =
      (∑ y ∈ Finset.univ.image (restrictObs X S), Real.negMulLog (fiberMass p X S y)) /
        Real.log 2 := rfl

lemma subsetEntropy_empty {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) :
    subsetEntropy p X ∅ = 0 := by
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hp.2
    rw [h, Finset.sum_empty] at this
    linarith
  have himg : Finset.univ.image (restrictObs X (∅ : Finset (Fin n))) = {fun _ => 0} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h0 : ∀ ω, restrictObs X (∅ : Finset (Fin n)) ω = fun _ => 0 := fun _ => by
      funext v; simp [restrictObs]
    simp_rw [h0]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨hm.choose, rfl⟩
  rw [subsetEntropy_eq_div, himg, Finset.sum_singleton]
  have hmass : fiberMass p X ∅ (fun _ => 0) = 1 := by
    have := sum_fiberMass_eq_one hp X ∅
    rwa [himg, Finset.sum_singleton] at this
  rw [hmass, Real.negMulLog_one, zero_div]

lemma subsetEntropy_mono {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    subsetEntropy p X S ≤ subsetEntropy p X T := by
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos (by norm_num)))
  have hmaps : ∀ z ∈ Finset.univ.image (restrictObs X T),
      projObs S z ∈ Finset.univ.image (restrictObs X S) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, _, rfl⟩
    rw [projObs_restrictObs_of_subset X hST]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  calc ∑ y ∈ Finset.univ.image (restrictObs X S), Real.negMulLog (fiberMass p X S y)
      = ∑ y ∈ Finset.univ.image (restrictObs X S),
          Real.negMulLog (∑ z ∈ (Finset.univ.image (restrictObs X T)).filter
            (fun z => projObs S z = y), fiberMass p X T z) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [fiberMass_subset_eq_sum p X hST]
    _ ≤ ∑ y ∈ Finset.univ.image (restrictObs X S),
          ∑ z ∈ (Finset.univ.image (restrictObs X T)).filter (fun z => projObs S z = y),
            Real.negMulLog (fiberMass p X T z) := by
        refine Finset.sum_le_sum fun y _ => negMulLog_sum_le _ _ fun z _ =>
          fiberMass_nonneg hp X T z
    _ = ∑ z ∈ Finset.univ.image (restrictObs X T), Real.negMulLog (fiberMass p X T z) :=
        Finset.sum_fiberwise_of_maps_to hmaps _

/-- Re-expressing `∑_{y ∈ img S} negMulLog (fiberMass S y)` as a sum over `img (S ∪ T)`. -/
private lemma sum_negMulLog_pullback {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    ∑ y ∈ Finset.univ.image (restrictObs X A), Real.negMulLog (fiberMass p X A y) =
      ∑ z ∈ Finset.univ.image (restrictObs X B),
        -(fiberMass p X B z * Real.log (fiberMass p X A (projObs A z))) := by
  have hmaps : ∀ z ∈ Finset.univ.image (restrictObs X B),
      projObs A z ∈ Finset.univ.image (restrictObs X A) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, _, rfl⟩
    rw [projObs_restrictObs_of_subset X hAB]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hfm := fiberMass_subset_eq_sum p X hAB y
  rw [Real.negMulLog, neg_mul]
  calc -(fiberMass p X A y * Real.log (fiberMass p X A y))
      = -((∑ z ∈ (Finset.univ.image (restrictObs X B)).filter (fun z => projObs A z = y),
            fiberMass p X B z) * Real.log (fiberMass p X A y)) := by rw [← hfm]
    _ = ∑ z ∈ (Finset.univ.image (restrictObs X B)).filter (fun z => projObs A z = y),
          -(fiberMass p X B z * Real.log (fiberMass p X A (projObs A z))) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.mp hz).2]

lemma subsetEntropy_submod {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) (S T : Finset (Fin n)) :
    subsetEntropy p X (S ∪ T) + subsetEntropy p X (S ∩ T) ≤
      subsetEntropy p X S + subsetEntropy p X T := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div, subsetEntropy_eq_div, subsetEntropy_eq_div,
    ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2)
  set U := S ∪ T
  set I := S ∩ T
  set imgU := Finset.univ.image (restrictObs X U)
  set imgS := Finset.univ.image (restrictObs X S)
  set imgT := Finset.univ.image (restrictObs X T)
  set imgI := Finset.univ.image (restrictObs X I)
  rw [sum_negMulLog_pullback p X (Finset.subset_union_left (s₁ := S) (s₂ := T)),
    sum_negMulLog_pullback p X (Finset.subset_union_right (s₁ := S) (s₂ := T)),
    sum_negMulLog_pullback p X (Finset.inter_subset_left.trans Finset.subset_union_left)]
  have hUeq : ∑ z ∈ imgU, Real.negMulLog (fiberMass p X U z) =
      ∑ z ∈ imgU, -(fiberMass p X U z * Real.log (fiberMass p X U z)) := by
    refine Finset.sum_congr rfl fun z _ => by simp [Real.negMulLog]
  rw [hUeq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- Define the pointwise KL upper bound term `g z`
  let g : (Fin n → Nat) → ℝ := fun z =>
    if fiberMass p X U z = 0 then 0
    else fiberMass p X S (projObs S z) * fiberMass p X T (projObs T z) /
      fiberMass p X I (projObs I z) - fiberMass p X U z
  have hpt : ∀ z ∈ imgU,
      -(fiberMass p X U z * Real.log (fiberMass p X U z)) +
        -(fiberMass p X U z * Real.log (fiberMass p X I (projObs I z))) -
        (-(fiberMass p X U z * Real.log (fiberMass p X S (projObs S z))) +
          -(fiberMass p X U z * Real.log (fiberMass p X T (projObs T z)))) ≤ g z := by
    intro z hz
    dsimp only [g]
    by_cases hqz : fiberMass p X U z = 0
    · simp [hqz]
    · simp only [hqz, ↓reduceIte]
      rcases Finset.mem_image.mp hz with ⟨ω, _, rfl⟩
      have hqU : 0 < fiberMass p X U (restrictObs X U ω) :=
        lt_of_le_of_ne (fiberMass_nonneg hp X U _) (Ne.symm hqz)
      have hqS : 0 < fiberMass p X S (projObs S (restrictObs X U ω)) := by
        rw [projObs_restrictObs_of_subset X Finset.subset_union_left]
        exact lt_of_lt_of_le hqU (fiberMass_le_of_subset hp X Finset.subset_union_left ω)
      have hqT : 0 < fiberMass p X T (projObs T (restrictObs X U ω)) := by
        rw [projObs_restrictObs_of_subset X Finset.subset_union_right]
        exact lt_of_lt_of_le hqU (fiberMass_le_of_subset hp X Finset.subset_union_right ω)
      have hqI : 0 < fiberMass p X I (projObs I (restrictObs X U ω)) := by
        rw [projObs_restrictObs_of_subset X (Finset.inter_subset_left.trans Finset.subset_union_left)]
        exact lt_of_lt_of_le hqU
          (fiberMass_le_of_subset hp X (Finset.inter_subset_left.trans Finset.subset_union_left) ω)
      set qU := fiberMass p X U (restrictObs X U ω)
      set qS := fiberMass p X S (projObs S (restrictObs X U ω))
      set qT := fiberMass p X T (projObs T (restrictObs X U ω))
      set qI := fiberMass p X I (projObs I (restrictObs X U ω))
      have hratio : 0 < qS * qT / (qU * qI) := by positivity
      have hlog : Real.log (qS * qT / (qU * qI)) ≤ qS * qT / (qU * qI) - 1 :=
        Real.log_le_sub_one_of_pos hratio
      have hlog_eq : Real.log (qS * qT / (qU * qI)) =
          Real.log qS + Real.log qT - Real.log qU - Real.log qI := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hqS) (ne_of_gt hqT),
          Real.log_mul (ne_of_gt hqU) (ne_of_gt hqI)]
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hqU)
      rw [hlog_eq] at hmul
      have hsimp : qU * (qS * qT / (qU * qI) - 1) = qS * qT / qI - qU := by
        field_simp [ne_of_gt hqU, ne_of_gt hqI]
      linarith
  have hsum_le :
      (∑ z ∈ imgU, (-(fiberMass p X U z * Real.log (fiberMass p X U z)) +
          -(fiberMass p X U z * Real.log (fiberMass p X I (projObs I z))))) -
      (∑ z ∈ imgU, (-(fiberMass p X U z * Real.log (fiberMass p X S (projObs S z))) +
          -(fiberMass p X U z * Real.log (fiberMass p X T (projObs T z))))) ≤
      ∑ z ∈ imgU, g z := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hpt
  -- Now bound `∑ z ∈ imgU, g z ≤ 0`.
  suffices hg : ∑ z ∈ imgU, g z ≤ 0 by linarith
  set imgUpos := imgU.filter (fun z => fiberMass p X U z ≠ 0)
  have hg_eq : ∑ z ∈ imgU, g z =
      (∑ z ∈ imgUpos,
        fiberMass p X S (projObs S z) * fiberMass p X T (projObs T z) /
          fiberMass p X I (projObs I z)) -
      ∑ z ∈ imgU, fiberMass p X U z := by
    have h1 : ∑ z ∈ imgU, g z =
        ∑ z ∈ imgUpos,
          (fiberMass p X S (projObs S z) * fiberMass p X T (projObs T z) /
            fiberMass p X I (projObs I z) - fiberMass p X U z) := by
      rw [← Finset.sum_filter_add_sum_filter_not imgU (fun z => fiberMass p X U z ≠ 0)]
      have hzero : ∑ z ∈ imgU.filter (fun z => ¬fiberMass p X U z ≠ 0), g z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        simp only [Finset.mem_filter, not_not] at hz
        simp [g, hz.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp [g, (Finset.mem_filter.mp hz).2]
    have h2 : ∑ z ∈ imgUpos, fiberMass p X U z = ∑ z ∈ imgU, fiberMass p X U z := by
      rw [← Finset.sum_filter_add_sum_filter_not imgU (fun z => fiberMass p X U z ≠ 0)]
      have hzero : ∑ z ∈ imgU.filter (fun z => ¬fiberMass p X U z ≠ 0), fiberMass p X U z = 0 := by
        refine Finset.sum_eq_zero fun z hz => by simpa using (Finset.mem_filter.mp hz).2
      rw [hzero, add_zero]
    rw [h1, Finset.sum_sub_distrib, h2]
  rw [hg_eq, sum_fiberMass_eq_one hp X U]
  -- Map `z ∈ imgUpos` injectively into `(yI, yS, yT)` with `yI ∈ imgIpos`, `yS|_I = yI`, `yT|_I = yI`
  set imgIpos := imgI.filter (fun yI => fiberMass p X I yI ≠ 0)
  let pairOf : (Fin n → Nat) → (Fin n → Nat) × (Fin n → Nat) := fun z => (projObs S z, projObs T z)
  have hpair_inj : Set.InjOn pairOf (imgUpos : Set (Fin n → Nat)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz₁' := (Finset.mem_filter.mp hz₁).1
    have hz₂' := (Finset.mem_filter.mp hz₂).1
    rcases Finset.mem_image.mp hz₁' with ⟨ω₁, _, rfl⟩
    rcases Finset.mem_image.mp hz₂' with ⟨ω₂, _, rfl⟩
    have hS : projObs S (restrictObs X U ω₁) = projObs S (restrictObs X U ω₂) :=
      congrArg Prod.fst hEq
    have hT : projObs T (restrictObs X U ω₁) = projObs T (restrictObs X U ω₂) :=
      congrArg Prod.snd hEq
    funext v
    simp only [restrictObs, U, Finset.mem_union]
    by_cases hvS : v ∈ S
    · have := congrFun hS v
      simp only [projObs, restrictObs, hvS, ↓reduceIte, U, Finset.mem_union, true_or] at this
      simp [hvS, this]
    · by_cases hvT : v ∈ T
      · have := congrFun hT v
        simp only [projObs, restrictObs, hvT, ↓reduceIte, U, Finset.mem_union, or_true] at this
        simp [hvS, hvT, this]
      · simp [hvS, hvT]
  -- Group `imgUpos` by `projObs I z`
  have hmapsI : ∀ z ∈ imgUpos, projObs I z ∈ imgIpos := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzU, hqz⟩
    rcases Finset.mem_image.mp hzU with ⟨ω, _, rfl⟩
    rw [projObs_restrictObs_of_subset X (Finset.inter_subset_left.trans Finset.subset_union_left)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), ?_⟩
    have hpos : 0 < fiberMass p X U (restrictObs X U ω) :=
      lt_of_le_of_ne (fiberMass_nonneg hp X U _) (Ne.symm hqz)
    have hle := fiberMass_le_of_subset hp X (S := I) (T := U)
      (Finset.inter_subset_left.trans Finset.subset_union_left) ω
    linarith
  have hgroup :
      ∑ z ∈ imgUpos,
        fiberMass p X S (projObs S z) * fiberMass p X T (projObs T z) /
          fiberMass p X I (projObs I z) ≤
      ∑ yI ∈ imgIpos, fiberMass p X I yI := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapsI]
    refine Finset.sum_le_sum fun yI hyI => ?_
    have hyI_pos : 0 < fiberMass p X I yI :=
      lt_of_le_of_ne (fiberMass_nonneg hp X I yI) (Ne.symm (Finset.mem_filter.mp hyI).2)
    set fib := imgUpos.filter (fun z => projObs I z = yI)
    set fS := imgS.filter (fun yS => projObs I yS = yI)
    set fT := imgT.filter (fun yT => projObs I yT = yI)
    have hsub : fib.image pairOf ⊆ fS ×ˢ fT := by
      intro ab hab
      rcases Finset.mem_image.mp hab with ⟨z, hz, rfl⟩
      rcases Finset.mem_filter.mp hz with ⟨hzpos, hzI⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hzpos).1 with ⟨ω, _, rfl⟩
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter]
        dsimp only [pairOf]
        refine ⟨?_, ?_⟩
        · rw [projObs_restrictObs_of_subset X Finset.subset_union_left]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ ω)
        · rw [projObs_restrictObs_of_subset X Finset.subset_union_left,
            projObs_restrictObs_of_subset X Finset.inter_subset_left, ← hzI,
            projObs_restrictObs_of_subset X
              (Finset.inter_subset_left.trans Finset.subset_union_left)]
      · rw [Finset.mem_filter]
        dsimp only [pairOf]
        refine ⟨?_, ?_⟩
        · rw [projObs_restrictObs_of_subset X Finset.subset_union_right]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ ω)
        · rw [projObs_restrictObs_of_subset X Finset.subset_union_right,
            projObs_restrictObs_of_subset X Finset.inter_subset_right, ← hzI,
            projObs_restrictObs_of_subset X
              (Finset.inter_subset_left.trans Finset.subset_union_left)]
    have hstep1 :
        ∑ z ∈ fib,
          fiberMass p X S (projObs S z) * fiberMass p X T (projObs T z) /
            fiberMass p X I (projObs I z) =
        ∑ ab ∈ fib.image pairOf,
          fiberMass p X S ab.1 * fiberMass p X T ab.2 / fiberMass p X I yI := by
      rw [Finset.sum_image (fun a ha b hb hEq =>
        hpair_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hEq)]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hstep1]
    have hstep2 :
        ∑ ab ∈ fib.image pairOf,
          fiberMass p X S ab.1 * fiberMass p X T ab.2 / fiberMass p X I yI ≤
        ∑ ab ∈ fS ×ˢ fT,
          fiberMass p X S ab.1 * fiberMass p X T ab.2 / fiberMass p X I yI := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ab _ _ => ?_
      have h1 := fiberMass_nonneg hp X S ab.1
      have h2 := fiberMass_nonneg hp X T ab.2
      positivity
    have hstep3 :
        ∑ ab ∈ fS ×ˢ fT,
          fiberMass p X S ab.1 * fiberMass p X T ab.2 / fiberMass p X I yI =
        fiberMass p X I yI := by
      rw [← Finset.sum_div, Finset.sum_product]
      have hprod :
          ∑ yS ∈ fS, ∑ yT ∈ fT, fiberMass p X S yS * fiberMass p X T yT =
          (∑ yS ∈ fS, fiberMass p X S yS) * (∑ yT ∈ fT, fiberMass p X T yT) := by
        rw [Finset.sum_mul_sum]
      rw [hprod]
      have hsumS : ∑ yS ∈ fS, fiberMass p X S yS = fiberMass p X I yI :=
        (fiberMass_subset_eq_sum p X Finset.inter_subset_left yI).symm
      have hsumT : ∑ yT ∈ fT, fiberMass p X T yT = fiberMass p X I yI :=
        (fiberMass_subset_eq_sum p X Finset.inter_subset_right yI).symm
      rw [hsumS, hsumT]
      field_simp [ne_of_gt hyI_pos]
    linarith
  have hsumI : ∑ yI ∈ imgIpos, fiberMass p X I yI = 1 := by
    rw [← sum_fiberMass_eq_one hp X I,
      ← Finset.sum_filter_add_sum_filter_not imgI (fun yI => fiberMass p X I yI ≠ 0)]
    have hzero : ∑ yI ∈ imgI.filter (fun yI => ¬fiberMass p X I yI ≠ 0), fiberMass p X I yI = 0 := by
      refine Finset.sum_eq_zero fun yI hyI => by simpa using (Finset.mem_filter.mp hyI).2
    rw [hzero, add_zero]
  linarith

theorem subsetEntropy_isPolymatroid {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) :
    IsPolymatroid (subsetEntropy p X) :=
  ⟨subsetEntropy_empty hp X,
   fun _ _ hST => subsetEntropy_mono hp X hST,
   fun S T => subsetEntropy_submod hp X S T⟩

/-! ### Closure inclusion `E(G) ⊆ P(G)` via compactness -/

lemma polymatroid_nonneg {n : Nat} {h : Finset (Fin n) → ℝ} (hh : IsPolymatroid h)
    (S : Finset (Fin n)) : 0 ≤ h S := by
  rw [← hh.1]
  exact hh.2.1 ∅ S (Finset.empty_subset S)

lemma polymatroid_le_sum_singletons {n : Nat} {h : Finset (Fin n) → ℝ} (hh : IsPolymatroid h)
    (S : Finset (Fin n)) : h S ≤ ∑ v ∈ S, h {v} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub := hh.2.2 {a} s
    have hinter : ({a} : Finset (Fin n)) ∩ s = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; exact ha
    rw [hinter, hh.1, add_zero, Finset.singleton_union] at hsub
    linarith

theorem pairEntropyClosure_sub_pairPolymatroid {n : Nat} (G : SimpleGraph (Fin n))
    (f : Finset (Fin n) → ℝ) (hf : InPairEntropyClosure G f) :
    InPairPolymatroid G f := by
  classical
  have hseq : ∀ k : ℕ, ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧ ∀ S : Finset (Fin n), Observed G S →
        |subsetEntropy p X S - f S| < 1 / ((k : ℝ) + 1) := by
    intro k
    exact hf (1 / ((k : ℝ) + 1)) (by positivity)
  choose m p X hp hclose using hseq
  let h : ℕ → Finset (Fin n) → ℝ := fun k => subsetEntropy (p k) (X k)
  let B : ℝ := ∑ v : Fin n, (|f {v}| + 1)
  have hB_mem : ∀ k : ℕ, h k ∈ Set.pi Set.univ (fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) B) := by
    intro k S _
    have hpoly : IsPolymatroid (h k) := subsetEntropy_isPolymatroid (hp k) (X k)
    refine ⟨polymatroid_nonneg hpoly S, ?_⟩
    calc h k S ≤ ∑ v ∈ S, h k {v} := polymatroid_le_sum_singletons hpoly S
      _ ≤ ∑ v ∈ S, (|f {v}| + 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hobs : Observed G {v} := Or.inl ⟨v, rfl⟩
          have hc := hclose k {v} hobs
          have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h2 := (abs_lt.mp hc).2
          have h3 := le_abs_self (f {v})
          linarith
      _ ≤ ∑ v : Fin n, (|f {v}| + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => ?_
          positivity
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Finset (Fin n) => Set.Icc (0 : ℝ) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  rcases hcomp.tendsto_subseq hB_mem with ⟨hlim, _, φ, hφ_mono, hφ_lim⟩
  have hpt : ∀ S : Finset (Fin n), Tendsto (fun k => h (φ k) S) atTop (𝓝 (hlim S)) := fun S =>
    (continuous_apply S).continuousAt.tendsto.comp hφ_lim
  refine ⟨hlim, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hzero : ∀ k, h (φ k) ∅ = 0 := fun k => subsetEntropy_empty (hp (φ k)) (X (φ k))
    have ht0 : Tendsto (fun k => h (φ k) ∅) atTop (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpt ∅) ht0
  · intro S T hST
    exact le_of_tendsto_of_tendsto (hpt S) (hpt T)
      (Eventually.of_forall fun k => subsetEntropy_mono (hp (φ k)) (X (φ k)) hST)
  · intro S T
    exact le_of_tendsto_of_tendsto ((hpt (S ∪ T)).add (hpt (S ∩ T)))
      ((hpt S).add (hpt T))
      (Eventually.of_forall fun k => subsetEntropy_submod (hp (φ k)) (X (φ k)) S T)
  · intro S hobs
    have hdist : Tendsto (fun k => h (φ k) S) atTop (𝓝 (f S)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have hk1 : (N : ℝ) ≤ (φ k : ℝ) := by
        exact_mod_cast le_trans hk (hφ_mono.id_le k)
      have hinv : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact lt_trans (hclose (φ k) S hobs) hinv
    exact tendsto_nhds_unique (hpt S) hdist

/-! ### Copy Lemma and pure-kernel Zhang–Yeung inequality -/

/-- Copy construction on `Fin (m * m)`: given `(X₀, X₁, X₂, X₃)` with distribution `p`,
produce a 5-variable distribution `(A, B, C, D, R)` where `R` is a conditional copy of `A`
given `(C, D)` independent of `(A, B)` given `(C, D)`. -/
noncomputable def copyProb {m : Nat} (p : Fin m → ℝ) (X : Fin 4 → Fin m → Nat) :
    Fin (m * m) → ℝ :=
  fun idx =>
    let pair := finProdFinEquiv.symm idx
    let ω₁ := pair.1
    let ω₂ := pair.2
    let qCD := fiberMass p X ({2, 3} : Finset (Fin 4)) (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁)
    if restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ = restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ ∧
        qCD ≠ 0
    then p ω₁ * p ω₂ / qCD
    else 0

def copyVars {m : Nat} (X : Fin 4 → Fin m → Nat) : Fin 5 → Fin (m * m) → Nat :=
  fun v idx =>
    let pair := finProdFinEquiv.symm idx
    if hv : v.val < 4 then X ⟨v.val, hv⟩ pair.1 else X 0 pair.2

lemma copyProb_nonneg {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p) (X : Fin 4 → Fin m → Nat)
    (idx : Fin (m * m)) : 0 ≤ copyProb p X idx := by
  unfold copyProb
  dsimp only
  split_ifs with h
  · have hq : 0 ≤ fiberMass p X {2, 3} (restrictObs X {2, 3} (finProdFinEquiv.symm idx).1) :=
      fiberMass_nonneg hp X {2, 3} _
    have h1 := hp.1 (finProdFinEquiv.symm idx).1
    have h2 := hp.1 (finProdFinEquiv.symm idx).2
    positivity
  · exact le_rfl

lemma sum_copyProb_snd {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p) (X : Fin 4 → Fin m → Nat)
    (ω₁ : Fin m) :
    ∑ ω₂ : Fin m, copyProb p X (finProdFinEquiv (ω₁, ω₂)) = p ω₁ := by
  have hsimp : ∀ ω₂ : Fin m, copyProb p X (finProdFinEquiv (ω₁, ω₂)) =
      if restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ = restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ ∧
          fiberMass p X ({2, 3} : Finset (Fin 4))
            (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁) ≠ 0
      then p ω₁ * p ω₂ /
        fiberMass p X ({2, 3} : Finset (Fin 4)) (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁)
      else 0 := by
    intro ω₂
    unfold copyProb
    simp only [Equiv.symm_apply_apply, eq_comm]
  simp_rw [hsimp]
  set qCD := fiberMass p X ({2, 3} : Finset (Fin 4)) (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁)
  by_cases hq : qCD = 0
  · simp only [hq, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero]
    have hle : p ω₁ ≤ qCD := by
      unfold qCD fiberMass
      exact Finset.single_le_sum (fun ω _ => hp.1 ω) (by simp)
    linarith [hp.1 ω₁]
  · simp only [hq, ne_eq, not_false_eq_true, and_true]
    rw [← Finset.sum_filter]
    have hfactor :
        ∑ ω₂ ∈ Finset.univ.filter
          (fun ω₂ => restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ =
            restrictObs X ({2, 3} : Finset (Fin 4)) ω₁),
          p ω₁ * p ω₂ / qCD =
        p ω₁ * (∑ ω₂ ∈ Finset.univ.filter
          (fun ω₂ => restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ =
            restrictObs X ({2, 3} : Finset (Fin 4)) ω₁), p ω₂) / qCD := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hfactor]
    change p ω₁ * qCD / qCD = p ω₁
    field_simp [hq]

lemma copyProb_symm {m : Nat} (p : Fin m → ℝ) (X : Fin 4 → Fin m → Nat) (ω₁ ω₂ : Fin m) :
    copyProb p X (finProdFinEquiv (ω₁, ω₂)) = copyProb p X (finProdFinEquiv (ω₂, ω₁)) := by
  unfold copyProb
  simp only [Equiv.symm_apply_apply]
  by_cases h : restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ =
      restrictObs X ({2, 3} : Finset (Fin 4)) ω₂
  · rw [h]
    simp only [true_and]
    split_ifs <;> ring
  · have h' : ¬(restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ =
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁) := Ne.symm h
    simp [h, h']

lemma copyProb_isProbDist {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 4 → Fin m → Nat) :
    IsProbDist (copyProb p X) := by
  refine ⟨copyProb_nonneg hp X, ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [sum_copyProb_snd hp X]
  exact hp.2

/-- Lift a subset `S : Finset (Fin 4)` into `Fin 5` via `Fin.castSucc`. -/
def lift4 {n : Nat} (f : Fin 4 → Fin n) (S : Finset (Fin 4)) : Finset (Fin n) :=
  S.image f

private lemma subsetEntropy_relabel {n₁ n₂ m : Nat} {p : Fin m → ℝ}
    (X₁ : Fin n₁ → Fin m → Nat) (X₂ : Fin n₂ → Fin m → Nat)
    (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂))
    (hSame : ∀ ω₁ ω₂ : Fin m,
      restrictObs X₁ S₁ ω₁ = restrictObs X₁ S₁ ω₂ ↔
      restrictObs X₂ S₂ ω₁ = restrictObs X₂ S₂ ω₂) :
    subsetEntropy p X₁ S₁ = subsetEntropy p X₂ S₂ := by
  classical
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div]
  congr 1
  by_cases hm : m = 0
  · subst hm
    simp
  let iFun : (Fin n₁ → Nat) → (Fin n₂ → Nat) := fun y =>
    if h : ∃ ω : Fin m, restrictObs X₁ S₁ ω = y then
      restrictObs X₂ S₂ (Classical.choose h)
    else fun _ => 0
  let jFun : (Fin n₂ → Nat) → (Fin n₁ → Nat) := fun z =>
    if h : ∃ ω : Fin m, restrictObs X₂ S₂ ω = z then
      restrictObs X₁ S₁ (Classical.choose h)
    else fun _ => 0
  refine Finset.sum_nbij' iFun jFun ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
    have hex : ∃ ω', restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ ω := ⟨ω, rfl⟩
    simp only [iFun, hex, ↓reduceDIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, _, rfl⟩
    have hex : ∃ ω', restrictObs X₂ S₂ ω' = restrictObs X₂ S₂ ω := ⟨ω, rfl⟩
    simp only [jFun, hex, ↓reduceDIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
    have hex1 : ∃ ω', restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ ω := ⟨ω, rfl⟩
    have hω₁ : restrictObs X₁ S₁ (Classical.choose hex1) = restrictObs X₁ S₁ ω :=
      Classical.choose_spec hex1
    have hi : iFun (restrictObs X₁ S₁ ω) = restrictObs X₂ S₂ (Classical.choose hex1) := by
      simp only [iFun, hex1, ↓reduceDIte]
    rw [hi]
    have hex2 : ∃ ω', restrictObs X₂ S₂ ω' = restrictObs X₂ S₂ (Classical.choose hex1) :=
      ⟨Classical.choose hex1, rfl⟩
    have hj : jFun (restrictObs X₂ S₂ (Classical.choose hex1)) =
        restrictObs X₁ S₁ (Classical.choose hex2) := by
      simp only [jFun, hex2, ↓reduceDIte]
    rw [hj]
    have hω₂ : restrictObs X₂ S₂ (Classical.choose hex2) =
        restrictObs X₂ S₂ (Classical.choose hex1) := Classical.choose_spec hex2
    rw [(hSame _ _).mpr hω₂, hω₁]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, _, rfl⟩
    have hex1 : ∃ ω', restrictObs X₂ S₂ ω' = restrictObs X₂ S₂ ω := ⟨ω, rfl⟩
    have hω₁ : restrictObs X₂ S₂ (Classical.choose hex1) = restrictObs X₂ S₂ ω :=
      Classical.choose_spec hex1
    have hj : jFun (restrictObs X₂ S₂ ω) = restrictObs X₁ S₁ (Classical.choose hex1) := by
      simp only [jFun, hex1, ↓reduceDIte]
    rw [hj]
    have hex2 : ∃ ω', restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ (Classical.choose hex1) :=
      ⟨Classical.choose hex1, rfl⟩
    have hi : iFun (restrictObs X₁ S₁ (Classical.choose hex1)) =
        restrictObs X₂ S₂ (Classical.choose hex2) := by
      simp only [iFun, hex2, ↓reduceDIte]
    rw [hi]
    have hω₂ : restrictObs X₁ S₁ (Classical.choose hex2) =
        restrictObs X₁ S₁ (Classical.choose hex1) := Classical.choose_spec hex2
    rw [(hSame _ _).mp hω₂, hω₁]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
    have hex1 : ∃ ω', restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ ω := ⟨ω, rfl⟩
    have hω₁ : restrictObs X₁ S₁ (Classical.choose hex1) = restrictObs X₁ S₁ ω :=
      Classical.choose_spec hex1
    have hi : iFun (restrictObs X₁ S₁ ω) = restrictObs X₂ S₂ (Classical.choose hex1) := by
      simp only [iFun, hex1, ↓reduceDIte]
    rw [hi]
    congr 1
    unfold fiberMass
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ ω
        ↔ restrictObs X₁ S₁ ω' = restrictObs X₁ S₁ (Classical.choose hex1) := by rw [hω₁]
      _ ↔ restrictObs X₂ S₂ ω' = restrictObs X₂ S₂ (Classical.choose hex1) := hSame _ _

lemma copy_marginal_orig {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 4 → Fin m → Nat) (S : Finset (Fin 4)) :
    subsetEntropy (copyProb p X) (copyVars X) (S.image Fin.castSucc) = subsetEntropy p X S := by
  classical
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div]
  congr 1
  -- Bijection between images via extending/restricting `Fin 4 → Nat` to `Fin 5 → Nat`
  let ext5 : (Fin 4 → Nat) → (Fin 5 → Nat) := fun y v =>
    if hv : v.val < 4 then y ⟨v.val, hv⟩ else 0
  let res4 : (Fin 5 → Nat) → (Fin 4 → Nat) := fun y v => y v.castSucc
  have hobs : ∀ ω₁ ω₂ : Fin m,
      restrictObs (copyVars X) (S.image Fin.castSucc) (finProdFinEquiv (ω₁, ω₂)) =
      ext5 (restrictObs X S ω₁) := by
    intro ω₁ ω₂
    funext v
    simp only [restrictObs, ext5, copyVars, Equiv.symm_apply_apply]
    by_cases hv : v.val < 4
    · have hmem : v ∈ S.image Fin.castSucc ↔ ⟨v.val, hv⟩ ∈ S := by
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hw; exact ⟨⟨v.val, hv⟩, hw, by ext; rfl⟩
      simp [hv, hmem]
    · have hnot : v ∉ S.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro w _ hw
        have : w.val < 4 := w.isLt
        have : v.val = w.val := by rw [← hw]; rfl
        omega
      simp [hv, hnot]
  have himg : Finset.univ.image (restrictObs (copyVars X) (S.image Fin.castSucc)) =
      (Finset.univ.image (restrictObs X S)).image ext5 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, rfl⟩
      rcases eq_or_ne m 0 with rfl | _
      · exact Fin.elim0 idx
      · set pr := finProdFinEquiv.symm idx
        have hidx : idx = finProdFinEquiv (pr.1, pr.2) := (Equiv.apply_symm_apply _ _).symm
        rw [hidx, hobs]
        exact ⟨restrictObs X S pr.1, ⟨pr.1, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ω₁, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (ω₁, ω₁), hobs ω₁ ω₁⟩
  rw [himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    unfold fiberMass
    have hcomp :
        ∑ idx ∈ Finset.univ.filter
          (fun idx : Fin (m * m) =>
            restrictObs (copyVars X) (S.image Fin.castSucc) idx = ext5 y),
          copyProb p X idx =
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin m × Fin m =>
            restrictObs (copyVars X) (S.image Fin.castSucc) (finProdFinEquiv x) = ext5 y),
          copyProb p X (finProdFinEquiv x) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv]
    have hfilt :
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin m × Fin m =>
            restrictObs (copyVars X) (S.image Fin.castSucc) (finProdFinEquiv x) = ext5 y),
          copyProb p X (finProdFinEquiv x) =
        ∑ ω₁ ∈ Finset.univ.filter (fun ω₁ : Fin m => restrictObs X S ω₁ = y),
          ∑ ω₂ : Fin m, copyProb p X (finProdFinEquiv (ω₁, ω₂)) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      by_cases h1 : restrictObs X S ω₁ = y
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        rw [hobs, h1]; simp
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun ω₂ _ => ?_
        have h2 : ext5 (restrictObs X S ω₁) ≠ ext5 y := by
          intro hc; apply h1; funext v; have := congrFun hc v.castSucc; simpa [ext5] using this
        rw [hobs]; simp [h2]
    rw [hcomp, hfilt]
    refine Finset.sum_congr rfl fun ω₁ _ => sum_copyProb_snd hp X ω₁
  · intro y₁ _ y₂ _ h
    funext v
    have := congrFun h v.castSucc
    simpa [ext5] using this

lemma copy_marginal_copy {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 4 → Fin m → Nat) (T : Finset (Fin 4)) (hT : T ⊆ {2, 3}) :
    subsetEntropy (copyProb p X) (copyVars X) (insert (4 : Fin 5) (T.image Fin.castSucc)) =
      subsetEntropy p X (insert (0 : Fin 4) T) := by
  classical
  -- Use symmetry `copyProb (ω₁, ω₂) = copyProb (ω₂, ω₁)` and `copy_marginal_orig`!
  -- Specifically, swapping `(ω₁, ω₂)` preserves `copyProb` AND for `copyProb (ω₁, ω₂) ≠ 0`,
  -- `obs_{2,3}(ω₁) = obs_{2,3}(ω₂)`, so `(X 0 ω₂, X|_{T} ω₁) = (X 0 ω₂, X|_{T} ω₂)`!
  rw [← copy_marginal_orig hp X (insert 0 T)]
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div]
  congr 1
  -- Show that on `{idx | copyProb idx ≠ 0}`, the fibers of `S_R = insert 4 (T.image castSucc)`
  -- and `S_A = (insert 0 T).image castSucc` have identical nonzero fiber masses under `swap`!
  let S_R : Finset (Fin 5) := insert 4 (T.image Fin.castSucc)
  let S_A : Finset (Fin 5) := (insert 0 T).image Fin.castSucc
  -- Map `Fin 5 → Nat` swapping coordinate 0 and 4:
  let swap04 : (Fin 5 → Nat) → (Fin 5 → Nat) := fun y v =>
    if v = 0 then y 4 else if v = 4 then y 0 else y v
  have hswap_inv : ∀ y, swap04 (swap04 y) = y := by
    intro y; funext v; fin_cases v <;> simp [swap04]
  -- Swap on `Fin (m*m)`:
  let swapIdx : Fin (m * m) ≃ Fin (m * m) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin m)).trans finProdFinEquiv)
  have hswapProb : ∀ idx, copyProb p X (swapIdx idx) = copyProb p X idx := by
    intro idx
    dsimp only [swapIdx, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
    have h1 := copyProb_symm p X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
    rwa [Equiv.apply_symm_apply] at h1
  have hswapObs : ∀ idx, copyProb p X idx ≠ 0 →
      restrictObs (copyVars X) S_R idx = swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) := by
    intro idx hnz
    have hCD : restrictObs X ({2, 3} : Finset (Fin 4)) (finProdFinEquiv.symm idx).1 =
        restrictObs X ({2, 3} : Finset (Fin 4)) (finProdFinEquiv.symm idx).2 := by
      unfold copyProb at hnz
      dsimp only at hnz
      by_contra hc
      exact hnz (by simp only [hc, false_and, ↓reduceIte])
    funext v
    have h0notT : (0 : Fin 4) ∉ T := fun h => by
      have := hT h; simp at this
    fin_cases v
    · -- v = 0
      have h0R : (0 : Fin 5) ∉ S_R := by
        simp only [S_R, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨by decide, fun w hw hEq => ?_⟩
        have : w = 0 := by ext; simpa using congrArg Fin.val hEq
        exact h0notT (this ▸ hw)
      have h4A : (4 : Fin 5) ∉ S_A := by
        simp only [S_A, Finset.mem_image, not_exists, not_and]
        intro w _ hEq
        have hval : w.val = 4 := by simpa using congrArg Fin.val hEq
        have := w.isLt
        omega
      change (if (0 : Fin 5) ∈ S_R then _ else 0) =
        (if (0 : Fin 5) = 0 then (if (4 : Fin 5) ∈ S_A then _ else 0) else _)
      simp [h0R, h4A]
    · -- v = 1
      have h1notT : (1 : Fin 4) ∉ T := fun h => by
        have := hT h; simp at this
      have h1R : (1 : Fin 5) ∉ S_R := by
        simp only [S_R, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨by decide, fun w hw hEq => ?_⟩
        have : w = 1 := by ext; simpa using congrArg Fin.val hEq
        exact h1notT (this ▸ hw)
      have h1A : (1 : Fin 5) ∉ S_A := by
        simp only [S_A, Finset.mem_image, Finset.mem_insert, not_exists, not_and]
        intro w hw hEq
        have hw1 : w = 1 := by ext; simpa using congrArg Fin.val hEq
        rcases hw with rfl | hw
        · exact absurd hw1 (by decide)
        · exact h1notT (hw1 ▸ hw)
      change (if (1 : Fin 5) ∈ S_R then _ else 0) =
        swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) 1
      simp [swap04, restrictObs, h1R, h1A]
    · -- v = 2
      have h2eq : X 2 (finProdFinEquiv.symm idx).1 = X 2 (finProdFinEquiv.symm idx).2 := by
        have := congrFun hCD 2; simpa [restrictObs] using this
      have h2R : (2 : Fin 5) ∈ S_R ↔ (2 : Fin 4) ∈ T := by
        simp only [S_R, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (h | ⟨w, hw, hEq⟩)
          · exact absurd h (by decide)
          · have : w = 2 := by ext; simpa using congrArg Fin.val hEq
            rwa [← this]
        · intro hw; exact Or.inr ⟨2, hw, rfl⟩
      have h2A : (2 : Fin 5) ∈ S_A ↔ (2 : Fin 4) ∈ T := by
        simp only [S_A, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨w, hw, hEq⟩
          have hw2 : w = 2 := by ext; simpa using congrArg Fin.val hEq
          rcases hw with rfl | hw
          · exact absurd hw2 (by decide)
          · rwa [← hw2]
        · intro hw; exact ⟨2, Or.inr hw, rfl⟩
      change restrictObs (copyVars X) S_R idx 2 =
        swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) 2
      have hsw2 : swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) 2 =
          restrictObs (copyVars X) S_A (swapIdx idx) 2 := by
        simp [swap04]
      rw [hsw2]
      simp only [restrictObs, h2R, h2A]
      by_cases h2T : (2 : Fin 4) ∈ T
      · simp only [h2T, ↓reduceIte, copyVars, swapIdx, Equiv.trans_apply,
          Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap]
        simpa using h2eq
      · simp [h2T]
    · -- v = 3
      have h3eq : X 3 (finProdFinEquiv.symm idx).1 = X 3 (finProdFinEquiv.symm idx).2 := by
        have := congrFun hCD 3; simpa [restrictObs] using this
      have h3R : (3 : Fin 5) ∈ S_R ↔ (3 : Fin 4) ∈ T := by
        simp only [S_R, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (h | ⟨w, hw, hEq⟩)
          · exact absurd h (by decide)
          · have : w = 3 := by ext; simpa using congrArg Fin.val hEq
            rwa [← this]
        · intro hw; exact Or.inr ⟨3, hw, rfl⟩
      have h3A : (3 : Fin 5) ∈ S_A ↔ (3 : Fin 4) ∈ T := by
        simp only [S_A, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨w, hw, hEq⟩
          have hw3 : w = 3 := by ext; simpa using congrArg Fin.val hEq
          rcases hw with rfl | hw
          · exact absurd hw3 (by decide)
          · rwa [← hw3]
        · intro hw; exact ⟨3, Or.inr hw, rfl⟩
      change restrictObs (copyVars X) S_R idx 3 =
        swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) 3
      have hsw3 : swap04 (restrictObs (copyVars X) S_A (swapIdx idx)) 3 =
          restrictObs (copyVars X) S_A (swapIdx idx) 3 := by
        simp [swap04]
      rw [hsw3]
      simp only [restrictObs, h3R, h3A]
      by_cases h3T : (3 : Fin 4) ∈ T
      · simp only [h3T, ↓reduceIte, copyVars, swapIdx, Equiv.trans_apply,
          Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap]
        simpa using h3eq
      · simp [h3T]
    · -- v = 4
      have h4R : (4 : Fin 5) ∈ S_R := Finset.mem_insert_self 4 _
      have h0A : (0 : Fin 5) ∈ S_A := Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 T, rfl⟩
      simp [swap04, restrictObs, h4R, h0A, copyVars, swapIdx]
  -- Drop zero-mass fibers on both sides, then match via `swap04`
  have hdrop : ∀ S : Finset (Fin 5),
      ∑ y ∈ Finset.univ.image (restrictObs (copyVars X) S),
        Real.negMulLog (fiberMass (copyProb p X) (copyVars X) S y) =
      ∑ y ∈ (Finset.univ.image (restrictObs (copyVars X) S)).filter
        (fun y => fiberMass (copyProb p X) (copyVars X) S y ≠ 0),
        Real.negMulLog (fiberMass (copyProb p X) (copyVars X) S y) := by
    intro S
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.image (restrictObs (copyVars X) S))
      (fun y => fiberMass (copyProb p X) (copyVars X) S y ≠ 0)]
    have h0 : ∑ y ∈ (Finset.univ.image (restrictObs (copyVars X) S)).filter
        (fun y => ¬fiberMass (copyProb p X) (copyVars X) S y ≠ 0),
        Real.negMulLog (fiberMass (copyProb p X) (copyVars X) S y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have := (Finset.mem_filter.mp hy).2
      push Not at this
      rw [this, Real.negMulLog_zero]
    rw [h0, add_zero]
  rw [hdrop S_R, hdrop S_A]
  have hmass_eq : ∀ y : Fin 5 → Nat,
      fiberMass (copyProb p X) (copyVars X) S_R y =
      fiberMass (copyProb p X) (copyVars X) S_A (swap04 y) := by
    intro y
    unfold fiberMass
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp swapIdx]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hnz : copyProb p X idx = 0
    · have hnz' : copyProb p X (swapIdx idx) = 0 := by rwa [hswapProb]
      simp [hnz, hnz']
    · have hnz' : copyProb p X (swapIdx idx) ≠ 0 := by rwa [hswapProb]
      have h1 := hswapObs (swapIdx idx) hnz'
      have hswap2 : swapIdx (swapIdx idx) = idx := by
        dsimp only [swapIdx, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
        rw [Equiv.symm_apply_apply]
        exact Equiv.apply_symm_apply finProdFinEquiv idx
      rw [hswap2] at h1
      rw [h1, hswapProb]
      have hiff : swap04 (restrictObs (copyVars X) S_A idx) = y ↔
          restrictObs (copyVars X) S_A idx = swap04 y := by
        constructor
        · intro h; rw [← h, hswap_inv]
        · intro h; rw [h, hswap_inv]
      simp [hiff]
  refine Finset.sum_nbij' swap04 swap04 ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨_, hnz⟩
    have hnzA : fiberMass (copyProb p X) (copyVars X) S_A (swap04 y) ≠ 0 := by
      rwa [← hmass_eq]
    refine Finset.mem_filter.mpr ⟨?_, hnzA⟩
    -- Since fiber mass is nonzero, there exists `idx` in the fiber
    by_contra hnot
    apply hnzA
    unfold fiberMass
    refine Finset.sum_eq_zero fun idx hidx => ?_
    exfalso
    apply hnot
    rw [← (Finset.mem_filter.mp hidx).2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ idx)
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, hnz⟩
    have hnzR : fiberMass (copyProb p X) (copyVars X) S_R (swap04 z) ≠ 0 := by
      rw [hmass_eq, hswap_inv]; exact hnz
    refine Finset.mem_filter.mpr ⟨?_, hnzR⟩
    by_contra hnot
    apply hnzR
    unfold fiberMass
    refine Finset.sum_eq_zero fun idx hidx => ?_
    exfalso
    apply hnot
    rw [← (Finset.mem_filter.mp hidx).2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ idx)
  · intro y _; exact hswap_inv y
  · intro z _; exact hswap_inv z
  · intro y _; rw [hmass_eq]

lemma copy_cond_indep {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 4 → Fin m → Nat) :
    subsetEntropy (copyProb p X) (copyVars X) Finset.univ +
      subsetEntropy (copyProb p X) (copyVars X) {2, 3} =
    subsetEntropy (copyProb p X) (copyVars X) {0, 1, 2, 3} +
      subsetEntropy (copyProb p X) (copyVars X) {2, 3, 4} := by
  classical
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [subsetEntropy_eq_div, subsetEntropy_eq_div, subsetEntropy_eq_div, subsetEntropy_eq_div,
    ← add_div, ← add_div]
  congr 1
  -- Set shorthands for the 4 subsets of `Fin 5`
  set S_all : Finset (Fin 5) := Finset.univ
  set S_CD : Finset (Fin 5) := {2, 3}
  set S_4 : Finset (Fin 5) := {0, 1, 2, 3}
  set S_RCD : Finset (Fin 5) := {2, 3, 4}
  -- Rewrite all four entropies pulled back to `img_all`!
  have hCD_sub : S_CD ⊆ S_all := Finset.subset_univ _
  have h4_sub : S_4 ⊆ S_all := Finset.subset_univ _
  have hRCD_sub : S_RCD ⊆ S_all := Finset.subset_univ _
  rw [sum_negMulLog_pullback (copyProb p X) (copyVars X) hCD_sub,
    sum_negMulLog_pullback (copyProb p X) (copyVars X) h4_sub,
    sum_negMulLog_pullback (copyProb p X) (copyVars X) hRCD_sub]
  have hall_eq :
      ∑ z ∈ Finset.univ.image (restrictObs (copyVars X) S_all),
        Real.negMulLog (fiberMass (copyProb p X) (copyVars X) S_all z) =
      ∑ z ∈ Finset.univ.image (restrictObs (copyVars X) S_all),
        -(fiberMass (copyProb p X) (copyVars X) S_all z *
          Real.log (fiberMass (copyProb p X) (copyVars X) S_all z)) := by
    refine Finset.sum_congr rfl fun z _ => by simp [Real.negMulLog]
  rw [hall_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- Prove term-by-term equality for every `z ∈ img_all` using the factorization
  -- `q_all(z) * q_CD(z|_CD) = q_4(z|_4) * q_RCD(z|_RCD)`!
  refine Finset.sum_congr rfl fun z hz => ?_
  set qAll := fiberMass (copyProb p X) (copyVars X) S_all z
  set qCD := fiberMass (copyProb p X) (copyVars X) S_CD (projObs S_CD z)
  set q4 := fiberMass (copyProb p X) (copyVars X) S_4 (projObs S_4 z)
  set qRCD := fiberMass (copyProb p X) (copyVars X) S_RCD (projObs S_RCD z)
  by_cases hqAll : qAll = 0
  · simp [hqAll]
  -- Prove `qAll * qCD = q4 * qRCD` and positivity of all four masses
  have hcp := copyProb_isProbDist hp X
  rcases Finset.mem_image.mp hz with ⟨idx₀, _, rfl⟩
  have hqAll_pos : 0 < qAll := lt_of_le_of_ne (fiberMass_nonneg hcp _ _ _) (Ne.symm hqAll)
  have hqCD_pos : 0 < qCD := by
    change 0 < fiberMass (copyProb p X) (copyVars X) S_CD
      (projObs S_CD (restrictObs (copyVars X) S_all idx₀))
    rw [projObs_restrictObs_of_subset _ hCD_sub]
    exact lt_of_lt_of_le hqAll_pos (fiberMass_le_of_subset hcp _ hCD_sub idx₀)
  have hq4_pos : 0 < q4 := by
    change 0 < fiberMass (copyProb p X) (copyVars X) S_4
      (projObs S_4 (restrictObs (copyVars X) S_all idx₀))
    rw [projObs_restrictObs_of_subset _ h4_sub]
    exact lt_of_lt_of_le hqAll_pos (fiberMass_le_of_subset hcp _ h4_sub idx₀)
  have hqRCD_pos : 0 < qRCD := by
    change 0 < fiberMass (copyProb p X) (copyVars X) S_RCD
      (projObs S_RCD (restrictObs (copyVars X) S_all idx₀))
    rw [projObs_restrictObs_of_subset _ hRCD_sub]
    exact lt_of_lt_of_le hqAll_pos (fiberMass_le_of_subset hcp _ hRCD_sub idx₀)
  -- Since `qAll > 0`, pick an actual `idx₁` in the fiber with `copyProb p X idx₁ > 0`
  have hex : ∃ idx₁ : Fin (m * m),
      restrictObs (copyVars X) S_all idx₁ = restrictObs (copyVars X) S_all idx₀ ∧
      copyProb p X idx₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hqAll
    unfold qAll fiberMass
    refine Finset.sum_eq_zero fun idx hidx => h idx (Finset.mem_filter.mp hidx).2
  rcases hex with ⟨idx₁, hobs₁, hnz₁⟩
  set ω₁₀ := (finProdFinEquiv.symm idx₁).1
  set ω₂₀ := (finProdFinEquiv.symm idx₁).2
  have hidx₁ : idx₁ = finProdFinEquiv (ω₁₀, ω₂₀) := (Equiv.apply_symm_apply _ _).symm
  have hCD₁ : restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀ =
      restrictObs X ({2, 3} : Finset (Fin 4)) ω₂₀ ∧
      fiberMass p X ({2, 3} : Finset (Fin 4))
        (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀) ≠ 0 := by
    unfold copyProb at hnz₁
    dsimp only at hnz₁
    by_contra hc
    exact hnz₁ (ite_eq_right_iff.mpr fun h => absurd h hc)
  set dCD := fiberMass p X ({2, 3} : Finset (Fin 4))
    (restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀)
  have hdCD_ne : dCD ≠ 0 := hCD₁.2
  -- Helper: compute each of `qAll, qCD, q4, qRCD` in terms of `p` on `Fin m`
  have hqAll_val : qAll =
      (∑ ω₁ ∈ Finset.univ.filter (fun ω₁ => restrictObs X Finset.univ ω₁ =
          restrictObs X Finset.univ ω₁₀), p ω₁) *
      (∑ ω₂ ∈ Finset.univ.filter (fun ω₂ =>
          restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
          restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀), p ω₂) / dCD := by
    unfold qAll fiberMass
    rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_div]
    -- Compare double sums over `(ω₁, ω₂)`
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hcond :
        restrictObs (copyVars X) S_all (finProdFinEquiv (ω₁, ω₂)) =
          restrictObs (copyVars X) S_all idx₀ ↔
        (restrictObs X Finset.univ ω₁ = restrictObs X Finset.univ ω₁₀ ∧ X 0 ω₂ = X 0 ω₂₀) := by
      rw [← hobs₁, hidx₁]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext v
          have := congrFun h v.castSucc
          simpa [restrictObs, S_all, copyVars, v.isLt] using this
        · have := congrFun h 4
          simpa [restrictObs, S_all, copyVars] using this
      · rintro ⟨h1, h2⟩
        funext v
        by_cases hv : v.val < 4
        · have := congrFun h1 ⟨v.val, hv⟩
          simpa [restrictObs, S_all, copyVars, hv] using this
        · have hv4 : v = 4 := by ext; omega
          subst hv4
          simpa [restrictObs, S_all, copyVars] using h2
    have hCD_of_u : restrictObs X Finset.univ ω₁ = restrictObs X Finset.univ ω₁₀ →
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ =
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀ := by
      intro h
      rw [← projObs_restrictObs_of_subset X (Finset.subset_univ _), h,
        projObs_restrictObs_of_subset X (Finset.subset_univ _)]
    have h023_iff :
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀ = restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ ∧
        X 0 ω₂ = X 0 ω₂₀ ↔
        restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
        restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀ := by
      rw [hCD₁.1]
      constructor
      · rintro ⟨h23, h0⟩
        funext v
        fin_cases v
        · simpa [restrictObs] using h0
        · simp [restrictObs]
        · have := congrFun h23 2; simpa [restrictObs] using this.symm
        · have := congrFun h23 3; simpa [restrictObs] using this.symm
      · intro h
        refine ⟨?_, ?_⟩
        · funext v
          fin_cases v
          · simp [restrictObs]
          · simp [restrictObs]
          · have := congrFun h 2; simpa [restrictObs] using this.symm
          · have := congrFun h 3; simpa [restrictObs] using this.symm
        · have := congrFun h 0; simpa [restrictObs] using this
    by_cases h1 : restrictObs X Finset.univ ω₁ = restrictObs X Finset.univ ω₁₀
    · have hCD_w1 := hCD_of_u h1
      by_cases h2 : restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
          restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀
      · rcases h023_iff.mpr h2 with ⟨h23, h0⟩
        have hc : restrictObs (copyVars X) S_all (finProdFinEquiv (ω₁, ω₂)) =
            restrictObs (copyVars X) S_all idx₀ := hcond.mpr ⟨h1, h0⟩
        simp only [hc, h1, h2, ↓reduceIte]
        unfold copyProb
        simp only [Equiv.symm_apply_apply, hCD_w1]
        exact ite_eq_left_iff.mpr fun h => absurd ⟨h23, hdCD_ne⟩ h
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_div]
        by_cases hc : restrictObs (copyVars X) S_all (finProdFinEquiv (ω₁, ω₂)) =
            restrictObs (copyVars X) S_all idx₀
        · rcases hcond.mp hc with ⟨_, h0⟩
          have hne23 : restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀ ≠
              restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ := fun h23 =>
            h2 (h023_iff.mp ⟨h23, h0⟩)
          simp only [hc, ↓reduceIte]
          unfold copyProb
          simp [hCD_w1, hne23]
        · simp [hc]
    · have hnc : ¬(restrictObs (copyVars X) S_all (finProdFinEquiv (ω₁, ω₂)) =
          restrictObs (copyVars X) S_all idx₀) := fun hc => h1 (hcond.mp hc).1
      simp [h1, hnc]
  have hq4_val : q4 =
      ∑ ω₁ ∈ Finset.univ.filter (fun ω₁ => restrictObs X Finset.univ ω₁ =
        restrictObs X Finset.univ ω₁₀), p ω₁ := by
    unfold q4 fiberMass
    rw [projObs_restrictObs_of_subset _ h4_sub, ← projObs_restrictObs_of_subset _ h4_sub, ← hobs₁,
      projObs_restrictObs_of_subset _ h4_sub]
    rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hiff : ∀ ω₂, restrictObs (copyVars X) S_4 (finProdFinEquiv (ω₁, ω₂)) =
        restrictObs (copyVars X) S_4 idx₁ ↔
        restrictObs X Finset.univ ω₁ = restrictObs X Finset.univ ω₁₀ := by
      intro ω₂
      rw [hidx₁]
      constructor
      · intro h
        funext v
        have hv : v.castSucc ∈ S_4 := by fin_cases v <;> decide
        have := congrFun h v.castSucc
        simpa [restrictObs, hv, copyVars, v.isLt] using this
      · intro h
        funext v
        by_cases hv : v.val < 4
        · have hv4 : v ∈ S_4 := by fin_cases v <;> simp [S_4] at hv ⊢
          have := congrFun h ⟨v.val, hv⟩
          simpa [restrictObs, hv4, copyVars, hv] using this
        · have hv4 : v ∉ S_4 := by fin_cases v <;> simp [S_4] at hv ⊢
          simp [restrictObs, hv4]
    by_cases h1 : restrictObs X Finset.univ ω₁ = restrictObs X Finset.univ ω₁₀
    · simp only [h1, ↓reduceIte]
      have : ∀ ω₂, (if restrictObs (copyVars X) S_4 (finProdFinEquiv (ω₁, ω₂)) =
          restrictObs (copyVars X) S_4 idx₁ then copyProb p X (finProdFinEquiv (ω₁, ω₂)) else 0) =
          copyProb p X (finProdFinEquiv (ω₁, ω₂)) := fun ω₂ => by
        simp only [(hiff ω₂).mpr h1, ↓reduceIte]
      simp_rw [this]
      exact sum_copyProb_snd hp X ω₁
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω₂ _ => by simp only [mt (hiff ω₂).mp h1, ↓reduceIte]
  have hqCD_val : qCD = dCD := by
    unfold qCD dCD fiberMass
    rw [projObs_restrictObs_of_subset _ hCD_sub, ← projObs_restrictObs_of_subset _ hCD_sub,
      ← hobs₁, projObs_restrictObs_of_subset _ hCD_sub]
    rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hiff : ∀ ω₂, restrictObs (copyVars X) S_CD (finProdFinEquiv (ω₁, ω₂)) =
        restrictObs (copyVars X) S_CD idx₁ ↔
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ =
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀ := by
      intro ω₂
      rw [hidx₁]
      constructor
      · intro h
        funext v
        fin_cases v
        · simp [restrictObs]
        · simp [restrictObs]
        · have := congrFun h 2; simpa [restrictObs, S_CD, copyVars] using this
        · have := congrFun h 3; simpa [restrictObs, S_CD, copyVars] using this
      · intro h
        funext v
        fin_cases v
        · simp [restrictObs, S_CD]
        · simp [restrictObs, S_CD]
        · have := congrFun h 2; simpa [restrictObs, S_CD, copyVars] using this
        · have := congrFun h 3; simpa [restrictObs, S_CD, copyVars] using this
        · simp [restrictObs, S_CD]
    by_cases h1 : restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ =
        restrictObs X ({2, 3} : Finset (Fin 4)) ω₁₀
    · simp only [h1, ↓reduceIte]
      have : ∀ ω₂, (if restrictObs (copyVars X) S_CD (finProdFinEquiv (ω₁, ω₂)) =
          restrictObs (copyVars X) S_CD idx₁ then copyProb p X (finProdFinEquiv (ω₁, ω₂)) else 0) =
          copyProb p X (finProdFinEquiv (ω₁, ω₂)) := fun ω₂ => by
        simp only [(hiff ω₂).mpr h1, ↓reduceIte]
      simp_rw [this]
      exact sum_copyProb_snd hp X ω₁
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω₂ _ => by simp only [mt (hiff ω₂).mp h1, ↓reduceIte]
  have hqRCD_val : qRCD =
      ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ =>
        restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
        restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀), p ω₂ := by
    unfold qRCD fiberMass
    rw [projObs_restrictObs_of_subset _ hRCD_sub, ← projObs_restrictObs_of_subset _ hRCD_sub,
      ← hobs₁, projObs_restrictObs_of_subset _ hRCD_sub]
    rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hiff : ∀ ω₁, copyProb p X (finProdFinEquiv (ω₁, ω₂)) ≠ 0 →
        (restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁, ω₂)) =
          restrictObs (copyVars X) S_RCD idx₁ ↔
         restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
          restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀) := by
      intro ω₁ hnz
      have hCDw : restrictObs X ({2, 3} : Finset (Fin 4)) ω₁ =
          restrictObs X ({2, 3} : Finset (Fin 4)) ω₂ := by
        unfold copyProb at hnz; simp only [Equiv.symm_apply_apply] at hnz
        by_contra hc; exact hnz (by simp only [hc, false_and, ↓reduceIte])
      have h2w : X 2 ω₁ = X 2 ω₂ := by have := congrFun hCDw 2; simpa [restrictObs] using this
      have h3w : X 3 ω₁ = X 3 ω₂ := by have := congrFun hCDw 3; simpa [restrictObs] using this
      have h2₀ : X 2 ω₁₀ = X 2 ω₂₀ := by have := congrFun hCD₁.1 2; simpa [restrictObs] using this
      have h3₀ : X 3 ω₁₀ = X 3 ω₂₀ := by have := congrFun hCD₁.1 3; simpa [restrictObs] using this
      rw [hidx₁]
      constructor
      · intro h
        funext v
        fin_cases v
        · have := congrFun h 4; simpa [restrictObs, S_RCD, copyVars] using this
        · simp [restrictObs]
        · have h2 := congrFun h 2
          have h2' : X 2 ω₁ = X 2 ω₁₀ := by simpa [restrictObs, S_RCD, copyVars] using h2
          change restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ 2 =
            restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀ 2
          simp [restrictObs, ← h2w, ← h2₀, h2']
        · have h3 := congrFun h 3
          have h3' : X 3 ω₁ = X 3 ω₁₀ := by simpa [restrictObs, S_RCD, copyVars] using h3
          change restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ 3 =
            restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀ 3
          simp [restrictObs, ← h3w, ← h3₀, h3']
      · intro h
        funext v
        fin_cases v
        · simp [restrictObs, S_RCD]
        · simp [restrictObs, S_RCD]
        · have h2 : X 2 ω₂ = X 2 ω₂₀ := by
            have := congrFun h 2; simpa [restrictObs] using this
          change restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁, ω₂)) 2 =
            restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁₀, ω₂₀)) 2
          simp [restrictObs, S_RCD, copyVars, h2w, h2₀, h2]
        · have h3 : X 3 ω₂ = X 3 ω₂₀ := by
            have := congrFun h 3; simpa [restrictObs] using this
          change restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁, ω₂)) 3 =
            restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁₀, ω₂₀)) 3
          simp [restrictObs, S_RCD, copyVars, h3w, h3₀, h3]
        · have := congrFun h 0; simpa [restrictObs, S_RCD, copyVars] using this
    by_cases h2 : restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂ =
        restrictObs X ({0, 2, 3} : Finset (Fin 4)) ω₂₀
    · simp only [h2, ↓reduceIte]
      have hterm : ∀ ω₁,
          (if restrictObs (copyVars X) S_RCD (finProdFinEquiv (ω₁, ω₂)) =
            restrictObs (copyVars X) S_RCD idx₁
          then copyProb p X (finProdFinEquiv (ω₁, ω₂)) else 0) =
          copyProb p X (finProdFinEquiv (ω₂, ω₁)) := by
        intro ω₁
        by_cases hnz : copyProb p X (finProdFinEquiv (ω₁, ω₂)) = 0
        · rw [copyProb_symm] at hnz; rw [copyProb_symm]; simp [hnz]
        · simp only [(hiff ω₁ hnz).mpr h2, ↓reduceIte, copyProb_symm]
      simp_rw [hterm]
      exact sum_copyProb_snd hp X ω₂
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω₁ _ => ?_
      by_cases hnz : copyProb p X (finProdFinEquiv (ω₁, ω₂)) = 0
      · simp [hnz]
      · simp only [mt (hiff ω₁ hnz).mp h2, ↓reduceIte]
  have hprod : qAll * qCD = q4 * qRCD := by
    rw [hqAll_val, hq4_val, hqCD_val, hqRCD_val]
    field_simp [hdCD_ne]
  have hlog : Real.log qAll + Real.log qCD = Real.log q4 + Real.log qRCD := by
    rw [← Real.log_mul (ne_of_gt hqAll_pos) (ne_of_gt hqCD_pos),
      ← Real.log_mul (ne_of_gt hq4_pos) (ne_of_gt hqRCD_pos), hprod]
  nlinarith

/-- Pure-kernel Zhang–Yeung non-Shannon information inequality:
`2 I(C; D) ≤ I(A; B) + I(A; CD) + 3 I(C; D | A) + I(C; D | B)`,
expanded directly in subset entropies for `(A, B, C, D) = (0, 1, 2, 3)`. -/
theorem zhang_yeung {m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin 4 → Fin m → Nat) :
    let H := subsetEntropy p X
    H {0} + 2 * H {2} + 2 * H {3} - 3 * H {2, 3} + H {0, 1} +
      4 * H {0, 2, 3} + H {1, 2, 3} -
      3 * H {0, 2} - 3 * H {0, 3} - H {1, 2} - H {1, 3} ≤ 0 := by
  intro H
  let p' := copyProb p X
  let X' := copyVars X
  have hp' : IsProbDist p' := copyProb_isProbDist hp X
  have hpoly : IsPolymatroid (subsetEntropy p' X') := subsetEntropy_isPolymatroid hp' X'
  let K := subsetEntropy p' X'
  -- Submodularity helper `I(U; V | W) ≥ 0`
  have cmi : ∀ U V W : Finset (Fin 5),
      K (U ∪ W) + K (V ∪ W) - K W - K (U ∪ V ∪ W) ≥ 0 := by
    intro U V W
    have h1 := hpoly.2.2 (U ∪ W) (V ∪ W)
    have h2 : W ⊆ (U ∪ W) ∩ (V ∪ W) :=
      Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
    have h3 := hpoly.2.1 _ _ h2
    have hu : (U ∪ W) ∪ (V ∪ W) = U ∪ V ∪ W := by ext x; simp
    rw [hu] at h1
    linarith
  -- The 8 nonnegative conditional mutual informations from the Copy Lemma identity
  have h1 := cmi {0} {4} {2}        -- I(A; R | C)
  have h2 := cmi {0} {4} {3}        -- I(A; R | D)
  have h3 := cmi {2} {3} {0, 4}     -- I(C; D | AR)
  have h4 := cmi {1} {4} {2}        -- I(B; R | C)
  have h5 := cmi {1} {4} {3}        -- I(B; R | D)
  have h6 := cmi {2} {3} {1, 4}     -- I(C; D | BR)
  have h7 := cmi {0} {1} {4}        -- I(A; B | R)
  have h8 := cmi {4} {2, 3} {0, 1}  -- I(R; CD | AB)
  -- Conditional independence: `I(A; R | CD) = I(B; R | CD) = I(R; AB | CD) = 0`
  have hci := copy_cond_indep hp X
  -- Since `I(A; R | CD) ≤ I(AB; R | CD) = 0` and `I(B; R | CD) ≤ I(AB; R | CD) = 0`,
  -- we directly use submodularity: `K {0,2,3,4} + K {0,1,2,3} ≤ K {0,1,2,3,4} + K {0,2,3}`!
  have hsubA : K ({0, 2, 3, 4} : Finset (Fin 5)) + K {0, 1, 2, 3} ≥
      K Finset.univ + K {0, 2, 3} := by
    have h := hpoly.2.2 ({0, 2, 3, 4} : Finset (Fin 5)) {0, 1, 2, 3}
    have hu : ({0, 2, 3, 4} : Finset (Fin 5)) ∪ {0, 1, 2, 3} = Finset.univ := by decide
    have hi : ({0, 2, 3, 4} : Finset (Fin 5)) ∩ {0, 1, 2, 3} = {0, 2, 3} := by decide
    rw [hu, hi] at h; linarith
  have hsubB : K ({1, 2, 3, 4} : Finset (Fin 5)) + K {0, 1, 2, 3} ≥
      K Finset.univ + K {1, 2, 3} := by
    have h := hpoly.2.2 ({1, 2, 3, 4} : Finset (Fin 5)) {0, 1, 2, 3}
    have hu : ({1, 2, 3, 4} : Finset (Fin 5)) ∪ {0, 1, 2, 3} = Finset.univ := by decide
    have hi : ({1, 2, 3, 4} : Finset (Fin 5)) ∩ {0, 1, 2, 3} = {1, 2, 3} := by decide
    rw [hu, hi] at h; linarith
  -- Normalize finite set unions in `h1..h8`
  have s1 : ({0} : Finset (Fin 5)) ∪ {2} = {0, 2} := by decide
  have s2 : ({4} : Finset (Fin 5)) ∪ {2} = {2, 4} := by decide
  have s3 : ({0} : Finset (Fin 5)) ∪ {4} ∪ {2} = {0, 2, 4} := by decide
  have s4 : ({0} : Finset (Fin 5)) ∪ {3} = {0, 3} := by decide
  have s5 : ({4} : Finset (Fin 5)) ∪ {3} = {3, 4} := by decide
  have s6 : ({0} : Finset (Fin 5)) ∪ {4} ∪ {3} = {0, 3, 4} := by decide
  have s7 : ({2} : Finset (Fin 5)) ∪ {0, 4} = {0, 2, 4} := by decide
  have s8 : ({3} : Finset (Fin 5)) ∪ {0, 4} = {0, 3, 4} := by decide
  have s9 : ({2} : Finset (Fin 5)) ∪ {3} ∪ {0, 4} = {0, 2, 3, 4} := by decide
  have s10 : ({1} : Finset (Fin 5)) ∪ {2} = {1, 2} := by decide
  have s11 : ({1} : Finset (Fin 5)) ∪ {4} ∪ {2} = {1, 2, 4} := by decide
  have s12 : ({1} : Finset (Fin 5)) ∪ {3} = {1, 3} := by decide
  have s13 : ({1} : Finset (Fin 5)) ∪ {4} ∪ {3} = {1, 3, 4} := by decide
  have s14 : ({2} : Finset (Fin 5)) ∪ {1, 4} = {1, 2, 4} := by decide
  have s15 : ({3} : Finset (Fin 5)) ∪ {1, 4} = {1, 3, 4} := by decide
  have s16 : ({2} : Finset (Fin 5)) ∪ {3} ∪ {1, 4} = {1, 2, 3, 4} := by decide
  have s17 : ({0} : Finset (Fin 5)) ∪ {4} = {0, 4} := by decide
  have s18 : ({1} : Finset (Fin 5)) ∪ {4} = {1, 4} := by decide
  have s19 : ({0} : Finset (Fin 5)) ∪ {1} ∪ {4} = {0, 1, 4} := by decide
  have s20 : ({4} : Finset (Fin 5)) ∪ {0, 1} = {0, 1, 4} := by decide
  have s21 : ({2, 3} : Finset (Fin 5)) ∪ {0, 1} = {0, 1, 2, 3} := by decide
  have s22 : ({4} : Finset (Fin 5)) ∪ {2, 3} ∪ {0, 1} = Finset.univ := by decide
  rw [s1, s2, s3] at h1
  rw [s4, s5, s6] at h2
  rw [s7, s8, s9] at h3
  rw [s10, s2, s11] at h4
  rw [s12, s5, s13] at h5
  rw [s14, s15, s16] at h6
  rw [s17, s18, s19] at h7
  rw [s20, s21, s22] at h8
  -- Marginals of `(A,B,C,D)` and `(R,C,D)`
  have m0 : K {0} = H {0} := by simpa using copy_marginal_orig hp X {0}
  have m2 : K {2} = H {2} := by simpa using copy_marginal_orig hp X {2}
  have m3 : K {3} = H {3} := by simpa using copy_marginal_orig hp X {3}
  have m01 : K {0, 1} = H {0, 1} := by
    have := copy_marginal_orig hp X {0, 1}; convert this using 2; decide
  have m02 : K {0, 2} = H {0, 2} := by
    have := copy_marginal_orig hp X {0, 2}; convert this using 2; decide
  have m03 : K {0, 3} = H {0, 3} := by
    have := copy_marginal_orig hp X {0, 3}; convert this using 2; decide
  have m12 : K {1, 2} = H {1, 2} := by
    have := copy_marginal_orig hp X {1, 2}; convert this using 2; decide
  have m13 : K {1, 3} = H {1, 3} := by
    have := copy_marginal_orig hp X {1, 3}; convert this using 2; decide
  have m23 : K {2, 3} = H {2, 3} := by
    have := copy_marginal_orig hp X {2, 3}; convert this using 2; decide
  have m023 : K {0, 2, 3} = H {0, 2, 3} := by
    have := copy_marginal_orig hp X {0, 2, 3}; convert this using 2; decide
  have m123 : K {1, 2, 3} = H {1, 2, 3} := by
    have := copy_marginal_orig hp X {1, 2, 3}; convert this using 2; decide
  have c4 : K {4} = H {0} := by
    have := copy_marginal_copy hp X ∅ (by decide); convert this using 2 <;> decide
  have c24 : K {2, 4} = H {0, 2} := by
    have := copy_marginal_copy hp X {2} (by decide); convert this using 2; decide
  have c34 : K {3, 4} = H {0, 3} := by
    have := copy_marginal_copy hp X {3} (by decide); convert this using 2; decide
  have c234 : K {2, 3, 4} = H {0, 2, 3} := by
    have := copy_marginal_copy hp X {2, 3} (by decide); convert this using 2; decide
  linarith

/-! ### Negative direction: `HasInducedK5 G` or `HasInducedH6 G` separates `P(G)` from `E(G)` -/

/-- Polymatroid pullback of the 4-core Zhang–Yeung witness along a map `φ : Fin n → Finset (Fin 4)`. -/
def core4Poly (S : Finset (Fin 4)) : ℝ :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = {0, 1} then 4
  else if S.card = 2 then 3
  else 4

lemma core4Poly_isPolymatroid : IsPolymatroid core4Poly := by
  refine ⟨by simp [core4Poly], ?_, ?_⟩
  · intro S T hST
    -- Finite check over `Finset (Fin 4)` via `decide` on `Nat` cast!
    let core4Nat : Finset (Fin 4) → Nat := fun S =>
      if S = ∅ then 0
      else if S.card = 1 then 2
      else if S = {0, 1} then 4
      else if S.card = 2 then 3
      else 4
    have hcast : ∀ U, core4Poly U = (core4Nat U : ℝ) := fun U => by
      simp only [core4Poly, core4Nat]; split_ifs <;> norm_num
    rw [hcast S, hcast T]
    exact_mod_cast (by revert S T hST; decide :
      ∀ S T : Finset (Fin 4), S ⊆ T → core4Nat S ≤ core4Nat T) S T hST
  · intro S T
    let core4Nat : Finset (Fin 4) → Nat := fun S =>
      if S = ∅ then 0
      else if S.card = 1 then 2
      else if S = {0, 1} then 4
      else if S.card = 2 then 3
      else 4
    have hcast : ∀ U, core4Poly U = (core4Nat U : ℝ) := fun U => by
      simp only [core4Poly, core4Nat]; split_ifs <;> norm_num
    rw [hcast (S ∪ T), hcast (S ∩ T), hcast S, hcast T]
    exact_mod_cast (by revert S T; decide :
      ∀ S T : Finset (Fin 4),
        core4Nat (S ∪ T) + core4Nat (S ∩ T) ≤ core4Nat S + core4Nat T) S T

lemma pullback_isPolymatroid {n : Nat} (φ : Fin n → Finset (Fin 4)) :
    IsPolymatroid (fun S : Finset (Fin n) => core4Poly (S.biUnion φ)) := by
  have hc := core4Poly_isPolymatroid
  refine ⟨by simp [hc.1], ?_, ?_⟩
  · intro S T hST
    exact hc.2.1 _ _ (Finset.biUnion_subset_biUnion_of_subset_left φ hST)
  · intro S T
    have hu : (S ∪ T).biUnion φ = S.biUnion φ ∪ T.biUnion φ := Finset.union_biUnion
    have hi : (S ∩ T).biUnion φ ⊆ S.biUnion φ ∩ T.biUnion φ :=
      Finset.subset_inter
        (Finset.biUnion_subset_biUnion_of_subset_left φ Finset.inter_subset_left)
        (Finset.biUnion_subset_biUnion_of_subset_left φ Finset.inter_subset_right)
    calc core4Poly ((S ∪ T).biUnion φ) + core4Poly ((S ∩ T).biUnion φ)
        ≤ core4Poly (S.biUnion φ ∪ T.biUnion φ) + core4Poly (S.biUnion φ ∩ T.biUnion φ) := by
          rw [hu]; linarith [hc.2.1 _ _ hi]
      _ ≤ core4Poly (S.biUnion φ) + core4Poly (T.biUnion φ) := hc.2.2 _ _

/-- Observed-coordinate linear functional `F_obs` for any 6 vertices `(a, b, c, d, u, v)`
(with `u = v` for `K₅`, or distinct `u, v` for `H₆`). -/
def sepFunctional {n : Nat} (a b c d u v : Fin n) (h : Finset (Fin n) → ℝ) : ℝ :=
  let L := fun x y => h {x, y} + h {y} + h {c, d} - h {c, y} - h {d, y}
  h {a} + 2 * h {c} + 2 * h {d} - 3 * h {c, d} + h {a, b} +
    4 * L a u + L b v - 3 * h {a, c} - 3 * h {a, d} - h {b, c} - h {b, d}

lemma sepFunctional_le_zero_of_dist {n m : Nat} {p : Fin m → ℝ} (hp : IsProbDist p)
    (X : Fin n → Fin m → Nat) (a b c d u v : Fin n) :
    sepFunctional a b c d u v (subsetEntropy p X) ≤ 0 := by
  let H := subsetEntropy p X
  have hpoly : IsPolymatroid H := subsetEntropy_isPolymatroid hp X
  -- Lower bound `L(x, y) ≤ H {x, c, d}` for any `x, y : Fin n`
  have hL : ∀ x y : Fin n,
      H {x, y} + H {y} + H {c, d} - H {c, y} - H {d, y} ≤ H {x, c, d} := by
    intro x y
    have h1 := hpoly.2.2 {x, c, d} {y, c, d}
    have hu1 : ({x, c, d} : Finset (Fin n)) ∪ {y, c, d} = {x, y, c, d} := by
      ext z; simp; tauto
    have hi1 : ({c, d} : Finset (Fin n)) ⊆ {x, c, d} ∩ {y, c, d} := by
      intro z hz; simp at hz ⊢; tauto
    have hm1 := hpoly.2.1 _ _ hi1
    have hm2 := hpoly.2.1 {x, y} {x, y, c, d} (by intro z hz; simp at hz ⊢; tauto)
    -- `H {y, c, d} + H {y} ≤ H {c, y} + H {d, y}`
    have h2 := hpoly.2.2 {c, y} {d, y}
    have hu2 : ({c, y} : Finset (Fin n)) ∪ {d, y} = {y, c, d} := by ext z; simp; tauto
    have hi2 : ({y} : Finset (Fin n)) ⊆ {c, y} ∩ {d, y} := by intro z hz; simp at hz ⊢; tauto
    have hm3 := hpoly.2.1 _ _ hi2
    rw [hu1] at h1
    rw [hu2] at h2
    linarith
  have hLa := hL a u
  have hLb := hL b v
  -- Apply `zhang_yeung` to the 4-tuple `(X a, X b, X c, X d)`
  let Y : Fin 4 → Fin m → Nat := fun i =>
    match i with
    | 0 => X a
    | 1 => X b
    | 2 => X c
    | 3 => X d
  have hzy := zhang_yeung hp Y
  -- Relate `subsetEntropy p Y S` to `H (S.image ![a, b, c, d])`
  let idx : Fin 4 → Fin n := ![a, b, c, d]
  have hrel : ∀ S : Finset (Fin 4), subsetEntropy p Y S = H (S.image idx) := by
    intro S
    refine subsetEntropy_relabel Y X S (S.image idx) fun ω₁ ω₂ => ?_
    constructor
    · intro h
      funext w
      simp only [restrictObs]
      by_cases hw : w ∈ S.image idx
      · rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        have h' := congrFun h i
        simp only [restrictObs, hi, ↓reduceIte] at h'
        have hYi : Y i = X (idx i) := by fin_cases i <;> rfl
        simp [hw, ← hYi, h']
      · simp [hw]
    · intro h
      funext i
      simp only [restrictObs]
      by_cases hi : i ∈ S
      · have hw : idx i ∈ S.image idx := Finset.mem_image_of_mem idx hi
        have h' := congrFun h (idx i)
        simp only [restrictObs, hw, ↓reduceIte] at h'
        have hYi : Y i = X (idx i) := by fin_cases i <;> rfl
        simp [hi, hYi, h']
      · simp [hi]
  have e0 : subsetEntropy p Y {0} = H {a} := by rw [hrel]; congr 1
  have e2 : subsetEntropy p Y {2} = H {c} := by rw [hrel]; congr 1
  have e3 : subsetEntropy p Y {3} = H {d} := by rw [hrel]; congr 1
  have e01 : subsetEntropy p Y {0, 1} = H {a, b} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e02 : subsetEntropy p Y {0, 2} = H {a, c} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e03 : subsetEntropy p Y {0, 3} = H {a, d} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e12 : subsetEntropy p Y {1, 2} = H {b, c} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e13 : subsetEntropy p Y {1, 3} = H {b, d} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e23 : subsetEntropy p Y {2, 3} = H {c, d} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e023 : subsetEntropy p Y {0, 2, 3} = H {a, c, d} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  have e123 : subsetEntropy p Y {1, 2, 3} = H {b, c, d} := by
    rw [hrel]; congr 1; ext z; simp [idx]
  dsimp only at hzy
  rw [e0, e2, e3, e01, e02, e03, e12, e13, e23, e023, e123] at hzy
  unfold sepFunctional
  dsimp only
  linarith

/-- If `(a, b, c, d, u, v)` has all edges needed by `sepFunctional` observed in `G`,
and `a, b, c, d` are distinct and disjoint from `{u, v}`, then `P(G) ≠ E(G)`. -/
private lemma sep_of_witness {n : Nat} (G : SimpleGraph (Fin n))
    (a b c d u v : Fin n)
    (hdist4 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hu4 : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d)
    (hv4 : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d)
    (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_ad : G.Adj a d)
    (he_bc : G.Adj b c) (he_bd : G.Adj b d) (he_cd : G.Adj c d)
    (he_au : G.Adj a u) (he_cu : G.Adj c u) (he_du : G.Adj d u)
    (he_bv : G.Adj b v) (he_cv : G.Adj c v) (he_dv : G.Adj d v) :
    ∃ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ∧ ¬ InPairEntropyClosure G f := by
  classical
  let φ : Fin n → Finset (Fin 4) := fun x =>
    if x = a then {0}
    else if x = b then {1}
    else if x = c then {2}
    else if x = d then {3}
    else if x = u ∨ x = v then {2, 3}
    else ∅
  let f : Finset (Fin n) → ℝ := fun S => core4Poly (S.biUnion φ)
  refine ⟨f, ⟨f, pullback_isPolymatroid φ, fun _ _ => rfl⟩, ?_⟩
  intro hclos
  -- Evaluate `f` on every term appearing in `sepFunctional a b c d u v f`
  have φa : φ a = {0} := by simp [φ]
  have φb : φ b = {1} := by simp [φ, hdist4.1.symm]
  have φc : φ c = {2} := by simp [φ, hdist4.2.1.symm, hdist4.2.2.2.1.symm]
  have φd : φ d = {3} := by simp [φ, hdist4.2.2.1.symm, hdist4.2.2.2.2.1.symm, hdist4.2.2.2.2.2.symm]
  have φu : φ u = {2, 3} := by simp [φ, hu4.1, hu4.2.1, hu4.2.2.1, hu4.2.2.2]
  have φv : φ v = {2, 3} := by simp [φ, hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2]
  have h1 : f {a} = 2 := by simp [f, φa, core4Poly]
  have h2 : f {c} = 2 := by simp [f, φc, core4Poly]
  have h3 : f {d} = 2 := by simp [f, φd, core4Poly]
  have h4 : f {u} = 3 := by simp [f, φu, core4Poly]; decide
  have h5 : f {v} = 3 := by simp [f, φv, core4Poly]; decide
  have h6 : f {a, b} = 4 := by
    have : ({a, b} : Finset (Fin n)).biUnion φ = {0, 1} := by
      simp [Finset.biUnion_insert, φa, φb]
    simp [f, this, core4Poly]
  have h7 : f {a, c} = 3 := by
    have : ({a, c} : Finset (Fin n)).biUnion φ = {0, 2} := by
      simp [Finset.biUnion_insert, φa, φc]
    simp [f, this, core4Poly]; decide
  have h8 : f {a, d} = 3 := by
    have : ({a, d} : Finset (Fin n)).biUnion φ = {0, 3} := by
      simp [Finset.biUnion_insert, φa, φd]
    simp [f, this, core4Poly]; decide
  have h9 : f {b, c} = 3 := by
    have : ({b, c} : Finset (Fin n)).biUnion φ = {1, 2} := by
      simp [Finset.biUnion_insert, φb, φc]
    simp [f, this, core4Poly]; decide
  have h10 : f {b, d} = 3 := by
    have : ({b, d} : Finset (Fin n)).biUnion φ = {1, 3} := by
      simp [Finset.biUnion_insert, φb, φd]
    simp [f, this, core4Poly]; decide
  have h11 : f {c, d} = 3 := by
    have : ({c, d} : Finset (Fin n)).biUnion φ = {2, 3} := by
      simp [Finset.biUnion_insert, φc, φd]
    simp [f, this, core4Poly]; decide
  have h12 : f {a, u} = 4 := by
    have : ({a, u} : Finset (Fin n)).biUnion φ = {0, 2, 3} := by
      simp [Finset.biUnion_insert, φa, φu]; decide
    simp [f, this, core4Poly]
  have h13 : f {c, u} = 3 := by
    have : ({c, u} : Finset (Fin n)).biUnion φ = {2, 3} := by
      simp [Finset.biUnion_insert, φc, φu]
    simp [f, this, core4Poly]; decide
  have h14 : f {d, u} = 3 := by
    have : ({d, u} : Finset (Fin n)).biUnion φ = {2, 3} := by
      simp [Finset.biUnion_insert, φd, φu]
    simp [f, this, core4Poly]; decide
  have h15 : f {b, v} = 4 := by
    have : ({b, v} : Finset (Fin n)).biUnion φ = {1, 2, 3} := by
      simp [Finset.biUnion_insert, φb, φv]; decide
    simp [f, this, core4Poly]
  have h16 : f {c, v} = 3 := by
    have : ({c, v} : Finset (Fin n)).biUnion φ = {2, 3} := by
      simp [Finset.biUnion_insert, φc, φv]
    simp [f, this, core4Poly]; decide
  have h17 : f {d, v} = 3 := by
    have : ({d, v} : Finset (Fin n)).biUnion φ = {2, 3} := by
      simp [Finset.biUnion_insert, φd, φv]
    simp [f, this, core4Poly]; decide
  have hf_val : sepFunctional a b c d u v f = 1 := by
    unfold sepFunctional
    dsimp only
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
    norm_num
  -- Approximate `f` within `1/100` by a finite distribution
  rcases hclos (1 / 100) (by norm_num) with ⟨m, p, X, hp, happrox⟩
  let H := subsetEntropy p X
  have hH_le : sepFunctional a b c d u v H ≤ 0 := sepFunctional_le_zero_of_dist hp X a b c d u v
  have obs1 : ∀ x, |H {x} - f {x}| < 1 / 100 := fun x => happrox {x} (Or.inl ⟨x, rfl⟩)
  have obs2 : ∀ x y, G.Adj x y → |H {x, y} - f {x, y}| < 1 / 100 := fun x y hxy =>
    happrox {x, y} (Or.inr ⟨x, y, hxy, rfl⟩)
  have d1 := abs_lt.mp (obs1 a)
  have d2 := abs_lt.mp (obs1 c)
  have d3 := abs_lt.mp (obs1 d)
  have d4 := abs_lt.mp (obs1 u)
  have d5 := abs_lt.mp (obs1 v)
  have d6 := abs_lt.mp (obs2 a b he_ab)
  have d7 := abs_lt.mp (obs2 a c he_ac)
  have d8 := abs_lt.mp (obs2 a d he_ad)
  have d9 := abs_lt.mp (obs2 b c he_bc)
  have d10 := abs_lt.mp (obs2 b d he_bd)
  have d11 := abs_lt.mp (obs2 c d he_cd)
  have d12 := abs_lt.mp (obs2 a u he_au)
  have d13 := abs_lt.mp (obs2 c u he_cu)
  have d14 := abs_lt.mp (obs2 d u he_du)
  have d15 := abs_lt.mp (obs2 b v he_bv)
  have d16 := abs_lt.mp (obs2 c v he_cv)
  have d17 := abs_lt.mp (obs2 d v he_dv)
  unfold sepFunctional at hH_le hf_val
  dsimp only at hH_le hf_val
  linarith

theorem not_eq_of_hasInducedK5 {n : Nat} {G : SimpleGraph (Fin n)} (hK5 : HasInducedK5 G) :
    ¬ (∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) := by
  rcases hK5 with ⟨g, hginj, hgadj⟩
  have hsep := sep_of_witness G (g 0) (g 1) (g 2) (g 3) (g 4) (g 4)
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide),
     hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    (hgadj 0 1 (by decide)) (hgadj 0 2 (by decide)) (hgadj 0 3 (by decide))
    (hgadj 1 2 (by decide)) (hgadj 1 3 (by decide)) (hgadj 2 3 (by decide))
    (hgadj 0 4 (by decide)) (hgadj 2 4 (by decide)) (hgadj 3 4 (by decide))
    (hgadj 1 4 (by decide)) (hgadj 2 4 (by decide)) (hgadj 3 4 (by decide))
  rcases hsep with ⟨f, hP, hnotE⟩
  intro hall
  exact hnotE ((hall f).mp hP)

theorem not_eq_of_hasInducedH6 {n : Nat} {G : SimpleGraph (Fin n)} (hH6 : HasInducedH6 G) :
    ¬ (∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) := by
  rcases hH6 with ⟨g, hginj, hgadj⟩
  have adj : ∀ i j : Fin 6, H6Adj i j → G.Adj (g i) (g j) := fun i j h => (hgadj i j).mpr h
  have hsep := sep_of_witness G (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide),
     hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    ⟨hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide), hginj.ne (by decide)⟩
    (adj 0 1 (by unfold H6Adj; decide)) (adj 0 2 (by unfold H6Adj; decide))
    (adj 0 3 (by unfold H6Adj; decide)) (adj 1 2 (by unfold H6Adj; decide))
    (adj 1 3 (by unfold H6Adj; decide)) (adj 2 3 (by unfold H6Adj; decide))
    (adj 0 4 (by unfold H6Adj; decide)) (adj 2 4 (by unfold H6Adj; decide))
    (adj 3 4 (by unfold H6Adj; decide)) (adj 1 5 (by unfold H6Adj; decide))
    (adj 2 5 (by unfold H6Adj; decide)) (adj 3 5 (by unfold H6Adj; decide))
  rcases hsep with ⟨f, hP, hnotE⟩
  intro hall
  exact hnotE ((hall f).mp hP)

end ChordalPairEntropy
