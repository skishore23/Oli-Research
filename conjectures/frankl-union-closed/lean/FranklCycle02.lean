import Scope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FranklCycle02: Pure-Kernel Proofs for ADR-FRANKL-002

Proves all six pinned targets in `Scope.lean` without `sorry` and without `native_decide`:
1. `band_interpolation_thm` : `BandInterpolationStatement`
2. `price_shape_thm` : `PriceShapeStatement`
3. `late_branch_thm` : `LateBranchStatement`
4. `clock_weighted_thm` : `ClockWeightedStatement`
5. `global_transfer_thm` : `GlobalTransferStatement`
6. `exact_bound_thm` : `ExactBoundStatement`
-/

namespace FranklCycle02Proof

open FranklCycle02Scope

/-- Target 1: Band-dependent common-mask interpolation with exact nonnegative remainder
`ω (1 - ω) (b₁ - b₀) (n₀ - n₁) ≥ 0`. -/
theorem band_interpolation_thm : BandInterpolationStatement := by
  intro b₀ b₁ b u q s n₀ n₁ w₀ w₁ F₀ F₁ hlt hb₀ hb₁ hn hF₀ hF₁
  dsimp only
  set ω := (b - b₀) / (b₁ - b₀)
  have hpos : 0 < b₁ - b₀ := sub_pos.mpr hlt
  have hω0 : 0 ≤ ω := div_nonneg (sub_nonneg.mpr hb₀) (le_of_lt hpos)
  have hω1 : ω ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hb_eq : b = (1 - ω) * b₀ + ω * b₁ := by
    have hne : b₁ - b₀ ≠ 0 := ne_of_gt hpos
    dsimp only [ω]
    field_simp
    ring
  have hcomb : (1 - ω) * F₀ + ω * F₁ ≥
      (1 - ω) * (n₀ * (u - b₀) + w₀ * (q - s)) + ω * (n₁ * (u - b₁) + w₁ * (q - s)) := by
    nlinarith
  have hrem : (1 - ω) * (n₀ * (u - b₀) + w₀ * (q - s)) + ω * (n₁ * (u - b₁) + w₁ * (q - s)) -
      (((1 - ω) * n₀ + ω * n₁) * (u - b) + ((1 - ω) * w₀ + ω * w₁) * (q - s)) =
      ω * (1 - ω) * (b₁ - b₀) * (n₀ - n₁) := by
    rw [hb_eq]
    ring
  have hrem_nonneg : 0 ≤ ω * (1 - ω) * (b₁ - b₀) * (n₀ - n₁) := by
    have h1 : 0 ≤ ω * (1 - ω) := mul_nonneg hω0 (by linarith)
    have h2 : 0 ≤ (b₁ - b₀) * (n₀ - n₁) := mul_nonneg (le_of_lt hpos) (by linarith)
    nlinarith
  linarith

/-- Helper: exact formula for `ψ_t(q)` on `[0, 1/2]`, `[1/2, t]`, and `[t, 1]`. -/
private lemma psi_eq_zero_of_le_half {t q : ℝ} (ht1 : 1 / 2 < t) (hq : q ≤ 1 / 2) :
    psi t q = 0 := by
  dsimp only [psi]
  have h1 : (q - 1 / 2) / (t - 1 / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmin : min ((q - 1 / 2) / (t - 1 / 2)) ((1 - q) / (1 - t)) ≤ 0 := le_trans (min_le_left _ _) h1
  exact max_eq_left hmin

private lemma psi_eq_left_of_mid {t q : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ t) :
    psi t q = (q - 1 / 2) / (t - 1 / 2) := by
  dsimp only [psi]
  have hden1 : 0 < t - 1 / 2 := by linarith
  have hden2 : 0 < 1 - t := by linarith
  have h0 : 0 ≤ (q - 1 / 2) / (t - 1 / 2) := div_nonneg (by linarith) (le_of_lt hden1)
  have hle : (q - 1 / 2) / (t - 1 / 2) ≤ (1 - q) / (1 - t) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  rw [min_eq_left hle, max_eq_right h0]

private lemma psi_eq_right_of_ge_t {t q : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hq1 : t ≤ q) (hq2 : q ≤ 1) :
    psi t q = (1 - q) / (1 - t) := by
  dsimp only [psi]
  have hden1 : 0 < t - 1 / 2 := by linarith
  have hden2 : 0 < 1 - t := by linarith
  have h0 : 0 ≤ (1 - q) / (1 - t) := div_nonneg (by linarith) (le_of_lt hden2)
  have hle : (1 - q) / (1 - t) ≤ (q - 1 / 2) / (t - 1 / 2) := by
    rw [div_le_div_iff₀ hden2 hden1]
    nlinarith
  rw [min_eq_right hle, max_eq_right h0]

/-- Exact characterization: on `[0, t]`, `psi t q = max 0 ((q - 1/2)/(t - 1/2))`, which is convex;
on `[1/2, 1]`, `psi t q = min ((q - 1/2)/(t - 1/2)) ((1 - q)/(1 - t))`, which is concave. -/
private lemma psi_on_le_t {t q : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hq : q ≤ t) :
    psi t q = max 0 ((q - 1 / 2) / (t - 1 / 2)) := by
  by_cases h : q ≤ 1 / 2
  · rw [psi_eq_zero_of_le_half ht1 h]
    have : (q - 1 / 2) / (t - 1 / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact (max_eq_left this).symm
  · push Not at h
    rw [psi_eq_left_of_mid ht1 ht2 (le_of_lt h) hq]
    have : 0 ≤ (q - 1 / 2) / (t - 1 / 2) := div_nonneg (by linarith) (by linarith)
    exact (max_eq_right this).symm

private lemma psi_on_ge_half {t q : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) :
    psi t q = min ((q - 1 / 2) / (t - 1 / 2)) ((1 - q) / (1 - t)) := by
  dsimp only [psi]
  have h1 : 0 ≤ (q - 1 / 2) / (t - 1 / 2) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - q) / (1 - t) := div_nonneg (by linarith) (by linarith)
  exact max_eq_right (le_min h1 h2)

/-- Target 2: Simultaneous concavity on `[0, t]`, affinity on `[t, 1]`, affinity on `[0, 1/2]`,
and convexity on `[1/2, 1]` of `maskPrice`. -/
theorem price_shape_thm : PriceShapeStatement := by
  intro M D C t ht1 ht2 hD hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Concave on [0, t]: u0 is concave and psi is convex on [0, t]!
    intro x y θ hx0 hxt hy0 hyt hθ0 hθ1
    set z := (1 - θ) * x + θ * y
    have hzt : z ≤ t := by nlinarith
    have hu_conc : (1 - θ) * u0 x + θ * u0 y ≤ u0 z := by
      dsimp only [u0]
      refine le_min ?_ ?_
      · have hx' : min x (1 - x) ≤ x := min_le_left _ _
        have hy' : min y (1 - y) ≤ y := min_le_left _ _
        nlinarith
      · have hx' : min x (1 - x) ≤ 1 - x := min_le_right _ _
        have hy' : min y (1 - y) ≤ 1 - y := min_le_right _ _
        nlinarith
    have hpsi_conv : psi t z ≤ (1 - θ) * psi t x + θ * psi t y := by
      rw [psi_on_le_t ht1 ht2 hzt, psi_on_le_t ht1 ht2 hxt, psi_on_le_t ht1 ht2 hyt]
      refine max_le ?_ ?_
      · have hx' : 0 ≤ max 0 ((x - 1 / 2) / (t - 1 / 2)) := le_max_left _ _
        have hy' : 0 ≤ max 0 ((y - 1 / 2) / (t - 1 / 2)) := le_max_left _ _
        nlinarith
      · have hx' : (x - 1 / 2) / (t - 1 / 2) ≤ max 0 ((x - 1 / 2) / (t - 1 / 2)) := le_max_right _ _
        have hy' : (y - 1 / 2) / (t - 1 / 2) ≤ max 0 ((y - 1 / 2) / (t - 1 / 2)) := le_max_right _ _
        have hlin : (z - 1 / 2) / (t - 1 / 2) =
            (1 - θ) * ((x - 1 / 2) / (t - 1 / 2)) + θ * ((y - 1 / 2) / (t - 1 / 2)) := by
          dsimp only [z]
          field_simp [ne_of_gt (sub_pos.mpr ht1)]
          ring
        rw [hlin]
        nlinarith
    dsimp only [maskPrice]
    nlinarith
  · -- Affine on [t, 1]
    intro x y θ hxt hx1 hyt hy1 hθ0 hθ1
    set z := (1 - θ) * x + θ * y
    have hzt : t ≤ z := by nlinarith
    have hz1 : z ≤ 1 := by nlinarith
    have hux : u0 x = 1 - x := min_eq_right (by linarith)
    have huy : u0 y = 1 - y := min_eq_right (by linarith)
    have huz : u0 z = 1 - z := min_eq_right (by linarith)
    dsimp only [maskPrice]
    rw [hux, huy, huz, psi_eq_right_of_ge_t ht1 ht2 hxt hx1,
        psi_eq_right_of_ge_t ht1 ht2 hyt hy1, psi_eq_right_of_ge_t ht1 ht2 hzt hz1]
    dsimp only [z]
    field_simp [ne_of_gt (sub_pos.mpr ht2)]
    ring
  · -- Affine on [0, 1/2]
    intro x y θ hx0 hx2 hy0 hy2 hθ0 hθ1
    set z := (1 - θ) * x + θ * y
    have hz2 : z ≤ 1 / 2 := by nlinarith
    have hux : u0 x = x := min_eq_left (by linarith)
    have huy : u0 y = y := min_eq_left (by linarith)
    have huz : u0 z = z := min_eq_left (by linarith)
    dsimp only [maskPrice]
    rw [hux, huy, huz, psi_eq_zero_of_le_half ht1 hx2,
        psi_eq_zero_of_le_half ht1 hy2, psi_eq_zero_of_le_half ht1 hz2]
    dsimp only [z]
    ring
  · -- Convex on [1/2, 1]: u0 is affine (1 - q) and psi is concave on [1/2, 1]!
    intro x y θ hx2 hx1 hy2 hy1 hθ0 hθ1
    set z := (1 - θ) * x + θ * y
    have hz2 : 1 / 2 ≤ z := by nlinarith
    have hz1 : z ≤ 1 := by nlinarith
    have hux : u0 x = 1 - x := min_eq_right (by linarith)
    have huy : u0 y = 1 - y := min_eq_right (by linarith)
    have huz : u0 z = 1 - z := min_eq_right (by linarith)
    have hpsi_conc : (1 - θ) * psi t x + θ * psi t y ≤ psi t z := by
      rw [psi_on_ge_half ht1 ht2 hx2 hx1, psi_on_ge_half ht1 ht2 hy2 hy1,
          psi_on_ge_half ht1 ht2 hz2 hz1]
      refine le_min ?_ ?_
      · have hx' : min ((x - 1 / 2) / (t - 1 / 2)) ((1 - x) / (1 - t)) ≤ (x - 1 / 2) / (t - 1 / 2) :=
          min_le_left _ _
        have hy' : min ((y - 1 / 2) / (t - 1 / 2)) ((1 - y) / (1 - t)) ≤ (y - 1 / 2) / (t - 1 / 2) :=
          min_le_left _ _
        have hlin : (z - 1 / 2) / (t - 1 / 2) =
            (1 - θ) * ((x - 1 / 2) / (t - 1 / 2)) + θ * ((y - 1 / 2) / (t - 1 / 2)) := by
          dsimp only [z]
          field_simp [ne_of_gt (sub_pos.mpr ht1)]
          ring
        rw [hlin]
        nlinarith
      · have hx' : min ((x - 1 / 2) / (t - 1 / 2)) ((1 - x) / (1 - t)) ≤ (1 - x) / (1 - t) :=
          min_le_right _ _
        have hy' : min ((y - 1 / 2) / (t - 1 / 2)) ((1 - y) / (1 - t)) ≤ (1 - y) / (1 - t) :=
          min_le_right _ _
        have hlin : (1 - z) / (1 - t) =
            (1 - θ) * ((1 - x) / (1 - t)) + θ * ((1 - y) / (1 - t)) := by
          dsimp only [z]
          field_simp [ne_of_gt (sub_pos.mpr ht2)]
          ring
        rw [hlin]
        nlinarith
    dsimp only [maskPrice]
    rw [hux, huy, huz]
    dsimp only [z]
    nlinarith

/-- Target 3: Late-clock single-line branch separation (`R1`). -/
theorem late_branch_thm : LateBranchStatement := by
  intro S γ c e K m₀ a₀ m₁ a₁ b' Eu z₀ z₁ hγ ha₀ ha₁ hb hK h0 h1
  rcases le_max_iff.mp hK with hK0 | hK1
  · have hstep : K ≤ m₀ + a₀ * Eu := by nlinarith
    have hge : z₀ ≤ S + γ * (c * e - K) := by nlinarith
    exact le_trans (min_le_left z₀ z₁) hge
  · have hstep : K ≤ m₁ + a₁ * Eu := by nlinarith
    have hge : z₁ ≤ S + γ * (c * e - K) := by nlinarith
    exact le_trans (min_le_right z₀ z₁) hge

/-- Target 4: Clock-weighted absolute residual summation on `R`. -/
theorem clock_weighted_thm : ClockWeightedStatement := by
  intro d₁ d₂ d₃ d₄ d₅ d₆ d₇ hsum x₂ x₄ x₆ hx₂ hx₄ hx₆
  have h2 : min d₂ d₃ ≤ x₂ := by
    rcases hx₂ with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h4 : min d₄ d₅ ≤ x₄ := by
    rcases hx₄ with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h6 : min d₆ d₇ ≤ x₆ := by
    rcases hx₆ with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

/-- Target 5: Moment cancellation + singleton dilution theorem. -/
theorem global_transfer_thm : GlobalTransferStatement := by
  constructor
  · intro L Z J S_sum K_shift A B γ α ρ s r δ ν hγ hKpos hr hδ hν hS hK hcomb
    set K := B + γ + 1 / 2 + α with hKdef
    have hK_ne : K ≠ 0 := ne_of_gt hKpos
    have hlin : r * L ≤ (B + γ + α) * (Z - L) + (J - L) / 2 := by nlinarith
    have hrearr : (K + r) * L ≤ (1 / 2) * J + (B + γ + α) * Z := by rw [hKdef]; linarith
    have h1 : K * ((1 + δ) * L) = (K + r) * L := by
      rw [hδ]
      field_simp [hK_ne]
    have h2 : K * ((1 - ν) * J + ν * Z) = (1 / 2) * J + (B + γ + α) * Z := by
      rw [hν]
      have hsub : B + γ + α = K - 1 / 2 := by linarith [hKdef]
      rw [hsub]
      field_simp [hK_ne]
      ring
    have hmul : K * ((1 + δ) * L) ≤ K * ((1 - ν) * J + ν * Z) := by
      rw [h1, h2]
      exact hrearr
    nlinarith
  · intro p_star s δ ν L0 hp hs hL0 hδ0 hδ1 hν0 hν1
    refine ⟨?_, ?_⟩
    · intro Z hZ hineq
      nlinarith
    · intro hgt t L J Z hZJ hineq
      have ht_pos : 0 < t := div_pos hs hp
      have hle_J : (1 + δ) * (t * L0) ≤ (2 * t - t * t) * L0 := by
        have hcomb : (1 - ν) * J + ν * Z ≤ J := by nlinarith
        have : (1 + δ) * L ≤ J := le_trans hineq hcomb
        simpa [L, J] using this
      have hfactor : t * L0 * (1 - t - δ) ≥ 0 := by nlinarith
      have htl_pos : 0 < t * L0 := mul_pos ht_pos hL0
      have h1td : 0 ≤ 1 - t - δ := by nlinarith
      have htle : t ≤ 1 - δ := by linarith
      have h1d_pos : 0 < 1 - δ := by linarith
      rw [ge_iff_le, div_le_iff₀ h1d_pos]
      have hmul : (1 - s) = t * p_star := by
        dsimp only [t]
        field_simp [ne_of_gt hp]
      nlinarith

/-- Target 6: Exact rational arithmetic certificate binding Oli's new bound strictly above
Long (`2126275533073 / 5260386890946`) and Shao–Zhou (`2807169 / 6944990`). -/
theorem exact_bound_thm : ExactBoundStatement := by
  dsimp only [ExactBoundStatement]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end FranklCycle02Proof
