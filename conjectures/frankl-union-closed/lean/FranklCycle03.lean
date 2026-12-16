import Scope

open FranklCycle03Scope

namespace FranklCycle03Proof

/-- Target 1: Curvature recovery in posterior rounding. -/
theorem curvature_recovery_thm : CurvatureRecoveryStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro y s v hy0 hy1 hs0 hs1 hv0 hv1
    have h1sy : 0 < 1 - s * y := by nlinarith
    have h1vy : 0 < 1 - v * y := by nlinarith
    have h1sy_ne : 1 - s * y ≠ 0 := ne_of_gt h1sy
    have h1vy_ne : 1 - v * y ≠ 0 := ne_of_gt h1vy
    dsimp only [curvRatio]
    rw [ge_iff_le, ← sub_nonneg]
    have hid :
        v * (1 - y) / (1 - v * y) -
          (s * (1 - y) / (1 - s * y) + (1 - y) / (1 - s * y) ^ 2 * (v - s)) =
        y * (1 - y) * (v - s) ^ 2 / ((1 - v * y) * (1 - s * y) ^ 2) := by
      have hden_ne : (1 - v * y) * (1 - s * y) ^ 2 ≠ 0 :=
        mul_ne_zero h1vy_ne (pow_ne_zero 2 h1sy_ne)
      rw [eq_div_iff hden_ne]
      have h1 : v * (1 - y) / (1 - v * y) * ((1 - v * y) * (1 - s * y) ^ 2) =
          v * (1 - y) * (1 - s * y) ^ 2 := by
        field_simp [h1vy_ne]
      have h2 : s * (1 - y) / (1 - s * y) * ((1 - v * y) * (1 - s * y) ^ 2) =
          s * (1 - y) * (1 - v * y) * (1 - s * y) := by
        field_simp [h1sy_ne]
      have h3 : (1 - y) / (1 - s * y) ^ 2 * (v - s) * ((1 - v * y) * (1 - s * y) ^ 2) =
          (1 - y) * (v - s) * (1 - v * y) := by
        have hsq_ne : (1 - s * y) ^ 2 ≠ 0 := pow_ne_zero 2 h1sy_ne
        calc
          (1 - y) / (1 - s * y) ^ 2 * (v - s) * ((1 - v * y) * (1 - s * y) ^ 2)
            = ((1 - y) / (1 - s * y) ^ 2 * (1 - s * y) ^ 2) * ((v - s) * (1 - v * y)) := by ring
          _ = (1 - y) * ((v - s) * (1 - v * y)) := by rw [div_mul_cancel₀ _ hsq_ne]
          _ = (1 - y) * (v - s) * (1 - v * y) := by ring
      calc
        (v * (1 - y) / (1 - v * y) -
            (s * (1 - y) / (1 - s * y) + (1 - y) / (1 - s * y) ^ 2 * (v - s))) *
            ((1 - v * y) * (1 - s * y) ^ 2)
          = v * (1 - y) / (1 - v * y) * ((1 - v * y) * (1 - s * y) ^ 2) -
            (s * (1 - y) / (1 - s * y) * ((1 - v * y) * (1 - s * y) ^ 2) +
              (1 - y) / (1 - s * y) ^ 2 * (v - s) * ((1 - v * y) * (1 - s * y) ^ 2)) := by ring
        _ = v * (1 - y) * (1 - s * y) ^ 2 -
            (s * (1 - y) * (1 - v * y) * (1 - s * y) + (1 - y) * (v - s) * (1 - v * y)) := by
              rw [h1, h2, h3]
        _ = y * (1 - y) * (v - s) ^ 2 := by ring
    rw [hid]
    have hnum : 0 ≤ y * (1 - y) * (v - s) ^ 2 :=
      mul_nonneg (mul_nonneg hy0 (by linarith)) (sq_nonneg _)
    have hden : 0 < (1 - v * y) * (1 - s * y) ^ 2 := mul_pos h1vy (sq_pos_of_pos h1sy)
    exact div_nonneg hnum (le_of_lt hden)
  · intro y t s hy0 hyt ht1 hs0 hs1 hst
    have h1sy : 0 < 1 - s * y := by nlinarith
    have h1st : 0 < 1 - s * t := by linarith
    have h1sy_ne : 1 - s * y ≠ 0 := ne_of_gt h1sy
    have h1st_ne : 1 - s * t ≠ 0 := ne_of_gt h1st
    dsimp only [curvRatio]
    rw [ge_iff_le, ← sub_nonneg]
    have hid :
        s * (1 - y) / (1 - s * y) - s * (1 - t) / (1 - s * t) =
        s * (1 - s) * (t - y) / ((1 - s * y) * (1 - s * t)) := by
      field_simp [h1sy_ne, h1st_ne]
      ring
    rw [hid]
    have hnum : 0 ≤ s * (1 - s) * (t - y) :=
      mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
    have hden : 0 < (1 - s * y) * (1 - s * t) := mul_pos h1sy h1st
    exact div_nonneg hnum (le_of_lt hden)
  · intro r w_node w_cell H h_x E hr hw0 hww hhE hhH
    have hmin_le : min r w_node ≤ min r w_cell := by
      exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) hww)
    have hmin_nn : 0 ≤ min r w_node := le_min hr hw0
    have hmax_le : max 0 (H - E) ≤ H - h_x := max_le (by linarith) (by linarith)
    have hmax_nn : 0 ≤ max 0 (H - E) := le_max_left _ _
    have hprod : min r w_node * max 0 (H - E) ≤ min r w_cell * (H - h_x) := by
      nlinarith
    linarith

/-- Target 2: Exact three-piece zero-exchange transfer plane inequalities. -/
theorem three_piece_plane_thm : ThreePiecePlaneStatement := by
  constructor
  · intro a b z g L ha hb hz0 hz1 hg hL
    have hab : 0 < a + b := by linarith
    have h1z : 0 < 1 - z := by linarith
    have hcore : -J2 a b - b * Real.log z - a * Real.log (1 - z) ≥ 0 := by
      dsimp only [J2]
      have hu1_pos : 0 < (a + b) * (1 - z) / a := div_pos (mul_pos hab h1z) ha
      have hu2_pos : 0 < (a + b) * z / b := div_pos (mul_pos hab hz0) hb
      have hlog1 := Real.log_le_sub_one_of_pos hu1_pos
      have hlog2 := Real.log_le_sub_one_of_pos hu2_pos
      have heq1 : Real.log ((a + b) * (1 - z) / a) =
          Real.log (1 - z) - Real.log (a / (a + b)) := by
        rw [Real.log_div (ne_of_gt (mul_pos hab h1z)) (ne_of_gt ha),
            Real.log_mul (ne_of_gt hab) (ne_of_gt h1z),
            Real.log_div (ne_of_gt ha) (ne_of_gt hab)]
        ring
      have heq2 : Real.log ((a + b) * z / b) =
          Real.log z - Real.log (b / (a + b)) := by
        rw [Real.log_div (ne_of_gt (mul_pos hab hz0)) (ne_of_gt hb),
            Real.log_mul (ne_of_gt hab) (ne_of_gt hz0),
            Real.log_div (ne_of_gt hb) (ne_of_gt hab)]
        ring
      rw [heq1] at hlog1
      rw [heq2] at hlog2
      have hm1 : a * (Real.log (1 - z) - Real.log (a / (a + b))) ≤
          (a + b) * (1 - z) - a := by
        have := mul_le_mul_of_nonneg_left hlog1 (le_of_lt ha)
        have hsimp : a * ((a + b) * (1 - z) / a - 1) = (a + b) * (1 - z) - a := by
          field_simp [ne_of_gt ha]
        linarith
      have hm2 : b * (Real.log z - Real.log (b / (a + b))) ≤
          (a + b) * z - b := by
        have := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hb)
        have hsimp : b * ((a + b) * z / b - 1) = (a + b) * z - b := by
          field_simp [ne_of_gt hb]
        linarith
      linarith
    have hLmul : L * b ≥ (-g * Real.log z) * b := by nlinarith
    have hgmul : g * (-J2 a b - b * Real.log z - a * Real.log (1 - z)) ≥ 0 := by nlinarith
    linarith
  · intro v β z g L hβ hβv hvz hz1 hg hL
    have hv0 : 0 < v := lt_of_lt_of_le hβ hβv
    have hv1 : v < 1 := lt_of_le_of_lt hvz hz1
    have h1v : 0 < 1 - v := by linarith
    have hd : 0 < 1 - v + β := by linarith
    have hlogvz : Real.log v ≤ Real.log z := Real.log_le_log hv0 hvz
    have hcore : -J2 (1 - v) β - β * Real.log z ≥ -binEnt v - v * Real.log z := by
      dsimp only [J2, binEnt]
      have hstep1 : (v - β) * Real.log v ≤ (v - β) * Real.log z := by nlinarith
      have hlog1 := Real.log_le_sub_one_of_pos hd
      have hu2_pos : 0 < (1 - v + β) * v / β := div_pos (mul_pos hd hv0) hβ
      have hlog2 := Real.log_le_sub_one_of_pos hu2_pos
      have heq2 : Real.log ((1 - v + β) * v / β) =
          Real.log (1 - v + β) + Real.log v - Real.log β := by
        rw [Real.log_div (ne_of_gt (mul_pos hd hv0)) (ne_of_gt hβ),
            Real.log_mul (ne_of_gt hd) (ne_of_gt hv0)]
      rw [heq2] at hlog2
      have hm1 : (1 - v) * Real.log (1 - v + β) ≤ (1 - v) * (β - v) := by
        have := mul_le_mul_of_nonneg_left hlog1 (le_of_lt h1v)
        linarith
      have hm2 : β * (Real.log (1 - v + β) + Real.log v - Real.log β) ≤
          (1 - v + β) * v - β := by
        have := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hβ)
        have hsimp : β * ((1 - v + β) * v / β - 1) = (1 - v + β) * v - β := by
          field_simp [ne_of_gt hβ]
        linarith
      have hdiv1 : Real.log ((1 - v) / (1 - v + β)) =
          Real.log (1 - v) - Real.log (1 - v + β) :=
        Real.log_div (ne_of_gt h1v) (ne_of_gt hd)
      have hdiv2 : Real.log (β / (1 - v + β)) =
          Real.log β - Real.log (1 - v + β) :=
        Real.log_div (ne_of_gt hβ) (ne_of_gt hd)
      rw [hdiv1, hdiv2]
      nlinarith
    have hLmul : L * β ≥ (-g * Real.log z) * β := by nlinarith
    have hgmul : g * (-J2 (1 - v) β - β * Real.log z - (-binEnt v - v * Real.log z)) ≥ 0 := by
      nlinarith
    linarith

/-- Target 3: Exact tail endpoint concavity + recovery and upgraded small-end quadratic charge. -/
theorem tail_endpoint_thm : TailEndpointStatement := by
  constructor
  · intro C0 slope N l h α hlh hN hα F gap diff
    have hdiff : F h - F l = diff := by
      dsimp only [F, diff]
      ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [gap]
      rcases le_total (F l) (F h) with hle | hle
      · have hd0 : 0 ≤ diff := by linarith
        rw [min_eq_left hle, min_eq_left hd0]
        ring
      · have hd0 : diff ≤ 0 := by linarith
        rw [min_eq_right hle, min_eq_right hd0]
        linarith
    · dsimp only [gap]
      rcases le_total (F l) (F h) with hle | hle
      · have hd0 : 0 ≤ diff := by linarith
        rw [min_eq_left hle, max_eq_right hd0]
        linarith
      · have hd0 : diff ≤ 0 := by linarith
        rw [min_eq_right hle, max_eq_left hd0]
        ring
    · intro hFl hFh z hlz hzh
      have hhl : 0 < h - l := by linarith
      set ω := (z - l) / (h - l) with hωdef
      have hω0 : 0 ≤ ω := div_nonneg (by linarith) (le_of_lt hhl)
      have hω1 : ω ≤ 1 := by
        rw [hωdef, div_le_one hhl]
        linarith
      have hz_eq : z = (1 - ω) * l + ω * h := by
        rw [hωdef]
        field_simp [ne_of_gt hhl]
        ring
      have hquad :
          (F z - α * z ^ 2) - ((1 - ω) * (F l - α * l ^ 2) + ω * (F h - α * h ^ 2)) =
          (N + α) * ω * (1 - ω) * (h - l) ^ 2 := by
        dsimp only [F]
        rw [hz_eq]
        ring
      have hrem : 0 ≤ (N + α) * ω * (1 - ω) * (h - l) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hω0) (by linarith)) (sq_nonneg _)
      have hlin : 0 < (1 - ω) * (F l - α * l ^ 2) + ω * (F h - α * h ^ 2) := by
        have hpos1 : 0 < F l - α * l ^ 2 := by linarith
        have hpos2 : 0 < F h - α * h ^ 2 := by linarith
        by_cases h0 : ω = 0
        · rw [h0]; linarith
        · have hωpos : 0 < ω := lt_of_le_of_ne hω0 (Ne.symm h0)
          nlinarith
      linarith
  · intro Cstar N1 D' A' e z' zold zplus a hC hN1 hD' hA' he hz' hzold hzplus hsplit hCbig hquad ha
    have hD'_ne : D' ≠ 0 := ne_of_gt hD'
    have hcomp :
        2 * ((2019 : ℝ) / 1000) * A' * a * zplus - D' * a ^ 2 =
        ((2019 : ℝ) / 1000 * A') ^ 2 / D' * zplus ^ 2 := by
      rw [ha]
      field_simp [hD'_ne]
      ring
    have hratio : N1 < ((2019 : ℝ) / 1000 * A') ^ 2 / D' := by
      rw [lt_div_iff₀ hD']
      exact hquad
    have hplus : N1 * zplus ^ 2 ≤ ((2019 : ℝ) / 1000 * A') ^ 2 / D' * zplus ^ 2 := by
      have : 0 ≤ zplus ^ 2 := sq_nonneg _
      nlinarith
    have hrest : Cstar * e - N1 * (zold ^ 2 - zplus ^ 2) ≥ 0 := by
      nlinarith
    linarith

/-- Target 4: Grouped band linear price envelope across posterior bands and jumps. -/
theorem grouped_price_envelope_thm : GroupedPriceEnvelopeStatement := by
  intro M0 L1 b0 b1 V0 V1 ω u_ord hL1 hω0 hω1 h0 h1 hle
  have hconv : (1 - ω) * V0 + ω * V1 ≤ M0 + L1 * ((1 - ω) * b0 + ω * b1) := by nlinarith
  nlinarith

/-- Target 5: Signed clock summation, clock identities, and global dilution transfer. -/
theorem signed_clock_and_transfer_thm : SignedClockAndTransferStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ d₃ d₄ d₅ d₆ d₇ hsum x₂ x₄ x₆ hx₂ hx₄ hx₆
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
  · constructor <;> norm_num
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

/-- Target 6: Exact rational arithmetic certificate for Cycle 03 bound. -/
theorem exact_cycle03_bound_thm : ExactCycle03BoundStatement := by
  dsimp only [ExactCycle03BoundStatement]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end FranklCycle03Proof
