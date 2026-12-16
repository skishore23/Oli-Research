import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs

/-!
# Scope: ADR-FRANKL-002 — Composition & Reduction Theorems for `b = 2807841934391 / 6946335868782`

Pinned standalone theorem statements formalizing every new algebraic, convexity,
clock-averaging, moment-cancellation, and singleton-dilution reduction used by Oli
in ADR-FRANKL-002 to push the Frankl union-closed frequency bound from Long's
`2126275533073 / 5260386890946` (`> 0.40420516155`) to
`2807841934391 / 6946335868782` (`> 0.40421914336`).
-/

namespace FranklCycle02Scope

/-- Hat tent function `u₀(q) = min(q, 1 - q)`. -/
noncomputable def u0 (q : ℝ) : ℝ := min q (1 - q)

/-- Kink tent function `ψ_t(q) = max(0, min((q - 1/2)/(t - 1/2), (1 - q)/(1 - t)))`. -/
noncomputable def psi (t q : ℝ) : ℝ := max 0 (min ((q - 1 / 2) / (t - 1 / 2)) ((1 - q) / (1 - t)))

/-- Common-mask price function `W(M, D, C, t; q) = M + D * u₀(q) - C * ψ_t(q)`. -/
noncomputable def maskPrice (M D C t q : ℝ) : ℝ := M + D * u0 q - C * psi t q

/-- Target 1: Band-dependent common-mask interpolation with signed `w₀, w₁` and `n₀ ≥ n₁`. -/
def BandInterpolationStatement : Prop :=
  ∀ (b₀ b₁ b u q s n₀ n₁ w₀ w₁ F₀ F₁ : ℝ),
    b₀ < b₁ → b₀ ≤ b → b ≤ b₁ → n₁ ≤ n₀ →
    F₀ ≥ n₀ * (u - b₀) + w₀ * (q - s) →
    F₁ ≥ n₁ * (u - b₁) + w₁ * (q - s) →
    let ω := (b - b₀) / (b₁ - b₀)
    (1 - ω) * F₀ + ω * F₁ ≥
      ((1 - ω) * n₀ + ω * n₁) * (u - b) + ((1 - ω) * w₀ + ω * w₁) * (q - s)

/-- Target 2: Simultaneous concavity of `W` on `[0, t]`, affinity on `[t, 1]`,
affinity on `[0, 1/2]`, and convexity of `W` on `[1/2, 1]` (so `-γ W` is concave on
both halves `[0, 1/2]` and `[1/2, 1]`). -/
def PriceShapeStatement : Prop :=
  ∀ (M D C t : ℝ),
    1 / 2 < t → t < 1 → 0 ≤ D → 0 ≤ C →
    (∀ x y θ : ℝ, 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * maskPrice M D C t x + θ * maskPrice M D C t y ≤
        maskPrice M D C t ((1 - θ) * x + θ * y)) ∧
    (∀ x y θ : ℝ, t ≤ x → x ≤ 1 → t ≤ y → y ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      maskPrice M D C t ((1 - θ) * x + θ * y) =
        (1 - θ) * maskPrice M D C t x + θ * maskPrice M D C t y) ∧
    (∀ x y θ : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ y → y ≤ 1 / 2 → 0 ≤ θ → θ ≤ 1 →
      maskPrice M D C t ((1 - θ) * x + θ * y) =
        (1 - θ) * maskPrice M D C t x + θ * maskPrice M D C t y) ∧
    (∀ x y θ : ℝ, 1 / 2 ≤ x → x ≤ 1 → 1 / 2 ≤ y → y ≤ 1 → 0 ≤ θ → θ ≤ 1 →
      maskPrice M D C t ((1 - θ) * x + θ * y) ≤
        (1 - θ) * maskPrice M D C t x + θ * maskPrice M D C t y)

/-- Target 3: Late-clock single-line branch separation (`R1`). -/
def LateBranchStatement : Prop :=
  ∀ (S γ c e K m₀ a₀ m₁ a₁ b' Eu z₀ z₁ : ℝ),
    0 ≤ γ → 0 ≤ a₀ → 0 ≤ a₁ → b' ≤ Eu →
    K ≤ max (m₀ + a₀ * b') (m₁ + a₁ * b') →
    S + γ * (c * e - (m₀ + a₀ * Eu)) ≥ z₀ →
    S + γ * (c * e - (m₁ + a₁ * Eu)) ≥ z₁ →
    S + γ * (c * e - K) ≥ min z₀ z₁

/-- Target 4: Clock-weighted absolute residual summation on `R` (probabilities `16/20, 1/20, 1/20, 2/20`). -/
def ClockWeightedStatement : Prop :=
  ∀ (d₁ d₂ d₃ d₄ d₅ d₆ d₇ : ℝ),
    0 ≤ 16 * d₁ + min d₂ d₃ + min d₄ d₅ + 2 * min d₆ d₇ →
    ∀ (x₂ x₄ x₆ : ℝ),
      (x₂ = d₂ ∨ x₂ = d₃) → (x₄ = d₄ ∨ x₄ = d₅) → (x₆ = d₆ ∨ x₆ = d₇) →
      0 ≤ (16 / 20 : ℝ) * d₁ + (1 / 20 : ℝ) * x₂ + (1 / 20 : ℝ) * x₄ + (2 / 20 : ℝ) * x₆

/-- Target 5: Moment cancellation + singleton dilution from `(1+δ)L ≤ (1-ν)J + νZ` to `p_* ≥ (1-s)/(1-δ)`. -/
def GlobalTransferStatement : Prop :=
  (∀ (L Z J S_sum K_shift A B γ α ρ s r δ ν : ℝ),
    0 ≤ γ → 0 < B + γ + 1 / 2 + α →
    r = ρ + (2 * s - 1) * α →
    δ = r / (B + γ + 1 / 2 + α) →
    ν = 1 - (1 / 2) / (B + γ + 1 / 2 + α) →
    S_sum ≤ B * (Z - L) + (J - L) / 2 →
    K_shift ≤ Z - L + A →
    S_sum + γ * K_shift + α * (Z - L) ≥ γ * A + r * L →
    (1 + δ) * L ≤ (1 - ν) * J + ν * Z) ∧
  (∀ (p_star s δ ν L0 : ℝ),
    0 < p_star → 0 < 1 - s → 0 < L0 → 0 < δ → δ < 1 → 0 ≤ ν → ν ≤ 1 →
    (∀ Z : ℝ, Z ≤ L0 → ¬ ((1 + δ) * L0 ≤ (1 - ν) * L0 + ν * Z)) ∧
    (p_star > 1 - s →
      let t := (1 - s) / p_star
      let L := t * L0
      let J := (2 * t - t * t) * L0
      ∀ Z : ℝ, Z ≤ J → (1 + δ) * L ≤ (1 - ν) * J + ν * Z →
        p_star ≥ (1 - s) / (1 - δ)))

/-- Target 6: Exact rational arithmetic certificate binding Oli's new bound strictly above
Long (`2126275533073 / 5260386890946`) and Shao–Zhou (`2807169 / 6944990`). -/
def ExactBoundStatement : Prop :=
  let s : ℚ := 5958 / 10000
  let K : ℚ := 1389 / 1000
  let ρ : ℚ := 2 / 1000000
  let α : ℚ := 332971 / 1000000000
  let r : ℚ := ρ + (2 * s - 1) * α
  let δ : ℚ := r / (K + α)
  let b_oli : ℚ := (1 - s) / (1 - δ)
  b_oli = 2807841934391 / 6946335868782 ∧
    b_oli > 2126275533073 / 5260386890946 ∧
    b_oli > 2807169 / 6944990 ∧
    b_oli > 404219143 / 1000000000

end FranklCycle02Scope
