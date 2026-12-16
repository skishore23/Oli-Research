import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace FranklCycle03Scope

/-- Second-derivative curvature ratio `∂_{yy} h(vy) / h''(y) = v(1-y)/(1-vy)`. -/
noncomputable def curvRatio (y v : ℝ) : ℝ := v * (1 - y) / (1 - v * y)

/-- Two-argument Shannon entropy `J₂(a, b) = -(a ln(a/(a+b)) + b ln(b/(a+b)))`. -/
noncomputable def J2 (a b : ℝ) : ℝ :=
  -(a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)))

/-- Binary entropy in nats `h(v) = -(v ln v + (1-v) ln(1-v))`. -/
noncomputable def binEnt (v : ℝ) : ℝ :=
  -(v * Real.log v + (1 - v) * Real.log (1 - v))

/-- Target 1: Curvature recovery in posterior rounding.
(a) Tangent convexity of `curvRatio y v` in `v` (supporting `E[curvRatio y V] ≥ curvRatio y s`).
(b) Decrease of `curvRatio y s` in `y`, giving cell floor `w = s(1-t)/(1-st)`.
(c) Conservativeness of taking the smaller incident node weight `w_node ≤ w_cell` and
    upper entropy enclosure `E ≥ h_x`. -/
def CurvatureRecoveryStatement : Prop :=
  (∀ (y s v : ℝ), 0 ≤ y → y < 1 → 0 ≤ s → s ≤ 1 → 0 ≤ v → v ≤ 1 →
    curvRatio y v ≥ curvRatio y s + ((1 - y) / (1 - s * y) ^ 2) * (v - s)) ∧
  (∀ (y t s : ℝ), 0 ≤ y → y ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → s * t < 1 →
    curvRatio y s ≥ curvRatio t s) ∧
  (∀ (r w_node w_cell H h_x E : ℝ),
    0 ≤ r → 0 ≤ w_node → w_node ≤ w_cell → h_x ≤ E → h_x ≤ H →
    r * H - min r w_cell * (H - h_x) ≤ r * H - min r w_node * max 0 (H - E))

/-- Target 2: Exact three-piece zero-exchange transfer plane inequalities.
(a) Unconstrained Gibbs/KL bound `-g J₂(a,b) + L b ≥ g a ln(1-z)` for `L ≥ -g ln z`.
(b) Boundary bound on `0 < β ≤ v ≤ z < 1`: `-g J₂(1-v,β) + L β ≥ -g h(v) + (-g ln z) v`. -/
def ThreePiecePlaneStatement : Prop :=
  (∀ (a b z g L : ℝ), 0 < a → 0 < b → 0 < z → z < 1 → 0 ≤ g → L ≥ -g * Real.log z →
    -g * J2 a b + L * b ≥ g * a * Real.log (1 - z)) ∧
  (∀ (v β z g L : ℝ), 0 < β → β ≤ v → v ≤ z → z < 1 → 0 ≤ g → L ≥ -g * Real.log z →
    -g * J2 (1 - v) β + L * β ≥ -g * binEnt v + (-g * Real.log z) * v)

/-- Target 3: Exact tail endpoint concavity + recovery and upgraded small-end quadratic charge. -/
def TailEndpointStatement : Prop :=
  (∀ (C0 slope N l h α : ℝ), l < h → 0 ≤ N → 0 ≤ α →
    let F := fun z : ℝ => C0 + slope * z - N * z ^ 2
    let gap := min (F l) (F h)
    let diff := (h - l) * (slope - N * (l + h))
    F l = gap - min 0 diff ∧
    F h = gap + max 0 diff ∧
    (F l > α * l ^ 2 → F h > α * h ^ 2 → ∀ z : ℝ, l ≤ z → z ≤ h → F z > α * z ^ 2)) ∧
  (∀ (Cstar N1 D' A' e z' zold zplus a : ℝ),
    0 < Cstar → 0 < N1 → 0 < D' → 0 < A' → 0 < e → 0 < z' →
    0 ≤ zold → 0 ≤ zplus →
    zold ^ 2 - zplus ^ 2 ≤ 24 * z' * e →
    Cstar > 24 * N1 * z' →
    ((2019 : ℝ) / 1000 * A') ^ 2 > N1 * D' →
    a = ((2019 : ℝ) / 1000 * A' * zplus) / D' →
    Cstar * e - N1 * zold ^ 2 + 2 * ((2019 : ℝ) / 1000) * A' * a * zplus - D' * a ^ 2 ≥ 0)

/-- Target 4: Grouped band linear price envelope across posterior bands and jumps. -/
def GroupedPriceEnvelopeStatement : Prop :=
  ∀ (M0 L1 b0 b1 V0 V1 ω u_ord : ℝ),
    0 ≤ L1 → 0 ≤ ω → ω ≤ 1 →
    M0 + L1 * b0 ≥ V0 →
    M0 + L1 * b1 ≥ V1 →
    (1 - ω) * b0 + ω * b1 ≤ u_ord →
    (1 - ω) * V0 + ω * V1 ≤ M0 + L1 * u_ord

/-- Target 5: Signed clock summation (permitting negative R1/R6/R7), clock identities,
and global moment cancellation + singleton dilution. -/
def SignedClockAndTransferStatement : Prop :=
  (∀ (d₁ d₂ d₃ d₄ d₅ d₆ d₇ : ℝ),
    (16 * d₁ + min d₂ d₃ + min d₄ d₅ + 2 * min d₆ d₇) / 20 ≥ 0 →
    ∀ (x₂ x₄ x₆ : ℝ), (x₂ = d₂ ∨ x₂ = d₃) → (x₄ = d₄ ∨ x₄ = d₅) → (x₆ = d₆ ∨ x₆ = d₇) →
    (16 * d₁ + x₂ + x₄ + 2 * x₆) / 20 ≥ 0) ∧
  ((5 : ℚ) / 100 * (1206 / 100000) + (10 / 100) * (-161 / 100000) +
      (5 / 100) * (-884 / 100000) = 0 ∧
    (5 : ℚ) / 100 * (20 / 100) + (10 / 100) * (8 / 100) = (80 / 100) * (225 / 10000)) ∧
  (∀ (p_star s δ ν L0 : ℝ),
    0 < p_star → 0 < 1 - s → 0 < L0 → 0 < δ → δ < 1 → 0 ≤ ν → ν ≤ 1 →
    (∀ Z : ℝ, Z ≤ L0 → ¬ ((1 + δ) * L0 ≤ (1 - ν) * L0 + ν * Z)) ∧
    (p_star > 1 - s →
      let t := (1 - s) / p_star
      let L := t * L0
      let J := (2 * t - t * t) * L0
      ∀ Z : ℝ, Z ≤ J → (1 + δ) * L ≤ (1 - ν) * J + ν * Z →
        p_star ≥ (1 - s) / (1 - δ)))

/-- Target 6: Exact rational arithmetic certificate for Cycle 03 bound
`11233338447 / 27789284894 > 0.404232728`, strictly exceeding Cycle 02, Long, and Shao–Zhou. -/
def ExactCycle03BoundStatement : Prop :=
  let s : ℚ := 2979 / 5000
  let K : ℚ := 1389 / 1000
  let ρ : ℚ := 1 / 500000
  let α : ℚ := 2307 / 4000000
  let r : ℚ := ρ + (2 * s - 1) * α
  let δ : ℚ := r / (K + α)
  let ν : ℚ := 1 - (1 / 2) / (K + α)
  let b_oli3 : ℚ := (1 - s) / (1 - δ)
  b_oli3 = 11233338447 / 27789284894 ∧
    δ = 1125053 / 13895767500 ∧
    ν = 3558307 / 5558307 ∧
    b_oli3 > 2807841934391 / 6946335868782 ∧
    b_oli3 > 2126275533073 / 5260386890946 ∧
    b_oli3 > 2807169 / 6944990 ∧
    b_oli3 > 404232728 / 1000000000 ∧
    b_oli3 - 2807841934391 / 6946335868782 = 655582113108068000 / 48258426606748499694777

end FranklCycle03Scope
