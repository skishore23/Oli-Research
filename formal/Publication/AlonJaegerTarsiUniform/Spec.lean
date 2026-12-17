import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AlonJaegerTarsiUniform

open scoped BigOperators

/-- A matrix `M : Matrix (Fin n) (Fin n) (ZMod p)` satisfies inhomogeneous AJT if for all
forbidden vectors `c, d : Fin n → ZMod p`, there exists `x : Fin n → ZMod p` with
`x i ≠ c i` and `(M.mulVec x) i ≠ d i` for every `i : Fin n`. -/
def SatisfiesInhomAJT {p n : Nat} (M : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  ∀ c d : Fin n → ZMod p, ∃ x : Fin n → ZMod p,
    (∀ i, x i ≠ c i) ∧ (∀ i, (M.mulVec x) i ≠ d i)

/-- The two-basis group-ring product `∏ i, (1 - g^{eᵢ}) * ∏ i, (1 - g^{aᵢ})` in
`ZMod p[Fin n → ZMod p]`, where `eᵢ` are standard basis vectors and `aᵢ` are the rows of `M`. -/
noncomputable def twoBasisProd {p n : Nat} (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    AddMonoidAlgebra (ZMod p) (Fin n → ZMod p) :=
  (∏ i : Fin n, (1 - AddMonoidAlgebra.single (Pi.single i (1 : ZMod p)) (1 : ZMod p))) *
  (∏ i : Fin n, (1 - AddMonoidAlgebra.single (fun j => M i j) (1 : ZMod p)))

/-- Dimension-uniform exponential lower bound for the Alon–Jaeger–Tarsi problem:
for every prime `p ≥ 5`, every dimension `n` with `n + 2 ≤ 7 * 2 ^ (p - 4)`, and every
invertible matrix `M ∈ GL_n(ZMod p)`, the mod-`p` two-basis group-ring product is nonzero
and inhomogeneous AJT (hence homogeneous AJT at `c = d = 0`) holds for `M`. -/
def statement : Prop :=
  ∀ (p n : Nat), Nat.Prime p → 5 ≤ p → n + 2 ≤ 7 * 2 ^ (p - 4) →
    ∀ (M : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit M.det →
      twoBasisProd M ≠ 0 ∧ SatisfiesInhomAJT M

end AlonJaegerTarsiUniform
