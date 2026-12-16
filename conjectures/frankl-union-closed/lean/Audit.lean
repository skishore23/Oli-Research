import Scope
import FranklCycle02

/-!
# Audit: Exact Binding of Proved Theorems to Pinned `Scope.lean` Targets
-/

open FranklCycle02Scope
open FranklCycle02Proof

theorem meetsBandInterpolation : BandInterpolationStatement := band_interpolation_thm
theorem meetsPriceShape : PriceShapeStatement := price_shape_thm
theorem meetsLateBranch : LateBranchStatement := late_branch_thm
theorem meetsClockWeighted : ClockWeightedStatement := clock_weighted_thm
theorem meetsGlobalTransfer : GlobalTransferStatement := global_transfer_thm
theorem meetsExactBound : ExactBoundStatement := exact_bound_thm

/-- Combined statement binding all six pinned targets in `Scope.lean`. -/
theorem meetsAllTargets :
    BandInterpolationStatement ∧ PriceShapeStatement ∧ LateBranchStatement ∧
      ClockWeightedStatement ∧ GlobalTransferStatement ∧ ExactBoundStatement :=
  ⟨meetsBandInterpolation, meetsPriceShape, meetsLateBranch,
    meetsClockWeighted, meetsGlobalTransfer, meetsExactBound⟩
