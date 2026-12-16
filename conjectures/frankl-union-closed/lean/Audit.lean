import Scope
import FranklCycle03

open FranklCycle03Scope

theorem meetsAllTargets :
    CurvatureRecoveryStatement ∧
    ThreePiecePlaneStatement ∧
    TailEndpointStatement ∧
    GroupedPriceEnvelopeStatement ∧
    SignedClockAndTransferStatement ∧
    ExactCycle03BoundStatement :=
  ⟨FranklCycle03Proof.curvature_recovery_thm,
   FranklCycle03Proof.three_piece_plane_thm,
   FranklCycle03Proof.tail_endpoint_thm,
   FranklCycle03Proof.grouped_price_envelope_thm,
   FranklCycle03Proof.signed_clock_and_transfer_thm,
   FranklCycle03Proof.exact_cycle03_bound_thm⟩
