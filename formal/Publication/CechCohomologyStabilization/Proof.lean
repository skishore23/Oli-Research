import Publication.CechCohomologyStabilization.Stabilization
import Publication.CechCohomologyStabilization.Tightness
import Publication.CechCohomologyStabilization.Separation

namespace CechCohomologyStabilization

/-- Pure-kernel Lean 4.36.0 proof of the complete four-part theorem
`CechCohomologyStabilization.statement`. -/
theorem result : statement :=
  ⟨fun R _ _ sc em C₀ s₀ hs₀ => part1_local_stabilization R sc em C₀ s₀ hs₀,
   fun R _ _ sc em => part2_strong_stabilization R sc em,
   fun m hm => part3_tightness_all_cycles m hm,
   part4_identical_intersection_graph_separation⟩

end CechCohomologyStabilization
