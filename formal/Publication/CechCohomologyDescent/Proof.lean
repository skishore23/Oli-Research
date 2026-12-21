import Publication.CechCohomologyDescent.Core
import Publication.CechCohomologyDescent.CyclicCompleteness
import Publication.CechCohomologyDescent.GraphClassification
import Publication.CechCohomologyDescent.PawWitness

namespace CechCohomologyDescent

/-- Complete machine-checked proof of the 5-part Čech cohomology descent and site classification
theorem (`CechCohomologyDescent.statement`). -/
theorem result : statement :=
  ⟨part1_cyclic_completeness,
   part2_cocycle_lift,
   part3_diamond_refutation,
   part4_graph_classification,
   part5_paw_witness⟩

end CechCohomologyDescent
