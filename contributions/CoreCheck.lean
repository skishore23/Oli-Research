import EconCSLib.GameTheory.CoalitionalGame.ShapleyValue

namespace CoalitionalGame
variable {N : Type*} [DecidableEq N] [Fintype N] (G : CoalitionalGame N ℝ)

omit [Fintype N] in
example (hG : G.IsConvex) {S T : Finset N} {i : N} (hst : S ⊆ T) (hi : i ∉ T) :
    G.marginalContrib i S ≤ G.marginalContrib i T :=
  G.marginalContrib_mono_of_isConvex hG hst hi

example : G.IsConvex → G.shapleyValue ∈ G.Core := G.shapleyValue_mem_core_of_isConvex

example : G.IsConvex → G.Core.Nonempty := G.core_nonempty_of_isConvex

#print axioms marginalContrib_mono_of_isConvex
#print axioms shapleyValue_mem_core_of_isConvex
#print axioms core_nonempty_of_isConvex
end CoalitionalGame
