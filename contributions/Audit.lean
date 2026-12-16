import Scope
import EconCSLib.GameTheory.CoalitionalGame.ShapleyUniqueness

open CoalitionalGame

theorem meetsTarget (N : Type*) [DecidableEq N] [Fintype N] : Characterization N :=
  shapleyValue_iff

theorem emptyPlayers : Characterization Empty := meetsTarget Empty

theorem signedPrize :
    let T : Finset (Fin 3) := {0, 1}
    let U := unanimityGame T (by simp [T]) (-3)
    U.shapleyValue 0 = -3 / 2 ∧ U.shapleyValue 1 = -3 / 2 ∧ U.shapleyValue 2 = 0 := by
  intro T U
  have h (i : Fin 3) := payoff_unanimityGame shapleyValue_satisfiesEfficiency
    shapleyValue_satisfiesSymmetry shapleyValue_satisfiesNullPlayer
    (show T.Nonempty from by simp [T]) (-3) i
  change shapleyValue U 0 = _ ∧ shapleyValue U 1 = _ ∧ shapleyValue U 2 = _
  unfold U
  rw [h 0, h 1, h 2]
  norm_num [T, Finset.card_insert_of_notMem]

#print axioms unanimityGame_isNullPlayer
#print axioms unanimityGame_areSymmetric
#print axioms payoff_unanimityGame
#print axioms shapleyValue_satisfiesSymmetry
#print axioms shapleyValue_satisfiesNullPlayer
#print axioms shapleyValue_satisfiesAdditivity
#print axioms unanimityGame_induction
#print axioms shapleyValue_unique
#print axioms shapleyValue_iff
#print axioms meetsTarget
#print axioms emptyPlayers
#print axioms signedPrize
