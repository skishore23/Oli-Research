import Proof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

namespace CloudTransport

theorem meetsTarget : CloudTransport.statement := result

-- Run the rational program on a singleton, translation and repeated points.
#guard distance ![-1] ![1/2] == 3/2
#guard distance ![-2, 0, 4] ![1, 3, 7] == 3
#guard distance ![2, 0, 0] ![0, 1, 1] == 2/3
#guard distance ![0, 2, 0] ![1, 1, 0] == 2/3
#guard distance ![1, 0, 1] ![1, 1, 0] == 0
#guard distance ![0, 0] ![0, 2] == 1

/-- Both sources split their mass equally. This is a feasible nonpermutation plan. -/
theorem splitPlan :
    coupling (n := 1) (fun _ _ => 1/4) ∧
    cost ![0, 0] ![0, 2] (fun _ _ => 1/4) = 1 := by
  norm_num [coupling, cost, Fin.sum_univ_succ]

/-- Sending everything to the first destination passes row tests but costs zero. -/
noncomputable def invalid (_i j : Fin 2) : ℝ := if j = 0 then 1/2 else 0

theorem missingColumn :
    (∀ i j, 0 ≤ invalid i j) ∧ (∀ i, ∑ j, invalid i j = 1/2) ∧
    cost ![0, 0] ![0, 2] invalid = 0 ∧ ¬ coupling invalid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold invalid
    split <;> norm_num
  · intro i
    norm_num [invalid, Fin.sum_univ_succ]
  · norm_num [invalid, cost, Fin.sum_univ_succ]
  · intro h
    have hcol := h.2.2 1
    norm_num [invalid, Fin.sum_univ_succ] at hcol

end CloudTransport
