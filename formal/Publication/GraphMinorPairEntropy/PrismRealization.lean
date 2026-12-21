import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Publication.ChordalPairEntropy.BinaryRealization
import Publication.GraphMinorPairEntropy.Spec
import Publication.GraphMinorPairEntropy.PrismConeCert
import Publication.GraphMinorPairEntropy.PrismDD

namespace GraphMinorPairEntropy

open scoped BigOperators
open PrismConeCert

/-! ### The 6-vertex triangular prism graph `PrismGraph` -/

/-- Adjacency relation of the 6-vertex triangular prism: triangles `{0,1,2}` and `{3,4,5}`
joined by the matching `0-3, 1-4, 2-5`. -/
def PrismAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
  (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
  (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)

instance : DecidableRel PrismAdj := fun _ _ => by unfold PrismAdj; infer_instance

/-- The 6-vertex, 9-edge triangular prism graph. -/
def PrismGraph : SimpleGraph (Fin 6) where
  Adj := PrismAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Observed 15-vector of a rational polymatroid `h : Finset (Fin 6) → ℚ` on `PrismGraph`. -/
def prismVec (h : Finset (Fin 6) → ℚ) : Fin 15 → ℚ
  | 0  => h {0}
  | 1  => h {1}
  | 2  => h {2}
  | 3  => h {3}
  | 4  => h {4}
  | 5  => h {5}
  | 6  => h {0, 1}
  | 7  => h {1, 2}
  | 8  => h {0, 2}
  | 9  => h {3, 4}
  | 10 => h {4, 5}
  | 11 => h {3, 5}
  | 12 => h {0, 3}
  | 13 => h {1, 4}
  | 14 => h {2, 5}

private lemma dotQ_v15_prism (v : V15) (h : Finset (Fin 6) → ℚ) :
    dotQ v.toQ (prismVec h) =
      (v.v0 : ℚ) * h {0} + (v.v1 : ℚ) * h {1} + (v.v2 : ℚ) * h {2} +
      (v.v3 : ℚ) * h {3} + (v.v4 : ℚ) * h {4} + (v.v5 : ℚ) * h {5} +
      (v.e01 : ℚ) * h {0, 1} + (v.e12 : ℚ) * h {1, 2} + (v.e02 : ℚ) * h {0, 2} +
      (v.e34 : ℚ) * h {3, 4} + (v.e45 : ℚ) * h {4, 5} + (v.e35 : ℚ) * h {3, 5} +
      (v.e03 : ℚ) * h {0, 3} + (v.e14 : ℚ) * h {1, 4} + (v.e25 : ℚ) * h {2, 5} := by
  simp [dotQ, Fin.sum_univ_succ, PrismConeCert.V15.toQ, prismVec]
  ring

/-! ### Exact proofs of all 13 base facet inequalities from `IsRatPolymatroid h` -/

private lemma pmono {h : Finset (Fin 6) → ℚ} (hh : ChordalPairEntropy.IsRatPolymatroid h)
    (A B : Finset (Fin 6)) (hAB : A ⊆ B) : h A ≤ h B :=
  hh.2.1 A B hAB

private lemma psubmod {h : Finset (Fin 6) → ℚ} (hh : ChordalPairEntropy.IsRatPolymatroid h)
    (A B U I : Finset (Fin 6)) (hU : A ∪ B = U) (hI : A ∩ B = I) :
    h U + h I ≤ h A + h B := by
  rw [← hU, ← hI]; exact hh.2.2 A B

private lemma baseFacet_nonneg (b : Fin 13) {h : Finset (Fin 6) → ℚ}
    (hh : ChordalPairEntropy.IsRatPolymatroid h) :
    0 ≤ dotQ (baseFacets.getD b.val V15.zero).toQ (prismVec h) := by
  rw [dotQ_v15_prism]
  fin_cases b
  · -- 0: h(0) + h(1) - h(01)
    change 0 ≤ (1 : ℚ) * h {0} + (1 : ℚ) * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + 0 * h {5} +
      (-1 : ℚ) * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + 0 * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      0 * h {0, 3} + 0 * h {1, 4} + 0 * h {2, 5}
    have s := psubmod hh {0} {1} {0, 1} ∅ (by decide) (by decide)
    rw [hh.1] at s; linarith
  · -- 1: h(0) + h(3) - h(03)
    change 0 ≤ (1 : ℚ) * h {0} + 0 * h {1} + 0 * h {2} + (1 : ℚ) * h {3} + 0 * h {4} + 0 * h {5} +
      0 * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + 0 * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      (-1 : ℚ) * h {0, 3} + 0 * h {1, 4} + 0 * h {2, 5}
    have s := psubmod hh {0} {3} {0, 3} ∅ (by decide) (by decide)
    rw [hh.1] at s; linarith
  · -- 2: h(01) + h(02) - h(0) - h(12)
    change 0 ≤ (-1 : ℚ) * h {0} + 0 * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + 0 * h {5} +
      (1 : ℚ) * h {0, 1} + (-1 : ℚ) * h {1, 2} + (1 : ℚ) * h {0, 2} + 0 * h {3, 4} + 0 * h {4, 5} +
      0 * h {3, 5} + 0 * h {0, 3} + 0 * h {1, 4} + 0 * h {2, 5}
    have s1 := psubmod hh {0, 1} {0, 2} {0, 1, 2} {0} (by decide) (by decide)
    have s2 := pmono hh {1, 2} {0, 1, 2} (by decide)
    linarith
  · -- 3: h(01) - h(0)
    change 0 ≤ (-1 : ℚ) * h {0} + 0 * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + 0 * h {5} +
      (1 : ℚ) * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + 0 * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      0 * h {0, 3} + 0 * h {1, 4} + 0 * h {2, 5}
    have s := pmono hh {0} {0, 1} (by decide); linarith
  · -- 4: h(03) - h(0)
    change 0 ≤ (-1 : ℚ) * h {0} + 0 * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + 0 * h {5} +
      0 * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + 0 * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      (1 : ℚ) * h {0, 3} + 0 * h {1, 4} + 0 * h {2, 5}
    have s := pmono hh {0} {0, 3} (by decide); linarith
  · -- 5: h(01) + h(14) + h(34) - h(1) - h(4) - h(03)
    change 0 ≤ 0 * h {0} + (-1 : ℚ) * h {1} + 0 * h {2} + 0 * h {3} + (-1 : ℚ) * h {4} + 0 * h {5} +
      (1 : ℚ) * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + (1 : ℚ) * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      (-1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + 0 * h {2, 5}
    have s1 := psubmod hh {0, 1} {1, 4} {0, 1, 4} {1} (by decide) (by decide)
    have s2 := psubmod hh {0, 1, 4} {3, 4} {0, 1, 3, 4} {4} (by decide) (by decide)
    have s3 := pmono hh {0, 3} {0, 1, 3, 4} (by decide)
    linarith
  · -- 6: h(03) + h(34) + h(14) - h(3) - h(4) - h(01)
    change 0 ≤ 0 * h {0} + 0 * h {1} + 0 * h {2} + (-1 : ℚ) * h {3} + (-1 : ℚ) * h {4} + 0 * h {5} +
      (-1 : ℚ) * h {0, 1} + 0 * h {1, 2} + 0 * h {0, 2} + (1 : ℚ) * h {3, 4} + 0 * h {4, 5} + 0 * h {3, 5} +
      (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + 0 * h {2, 5}
    have s1 := psubmod hh {0, 3} {3, 4} {0, 3, 4} {3} (by decide) (by decide)
    have s2 := psubmod hh {0, 3, 4} {1, 4} {0, 1, 3, 4} {4} (by decide) (by decide)
    have s3 := pmono hh {0, 1} {0, 1, 3, 4} (by decide)
    linarith
  · -- 7: Non-elementary Rep 0 (20 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-2 : ℚ) * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + (-1 : ℚ) * h {5} +
      (1 : ℚ) * h {0, 1} + (1 : ℚ) * h {1, 2} + 0 * h {0, 2} + (-1 : ℚ) * h {3, 4} + (1 : ℚ) * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (-1 : ℚ) * h {2, 5}
    have s1 := pmono hh {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := pmono hh {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s5 := psubmod hh {0, 2, 3, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {2, 3, 4, 5} (by decide) (by decide)
    have s6 := psubmod hh {0, 1} {1, 2} {0, 1, 2} {1} (by decide) (by decide)
    have s7 := psubmod hh {0, 1, 2, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {1, 2, 4, 5} (by decide) (by decide)
    have s8 := psubmod hh {0, 1} {1, 4} {0, 1, 4} {1} (by decide) (by decide)
    have s9 := psubmod hh {0, 1, 2, 5} {1, 2, 4, 5} {0, 1, 2, 4, 5} {1, 2, 5} (by decide) (by decide)
    have s10 := psubmod hh {0, 2, 3, 4} {2, 3, 4, 5} {0, 2, 3, 4, 5} {2, 3, 4} (by decide) (by decide)
    have s11 := psubmod hh {0, 1, 2, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4} {0, 2, 4} (by decide) (by decide)
    have s12 := psubmod hh {1, 2, 5} {2, 3, 5} {1, 2, 3, 5} {2, 5} (by decide) (by decide)
    have s13 := psubmod hh {1, 2, 3, 5} {2, 3, 4, 5} {1, 2, 3, 4, 5} {2, 3, 5} (by decide) (by decide)
    have s14 := psubmod hh {0, 1, 2, 3, 4} {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 2, 3, 4} (by decide) (by decide)
    have s15 := psubmod hh {0, 2, 4} {0, 3, 4} {0, 2, 3, 4} {0, 4} (by decide) (by decide)
    have s16 := psubmod hh {0, 1, 2} {0, 1, 4} {0, 1, 2, 4} {0, 1} (by decide) (by decide)
    have s17 := psubmod hh {2, 3, 4} {3, 4, 5} {2, 3, 4, 5} {3, 4} (by decide) (by decide)
    have s18 := psubmod hh {0, 3} {0, 4} {0, 3, 4} {0} (by decide) (by decide)
    have s19 := psubmod hh {3, 5} {4, 5} {3, 4, 5} {5} (by decide) (by decide)
    have s20 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    linarith
  · -- 8: Non-elementary Rep 1 (19 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-1 : ℚ) * h {1} + 0 * h {2} + (-1 : ℚ) * h {3} + (-1 : ℚ) * h {4} + 0 * h {5} +
      (-1 : ℚ) * h {0, 1} + (1 : ℚ) * h {1, 2} + (1 : ℚ) * h {0, 2} + 0 * h {3, 4} + (1 : ℚ) * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (-1 : ℚ) * h {2, 5}
    have s1 := pmono hh {0, 1, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := pmono hh {0, 1, 2, 3, 4} {0, 1, 2, 3, 4, 5} (by decide)
    have s5 := psubmod hh {0, 2, 3} {1, 2, 3} {0, 1, 2, 3} {2, 3} (by decide) (by decide)
    have s6 := psubmod hh {0, 1, 2, 5} {1, 2, 4, 5} {0, 1, 2, 4, 5} {1, 2, 5} (by decide) (by decide)
    have s7 := psubmod hh {0, 1, 2, 3} {1, 2, 3, 5} {0, 1, 2, 3, 5} {1, 2, 3} (by decide) (by decide)
    have s8 := psubmod hh {1, 2, 5} {2, 3, 5} {1, 2, 3, 5} {2, 5} (by decide) (by decide)
    have s9 := psubmod hh {1, 4} {4, 5} {1, 4, 5} {4} (by decide) (by decide)
    have s10 := psubmod hh {0, 2} {0, 3} {0, 2, 3} {0} (by decide) (by decide)
    have s11 := psubmod hh {0, 1, 2, 5} {0, 1, 3, 5} {0, 1, 2, 3, 5} {0, 1, 5} (by decide) (by decide)
    have s12 := psubmod hh {1, 2, 5} {1, 4, 5} {1, 2, 4, 5} {1, 5} (by decide) (by decide)
    have s13 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 3, 5} (by decide) (by decide)
    have s14 := psubmod hh {1, 2} {1, 5} {1, 2, 5} {1} (by decide) (by decide)
    have s15 := psubmod hh {2, 3} {3, 5} {2, 3, 5} {3} (by decide) (by decide)
    have s16 := psubmod hh {0, 1, 2, 3} {0, 1, 3, 5} {0, 1, 2, 3, 5} {0, 1, 3} (by decide) (by decide)
    have s17 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    have s18 := psubmod hh {0, 1, 3} {0, 1, 5} {0, 1, 3, 5} {0, 1} (by decide) (by decide)
    have s19 := psubmod hh {0, 1, 2, 3, 4} {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 3} (by decide) (by decide)
    linarith
  · -- 9: Non-elementary Rep 2 (19 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-1 : ℚ) * h {1} + 0 * h {2} + 0 * h {3} + 0 * h {4} + (-2 : ℚ) * h {5} +
      (1 : ℚ) * h {0, 1} + 0 * h {1, 2} + (-1 : ℚ) * h {0, 2} + (-1 : ℚ) * h {3, 4} + (1 : ℚ) * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (1 : ℚ) * h {2, 5}
    have s1 := pmono hh {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := pmono hh {0, 1, 2, 3, 4} {0, 1, 2, 3, 4, 5} (by decide)
    have s5 := psubmod hh {0, 1, 3, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4} {1, 3, 4} (by decide) (by decide)
    have s6 := psubmod hh {0, 1} {1, 4} {0, 1, 4} {1} (by decide) (by decide)
    have s7 := psubmod hh {0, 2, 3, 4} {2, 3, 4, 5} {0, 2, 3, 4, 5} {2, 3, 4} (by decide) (by decide)
    have s8 := psubmod hh {1, 3, 4} {2, 3, 4} {1, 2, 3, 4} {3, 4} (by decide) (by decide)
    have s9 := psubmod hh {0, 1, 4} {0, 3, 4} {0, 1, 3, 4} {0, 4} (by decide) (by decide)
    have s10 := psubmod hh {0, 1, 2, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4} {0, 2, 4} (by decide) (by decide)
    have s11 := psubmod hh {0, 1, 2} {0, 2, 4} {0, 1, 2, 4} {0, 2} (by decide) (by decide)
    have s12 := psubmod hh {0, 1, 2, 3, 4} {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 2, 3, 4} (by decide) (by decide)
    have s13 := psubmod hh {2, 4, 5} {3, 4, 5} {2, 3, 4, 5} {4, 5} (by decide) (by decide)
    have s14 := psubmod hh {2, 5} {4, 5} {2, 4, 5} {5} (by decide) (by decide)
    have s15 := psubmod hh {0, 3} {0, 4} {0, 3, 4} {0} (by decide) (by decide)
    have s16 := psubmod hh {3, 5} {4, 5} {3, 4, 5} {5} (by decide) (by decide)
    have s17 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    have s18 := psubmod hh {0, 1, 2, 3, 4} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 4} (by decide) (by decide)
    have s19 := psubmod hh {0, 1, 2, 4} {0, 1, 2, 5} {0, 1, 2, 4, 5} {0, 1, 2} (by decide) (by decide)
    linarith
  · -- 10: Non-elementary Rep 3 (20 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-1 : ℚ) * h {1} + (-1 : ℚ) * h {2} + 0 * h {3} + 0 * h {4} + (-1 : ℚ) * h {5} +
      0 * h {0, 1} + (1 : ℚ) * h {1, 2} + (1 : ℚ) * h {0, 2} + (-1 : ℚ) * h {3, 4} + (1 : ℚ) * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (-1 : ℚ) * h {2, 5}
    have s1 := pmono hh {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := pmono hh {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s5 := psubmod hh {0, 2, 3} {1, 2, 3} {0, 1, 2, 3} {2, 3} (by decide) (by decide)
    have s6 := psubmod hh {0, 2, 3, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {2, 3, 4, 5} (by decide) (by decide)
    have s7 := psubmod hh {0, 1, 2, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {1, 2, 4, 5} (by decide) (by decide)
    have s8 := psubmod hh {0, 1} {1, 4} {0, 1, 4} {1} (by decide) (by decide)
    have s9 := psubmod hh {0, 1, 2, 5} {1, 2, 4, 5} {0, 1, 2, 4, 5} {1, 2, 5} (by decide) (by decide)
    have s10 := psubmod hh {0, 2, 3, 4} {2, 3, 4, 5} {0, 2, 3, 4, 5} {2, 3, 4} (by decide) (by decide)
    have s11 := psubmod hh {1, 2} {2, 3} {1, 2, 3} {2} (by decide) (by decide)
    have s12 := psubmod hh {1, 2, 5} {2, 3, 5} {1, 2, 3, 5} {2, 5} (by decide) (by decide)
    have s13 := psubmod hh {1, 2, 3, 5} {2, 3, 4, 5} {1, 2, 3, 4, 5} {2, 3, 5} (by decide) (by decide)
    have s14 := psubmod hh {0, 1, 2, 3, 4} {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 2, 3, 4} (by decide) (by decide)
    have s15 := psubmod hh {0, 2} {0, 3} {0, 2, 3} {0} (by decide) (by decide)
    have s16 := psubmod hh {0, 1, 2} {0, 1, 4} {0, 1, 2, 4} {0, 1} (by decide) (by decide)
    have s17 := psubmod hh {2, 3, 4} {3, 4, 5} {2, 3, 4, 5} {3, 4} (by decide) (by decide)
    have s18 := psubmod hh {0, 1, 2, 3} {0, 1, 2, 4} {0, 1, 2, 3, 4} {0, 1, 2} (by decide) (by decide)
    have s19 := psubmod hh {3, 5} {4, 5} {3, 4, 5} {5} (by decide) (by decide)
    have s20 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    linarith
  · -- 11: Non-elementary Rep 4 (18 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-1 : ℚ) * h {1} + 0 * h {2} + (-1 : ℚ) * h {3} + (-1 : ℚ) * h {4} + 0 * h {5} +
      (-1 : ℚ) * h {0, 1} + (1 : ℚ) * h {1, 2} + (1 : ℚ) * h {0, 2} + (1 : ℚ) * h {3, 4} + 0 * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (-1 : ℚ) * h {2, 5}
    have s1 := pmono hh {0, 1, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 3, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := psubmod hh {0, 2, 3} {1, 2, 3} {0, 1, 2, 3} {2, 3} (by decide) (by decide)
    have s5 := psubmod hh {0, 1, 2, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {1, 2, 4, 5} (by decide) (by decide)
    have s6 := psubmod hh {0, 1, 2, 5} {1, 2, 4, 5} {0, 1, 2, 4, 5} {1, 2, 5} (by decide) (by decide)
    have s7 := psubmod hh {1, 4} {3, 4} {1, 3, 4} {4} (by decide) (by decide)
    have s8 := psubmod hh {1, 2, 5} {2, 3, 5} {1, 2, 3, 5} {2, 5} (by decide) (by decide)
    have s9 := psubmod hh {0, 2} {0, 3} {0, 2, 3} {0} (by decide) (by decide)
    have s10 := psubmod hh {1, 2} {1, 3} {1, 2, 3} {1} (by decide) (by decide)
    have s11 := psubmod hh {0, 1, 2, 5} {0, 1, 3, 5} {0, 1, 2, 3, 5} {0, 1, 5} (by decide) (by decide)
    have s12 := psubmod hh {1, 2, 3, 5} {1, 3, 4, 5} {1, 2, 3, 4, 5} {1, 3, 5} (by decide) (by decide)
    have s13 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 3, 5} (by decide) (by decide)
    have s14 := psubmod hh {2, 3} {3, 5} {2, 3, 5} {3} (by decide) (by decide)
    have s15 := psubmod hh {0, 1, 2, 3} {0, 1, 3, 5} {0, 1, 2, 3, 5} {0, 1, 3} (by decide) (by decide)
    have s16 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    have s17 := psubmod hh {0, 1, 3} {0, 1, 5} {0, 1, 3, 5} {0, 1} (by decide) (by decide)
    have s18 := psubmod hh {1, 3, 4} {1, 3, 5} {1, 3, 4, 5} {1, 3} (by decide) (by decide)
    linarith
  · -- 12: Non-elementary Rep 5 (19 exact integer Shannon steps)
    change 0 ≤ (-1 : ℚ) * h {0} + (-1 : ℚ) * h {1} + (-1 : ℚ) * h {2} + 0 * h {3} + 0 * h {4} + (-1 : ℚ) * h {5} +
      (1 : ℚ) * h {0, 1} + (1 : ℚ) * h {1, 2} + (-1 : ℚ) * h {0, 2} + (-1 : ℚ) * h {3, 4} + 0 * h {4, 5} +
      (1 : ℚ) * h {3, 5} + (1 : ℚ) * h {0, 3} + (1 : ℚ) * h {1, 4} + (1 : ℚ) * h {2, 5}
    have s1 := pmono hh {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s2 := pmono hh {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} (by decide)
    have s3 := pmono hh {0, 1, 2, 3, 4} {0, 1, 2, 3, 4, 5} (by decide)
    have s4 := psubmod hh {0, 2, 3, 4, 5} {1, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {2, 3, 4, 5} (by decide) (by decide)
    have s5 := psubmod hh {0, 1, 3} {1, 2, 3} {0, 1, 2, 3} {1, 3} (by decide) (by decide)
    have s6 := psubmod hh {0, 1, 2, 3} {1, 2, 3, 5} {0, 1, 2, 3, 5} {1, 2, 3} (by decide) (by decide)
    have s7 := psubmod hh {1, 3, 4} {2, 3, 4} {1, 2, 3, 4} {3, 4} (by decide) (by decide)
    have s8 := psubmod hh {0, 1} {0, 3} {0, 1, 3} {0} (by decide) (by decide)
    have s9 := psubmod hh {0, 1, 2, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4} {0, 2, 4} (by decide) (by decide)
    have s10 := psubmod hh {1, 5} {3, 5} {1, 3, 5} {5} (by decide) (by decide)
    have s11 := psubmod hh {0, 1, 2} {0, 2, 4} {0, 1, 2, 4} {0, 2} (by decide) (by decide)
    have s12 := psubmod hh {1, 2} {2, 5} {1, 2, 5} {2} (by decide) (by decide)
    have s13 := psubmod hh {1, 2, 3, 4} {2, 3, 4, 5} {1, 2, 3, 4, 5} {2, 3, 4} (by decide) (by decide)
    have s14 := psubmod hh {0, 1, 2, 3, 4} {0, 2, 3, 4, 5} {0, 1, 2, 3, 4, 5} {0, 2, 3, 4} (by decide) (by decide)
    have s15 := psubmod hh {1, 2, 5} {1, 3, 5} {1, 2, 3, 5} {1, 5} (by decide) (by decide)
    have s16 := psubmod hh {1, 3} {1, 4} {1, 3, 4} {1} (by decide) (by decide)
    have s17 := psubmod hh {0, 1, 2, 3, 5} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 5} (by decide) (by decide)
    have s18 := psubmod hh {0, 1, 2, 3, 4} {0, 1, 2, 4, 5} {0, 1, 2, 3, 4, 5} {0, 1, 2, 4} (by decide) (by decide)
    have s19 := psubmod hh {0, 1, 2, 4} {0, 1, 2, 5} {0, 1, 2, 4, 5} {0, 1, 2} (by decide) (by decide)
    linarith

/-! ### Automorphism transport to all 105 Prism facets -/

private def autFn (a : Fin 12) : Fin 6 → Fin 6 :=
  let (p0, p1, p2, p3, p4, p5) := prismAuts.getD a.val (0, 1, 2, 3, 4, 5)
  fun i =>
    match i with
    | 0 => ⟨p0 % 6, Nat.mod_lt _ (by omega)⟩
    | 1 => ⟨p1 % 6, Nat.mod_lt _ (by omega)⟩
    | 2 => ⟨p2 % 6, Nat.mod_lt _ (by omega)⟩
    | 3 => ⟨p3 % 6, Nat.mod_lt _ (by omega)⟩
    | 4 => ⟨p4 % 6, Nat.mod_lt _ (by omega)⟩
    | 5 => ⟨p5 % 6, Nat.mod_lt _ (by omega)⟩

private def coordIdx15 (S : Finset (Fin 6)) : Fin 15 :=
  if S = {0} then 0
  else if S = {1} then 1
  else if S = {2} then 2
  else if S = {3} then 3
  else if S = {4} then 4
  else if S = {5} then 5
  else if S = {0, 1} then 6
  else if S = {1, 2} then 7
  else if S = {0, 2} then 8
  else if S = {3, 4} then 9
  else if S = {4, 5} then 10
  else if S = {3, 5} then 11
  else if S = {0, 3} then 12
  else if S = {1, 4} then 13
  else 14

private def coordSet15 : Fin 15 → Finset (Fin 6)
  | 0  => {0}
  | 1  => {1}
  | 2  => {2}
  | 3  => {3}
  | 4  => {4}
  | 5  => {5}
  | 6  => {0, 1}
  | 7  => {1, 2}
  | 8  => {0, 2}
  | 9  => {3, 4}
  | 10 => {4, 5}
  | 11 => {3, 5}
  | 12 => {0, 3}
  | 13 => {1, 4}
  | 14 => {2, 5}

private lemma prismVec_eq_coordSet (h : Finset (Fin 6) → ℚ) (k : Fin 15) :
    prismVec h k = h (coordSet15 k) := by
  fin_cases k <;> rfl

private lemma autFn_inj (a : Fin 12) : Function.Injective (autFn a) := by
  have hall : ∀ a : Fin 12, ∀ x y : Fin 6, autFn a x = autFn a y → x = y := by decide
  exact hall a

private lemma autFn_coord_eq (a : Fin 12) (k : Fin 15) :
    (coordSet15 k).image (autFn a) = coordSet15 (coordIdx15 ((coordSet15 k).image (autFn a))) := by
  have hall : ∀ a : Fin 12, ∀ k : Fin 15,
      (coordSet15 k).image (autFn a) = coordSet15 (coordIdx15 ((coordSet15 k).image (autFn a))) := by
    decide
  exact hall a k

private lemma autFn_coord_bij (a : Fin 12) :
    Function.Bijective (fun k : Fin 15 => coordIdx15 ((coordSet15 k).image (autFn a))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  have hall : ∀ a : Fin 12, ∀ k₁ k₂ : Fin 15,
      coordIdx15 ((coordSet15 k₁).image (autFn a)) = coordIdx15 ((coordSet15 k₂).image (autFn a)) →
      k₁ = k₂ := by decide
  exact hall a

/-- Pullback of a rational polymatroid along an injective map is a rational polymatroid. -/
private lemma pullback_ratPolymatroid {h : Finset (Fin 6) → ℚ}
    (hh : ChordalPairEntropy.IsRatPolymatroid h) {g : Fin 6 → Fin 6} (hg : Function.Injective g) :
    ChordalPairEntropy.IsRatPolymatroid (fun S => h (S.image g)) := by
  refine ⟨by simp [hh.1], fun S T hST => hh.2.1 _ _ (Finset.image_subset_image hST), fun S T => ?_⟩
  dsimp only
  have himg_inter : (S ∩ T).image g = S.image g ∩ T.image g := by
    ext y; simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
    · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, hEq⟩⟩; exact ⟨x1, ⟨hx1, hg hEq ▸ hx2⟩, rfl⟩
  rw [Finset.image_union, himg_inter]
  exact hh.2.2 (S.image g) (T.image g)

private def v15Coord (v : V15) : Fin 15 → Int
  | 0  => v.v0  | 1  => v.v1  | 2  => v.v2  | 3  => v.v3  | 4  => v.v4  | 5  => v.v5
  | 6  => v.e01 | 7  => v.e12 | 8  => v.e02 | 9  => v.e34 | 10 => v.e45 | 11 => v.e35
  | 12 => v.e03 | 13 => v.e14 | 14 => v.e25

private lemma v15Coord_toQ (v : V15) (k : Fin 15) : (v15Coord v k : ℚ) = v.toQ k := by
  fin_cases k <;> rfl

/-- Check that every one of the 105 `facets[j]` matches its `(baseIdx, autIdx)` origin under `autFn`. -/
private def checkFacetOrigin (j : Fin 105) : Bool :=
  let (b, a) := facetOrigins.getD j.val (0, 0)
  decide (b < 13) && decide (a < 12) &&
    if ha : a < 12 then
      (List.finRange 15).all fun k =>
        let k' := coordIdx15 ((coordSet15 k).image (autFn ⟨a, ha⟩))
        v15Coord (facets.getD j.val V15.zero) k' == v15Coord (baseFacets.getD b V15.zero) k
    else false

private lemma checkAllFacetOrigins : (List.finRange 105).all checkFacetOrigin = true := by decide

/-- All 105 facets of `π_Prism(Γ_6)` hold for every rational full polymatroid `h` on `Fin 6`. -/
theorem prism_facets_nonneg {h : Finset (Fin 6) → ℚ}
    (hh : ChordalPairEntropy.IsRatPolymatroid h) (j : Nat) (hj : j < 105) :
    0 ≤ dotQ (facetQ j) (prismVec h) := by
  have hall := checkAllFacetOrigins
  have hchk := List.all_eq_true.mp hall ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
  unfold checkFacetOrigin at hchk
  rcases hpair : facetOrigins.getD j (0, 0) with ⟨b, a⟩
  rw [hpair] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hb, ha⟩, hmatch⟩
  simp only [ha, ↓reduceDIte] at hmatch
  have hcoeff : ∀ k : Fin 15,
      facetQ j (coordIdx15 ((coordSet15 k).image (autFn ⟨a, ha⟩))) =
        (baseFacets.getD b V15.zero).toQ k := by
    intro k
    have hk := beq_iff_eq.mp (List.all_eq_true.mp hmatch k (List.mem_finRange k))
    rw [facetQ, ← v15Coord_toQ, ← v15Coord_toQ, hk]
  let e : Fin 15 ≃ Fin 15 := Equiv.ofBijective _ (autFn_coord_bij ⟨a, ha⟩)
  have hdot : dotQ (facetQ j) (prismVec h) =
      dotQ (baseFacets.getD b V15.zero).toQ (prismVec (fun S => h (S.image (autFn ⟨a, ha⟩)))) := by
    unfold dotQ
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change facetQ j (coordIdx15 ((coordSet15 k).image (autFn ⟨a, ha⟩))) *
        prismVec h (coordIdx15 ((coordSet15 k).image (autFn ⟨a, ha⟩))) =
      (baseFacets.getD b V15.zero).toQ k * prismVec (fun S => h (S.image (autFn ⟨a, ha⟩))) k
    rw [hcoeff k, prismVec_eq_coordSet, prismVec_eq_coordSet, ← autFn_coord_eq ⟨a, ha⟩ k]
  rw [hdot]
  exact baseFacet_nonneg ⟨b, hb⟩ (pullback_ratPolymatroid hh (autFn_inj ⟨a, ha⟩))

/-! ### Realizing all 95 extreme rays in `𝔽₂²` and assembling `realize_prism` -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The 5 subspaces of `𝔽₂²`: `0=⊥`, `1=span(1,0)`, `2=span(0,1)`, `3=span(1,1)`, `4=⊤`. -/
private def planeSub : Nat → Submodule (ZMod 2) (ZMod 2 × ZMod 2)
  | 0 => ⊥
  | 1 => Submodule.span (ZMod 2) {((1 : ZMod 2), (0 : ZMod 2))}
  | 2 => Submodule.span (ZMod 2) {((0 : ZMod 2), (1 : ZMod 2))}
  | 3 => Submodule.span (ZMod 2) {((1 : ZMod 2), (1 : ZMod 2))}
  | _ => ⊤

private lemma planeTop_finrank :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) = 2 := by
  rw [finrank_top, Module.finrank_prod, Module.finrank_self]

private lemma planeSub_finrank (c : Nat) (hc : c < 5) :
    (Module.finrank (ZMod 2) (planeSub c) : ℚ) = (planeDim c : ℚ) := by
  have h1 : Module.finrank (ZMod 2) (planeSub 1) = 1 :=
    finrank_span_singleton (by decide : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0)
  have h2 : Module.finrank (ZMod 2) (planeSub 2) = 1 :=
    finrank_span_singleton (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0)
  have h3 : Module.finrank (ZMod 2) (planeSub 3) = 1 :=
    finrank_span_singleton (by decide : ((1 : ZMod 2), (1 : ZMod 2)) ≠ 0)
  have h4 : Module.finrank (ZMod 2) (planeSub 4) = 2 := planeTop_finrank
  interval_cases c
  · rw [show planeSub 0 = ⊥ from rfl, finrank_bot]; rfl
  · simp [h1, planeDim]
  · simp [h2, planeDim]
  · simp [h3, planeDim]
  · simp [h4, planeDim]

private lemma planeSub_sup_top {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Submodule.span (ZMod 2) {a} ⊔ Submodule.span (ZMod 2) {b} = ⊤ := by
  have hli : LinearIndependent (ZMod 2) ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • a + g 1 • b = 0 := by simpa [Fin.sum_univ_two] using hg
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases (g 0) with h0' | h0' <;> rcases hcases (g 1) with h1' | h1'
    · intro i; fin_cases i <;> assumption
    · rw [h0', h1', zero_smul, one_smul, zero_add] at h0; exact absurd h0 hb
    · rw [h0', h1', zero_smul, one_smul, add_zero] at h0; exact absurd h0 ha
    · rw [h0', h1', one_smul, one_smul] at h0
      have hadd : a + a = 0 := by
        have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
        exact h2 a
      have heq : a = b := calc a = a + (a + b) := by rw [h0, add_zero]
        _ = (a + a) + b := (add_assoc _ _ _).symm
        _ = b := by rw [hadd, zero_add]
      exact absurd heq hab
  refine Submodule.eq_top_of_finrank_eq ?_
  have hspan : Submodule.span (ZMod 2) {a} ⊔ Submodule.span (ZMod 2) {b} =
      Submodule.span (ZMod 2) (Set.range ![a, b]) := by
    rw [← Submodule.span_union]
    congr 1; ext v; simp [or_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_prod, Module.finrank_self]

private lemma planeSub_sup_finrank (c1 c2 : Nat) (h1 : c1 < 5) (h2 : c2 < 5) :
    (Module.finrank (ZMod 2) ↥(planeSub c1 ⊔ planeSub c2) : ℚ) = (planeSupDim c1 c2 : ℚ) := by
  have hsup12 : planeSub 1 ⊔ planeSub 2 = ⊤ :=
    planeSub_sup_top (by decide) (by decide) (by decide)
  have hsup13 : planeSub 1 ⊔ planeSub 3 = ⊤ :=
    planeSub_sup_top (by decide) (by decide) (by decide)
  have hsup23 : planeSub 2 ⊔ planeSub 3 = ⊤ :=
    planeSub_sup_top (by decide) (by decide) (by decide)
  have h0_eq : planeSub 0 = ⊥ := rfl
  have h4_eq : planeSub 4 = ⊤ := rfl
  have h1d := planeSub_finrank 1 (by omega)
  have h2d := planeSub_finrank 2 (by omega)
  have h3d := planeSub_finrank 3 (by omega)
  interval_cases c1 <;> interval_cases c2
  · rw [h0_eq, bot_sup_eq, finrank_bot]; rfl
  · rw [h0_eq, bot_sup_eq]; simpa [planeSupDim] using h1d
  · rw [h0_eq, bot_sup_eq]; simpa [planeSupDim] using h2d
  · rw [h0_eq, bot_sup_eq]; simpa [planeSupDim] using h3d
  · rw [h0_eq, h4_eq, bot_sup_eq, planeTop_finrank]; rfl
  · rw [h0_eq, sup_bot_eq]; simpa [planeSupDim] using h1d
  · rw [sup_idem]; simpa [planeSupDim] using h1d
  · rw [hsup12, planeTop_finrank]; rfl
  · rw [hsup13, planeTop_finrank]; rfl
  · rw [h4_eq, sup_top_eq, planeTop_finrank]; rfl
  · rw [h0_eq, sup_bot_eq]; simpa [planeSupDim] using h2d
  · rw [sup_comm, hsup12, planeTop_finrank]; rfl
  · rw [sup_idem]; simpa [planeSupDim] using h2d
  · rw [hsup23, planeTop_finrank]; rfl
  · rw [h4_eq, sup_top_eq, planeTop_finrank]; rfl
  · rw [h0_eq, sup_bot_eq]; simpa [planeSupDim] using h3d
  · rw [sup_comm, hsup13, planeTop_finrank]; rfl
  · rw [sup_comm, hsup23, planeTop_finrank]; rfl
  · rw [sup_idem]; simpa [planeSupDim] using h3d
  · rw [h4_eq, sup_top_eq, planeTop_finrank]; rfl
  · rw [h4_eq, top_sup_eq, planeTop_finrank]; rfl
  · rw [h4_eq, top_sup_eq, planeTop_finrank]; rfl
  · rw [h4_eq, top_sup_eq, planeTop_finrank]; rfl
  · rw [h4_eq, top_sup_eq, planeTop_finrank]; rfl
  · rw [h4_eq, top_sup_eq, planeTop_finrank]; rfl

private def codeAt (tup : Nat × Nat × Nat × Nat × Nat × Nat) (v : Fin 6) : Nat :=
  let (c0, c1, c2, c3, c4, c5) := tup
  match v with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5

private lemma finalPlaneCodes_lt5 :
    finalPlaneCodes.all (fun t =>
      decide (t.1 < 5) && decide (t.2.1 < 5) && decide (t.2.2.1 < 5) &&
      decide (t.2.2.2.1 < 5) && decide (t.2.2.2.2.1 < 5) && decide (t.2.2.2.2.2 < 5)) = true := by
  decide

private lemma codeAt_lt5 (i : Fin finalPlaneCodes.length) (v : Fin 6) :
    codeAt (finalPlaneCodes.get i) v < 5 := by
  have h := List.all_eq_true.mp finalPlaneCodes_lt5 (finalPlaneCodes.get i) (List.get_mem _ _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  fin_cases v <;> simpa [codeAt]

private lemma clear_denoms_fin {ι : Type*} [Fintype ι] (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i) :
    ∃ N : Nat, 0 < N ∧ ∀ i : ι, ∃ k : Nat, (k : ℚ) = (N : ℚ) * f i := by
  let N : Nat := ∏ i : ι, (f i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (f i).den_pos
  refine ⟨N, hN, fun i => ?_⟩
  have hdvd : (f i).den ∣ N := Finset.dvd_prod_of_mem (fun x => (f x).den) (Finset.mem_univ i)
  rcases hdvd with ⟨q, hq⟩
  have hnum_nn : 0 ≤ (f i).num := Rat.num_nonneg.mpr (hf i)
  refine ⟨q * (f i).num.toNat, ?_⟩
  have hcast : ((f i).num.toNat : ℚ) = ((f i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  have hmul : (N : ℚ) * f i = (q : ℚ) * (f i * ((f i).den : ℚ)) := by
    rw [hq]; push_cast; ring
  rw [hmul, Rat.mul_den_eq_num]; push_cast; rw [hcast]

private lemma finrank_pi_univ {ι : Type} [Fintype ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod 2) (M i)]
    [∀ i, FiniteDimensional (ZMod 2) (M i)]
    (S : ∀ i, Submodule (ZMod 2) (M i)) :
    Module.finrank (ZMod 2) ↥(Submodule.pi Set.univ S) =
      ∑ i : ι, Module.finrank (ZMod 2) (S i) := by
  let e : ↥(Submodule.pi Set.univ S) ≃ₗ[ZMod 2] (∀ i : ι, S i) :=
    { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma sup_pi_univ {ι : Type} {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod 2) (M i)]
    (S T : ∀ i, Submodule (ZMod 2) (M i)) :
    Submodule.pi Set.univ S ⊔ Submodule.pi Set.univ T =
      Submodule.pi Set.univ (fun i => S i ⊔ T i) := by
  ext f
  simp only [Submodule.mem_sup, Submodule.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i; exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hf; choose a ha b hb hab using hf; exact ⟨a, ha, b, hb, funext hab⟩

/-- **Main Prism Realization Theorem:** Every rational full polymatroid `h` on `Fin 6` admits a
binary subspace realization on `PrismGraph`. -/
theorem realize_prism {h : Finset (Fin 6) → ℚ}
    (hh : ChordalPairEntropy.IsRatPolymatroid h) :
    Nonempty (ChordalPairEntropy.BinRealization PrismGraph Finset.univ h) := by
  classical
  have hcone : InRatCone15 finalRays (prismVec h) :=
    prism_cone_decomp (fun j hj => prism_facets_nonneg hh j hj)
  rcases hcone with ⟨c, hc_nn, hsum⟩
  have hlen : finalRays.length = finalPlaneCodes.length := List.length_map _
  let eIdx : Fin finalPlaneCodes.length ≃ Fin finalRays.length := finCongr hlen.symm
  let c' : Fin finalPlaneCodes.length → ℚ := fun i => c (eIdx i)
  obtain ⟨N, hN, hclear⟩ := clear_denoms_fin c' (fun i => hc_nn (eIdx i))
  choose k hk using hclear
  let V := ∀ i : Fin finalPlaneCodes.length, Fin (k i) → ZMod 2 × ZMod 2
  let blockSub (v : Fin 6) (i : Fin finalPlaneCodes.length) :
      Submodule (ZMod 2) (Fin (k i) → ZMod 2 × ZMod 2) :=
    Submodule.pi Set.univ (fun _ => planeSub (codeAt (finalPlaneCodes.get i) v))
  let L : Fin 6 → Submodule (ZMod 2) V :=
    fun v => Submodule.pi Set.univ (fun i => blockSub v i)
  have hcoord_sum : ∀ coord : Fin 15,
      (N : ℚ) * prismVec h coord =
        ∑ i : Fin finalPlaneCodes.length,
          (k i : ℚ) * (planeRay (finalPlaneCodes.get i)).toQ coord := by
    intro coord
    have hval := congrFun hsum coord
    rw [Finset.sum_apply] at hval
    rw [hval, ← eIdx.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hk i]
    congr 2
    have hget : finalRays.get (eIdx i) = planeRay (finalPlaneCodes.get i) := by
      simp [finalRays, eIdx]; rfl
    rw [hget]
  refine ⟨ChordalPairEntropy.BinRealization.ofSpace N hN L ?_ ?_⟩
  · -- Singletons
    intro v _
    change (Module.finrank (ZMod 2) ↥(Submodule.pi Set.univ fun i => blockSub v i) : ℚ) =
      (N : ℚ) * h {v}
    rw [finrank_pi_univ]
    have hblock : ∀ i : Fin finalPlaneCodes.length,
        (Module.finrank (ZMod 2) (blockSub v i) : ℚ) =
          (k i : ℚ) * (planeDim (codeAt (finalPlaneCodes.get i) v) : ℚ) := by
      intro i
      dsimp only [blockSub]
      rw [finrank_pi_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      push_cast
      rw [planeSub_finrank _ (codeAt_lt5 i v)]
    push_cast
    simp_rw [hblock]
    match v with
    | 0 => rw [show h {0} = prismVec h 0 from rfl, hcoord_sum 0]; rfl
    | 1 => rw [show h {1} = prismVec h 1 from rfl, hcoord_sum 1]; rfl
    | 2 => rw [show h {2} = prismVec h 2 from rfl, hcoord_sum 2]; rfl
    | 3 => rw [show h {3} = prismVec h 3 from rfl, hcoord_sum 3]; rfl
    | 4 => rw [show h {4} = prismVec h 4 from rfl, hcoord_sum 4]; rfl
    | 5 => rw [show h {5} = prismVec h 5 from rfl, hcoord_sum 5]; rfl
  · -- Edges of `PrismGraph`
    intro u _ v _ hadj
    change (Module.finrank (ZMod 2) ↥(Submodule.pi Set.univ (fun i => blockSub u i) ⊔
      Submodule.pi Set.univ (fun i => blockSub v i)) : ℚ) = (N : ℚ) * h {u, v}
    rw [sup_pi_univ, finrank_pi_univ]
    have hblock : ∀ i : Fin finalPlaneCodes.length,
        (Module.finrank (ZMod 2) ↥(blockSub u i ⊔ blockSub v i) : ℚ) =
          (k i : ℚ) * (planeSupDim (codeAt (finalPlaneCodes.get i) u)
            (codeAt (finalPlaneCodes.get i) v) : ℚ) := by
      intro i
      dsimp only [blockSub]
      rw [sup_pi_univ, finrank_pi_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      push_cast
      rw [planeSub_sup_finrank _ _ (codeAt_lt5 i u) (codeAt_lt5 i v)]
    push_cast
    simp_rw [hblock]
    have hsup_comm : ∀ a b : Nat, planeSupDim a b = planeSupDim b a := by
      intro a b; unfold planeSupDim; split_ifs <;> simp_all
    match u, v with
    | 0, 1 => rw [show h {0, 1} = prismVec h 6 from rfl, hcoord_sum 6]; rfl
    | 1, 0 =>
        rw [show h {1, 0} = prismVec h 6 from by rw [Finset.pair_comm]; rfl, hcoord_sum 6]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 1, 2 => rw [show h {1, 2} = prismVec h 7 from rfl, hcoord_sum 7]; rfl
    | 2, 1 =>
        rw [show h {2, 1} = prismVec h 7 from by rw [Finset.pair_comm]; rfl, hcoord_sum 7]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 0, 2 => rw [show h {0, 2} = prismVec h 8 from rfl, hcoord_sum 8]; rfl
    | 2, 0 =>
        rw [show h {2, 0} = prismVec h 8 from by rw [Finset.pair_comm]; rfl, hcoord_sum 8]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 3, 4 => rw [show h {3, 4} = prismVec h 9 from rfl, hcoord_sum 9]; rfl
    | 4, 3 =>
        rw [show h {4, 3} = prismVec h 9 from by rw [Finset.pair_comm]; rfl, hcoord_sum 9]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 4, 5 => rw [show h {4, 5} = prismVec h 10 from rfl, hcoord_sum 10]; rfl
    | 5, 4 =>
        rw [show h {5, 4} = prismVec h 10 from by rw [Finset.pair_comm]; rfl, hcoord_sum 10]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 3, 5 => rw [show h {3, 5} = prismVec h 11 from rfl, hcoord_sum 11]; rfl
    | 5, 3 =>
        rw [show h {5, 3} = prismVec h 11 from by rw [Finset.pair_comm]; rfl, hcoord_sum 11]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 0, 3 => rw [show h {0, 3} = prismVec h 12 from rfl, hcoord_sum 12]; rfl
    | 3, 0 =>
        rw [show h {3, 0} = prismVec h 12 from by rw [Finset.pair_comm]; rfl, hcoord_sum 12]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 1, 4 => rw [show h {1, 4} = prismVec h 13 from rfl, hcoord_sum 13]; rfl
    | 4, 1 =>
        rw [show h {4, 1} = prismVec h 13 from by rw [Finset.pair_comm]; rfl, hcoord_sum 13]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 2, 5 => rw [show h {2, 5} = prismVec h 14 from rfl, hcoord_sum 14]; rfl
    | 5, 2 =>
        rw [show h {5, 2} = prismVec h 14 from by rw [Finset.pair_comm]; rfl, hcoord_sum 14]
        refine Finset.sum_congr rfl fun i _ => by rw [hsup_comm]; rfl
    | 0, 0 | 0, 4 | 0, 5 | 1, 1 | 1, 3 | 1, 5 | 2, 2 | 2, 3 | 2, 4
    | 3, 1 | 3, 2 | 3, 3 | 4, 0 | 4, 2 | 4, 4 | 5, 0 | 5, 1 | 5, 5 =>
        exact absurd hadj (by simp [PrismGraph, PrismAdj])

end GraphMinorPairEntropy
