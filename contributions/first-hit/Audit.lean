import Proof

namespace FirstHit

theorem meetsTarget : statement := result

theorem emptyGround : covers (∅ : Finset ℕ) [] ∧ total (∅ : Finset ℕ) [] = 0 := by
  unfold covers
  decide +kernel

theorem orderThree :
    covers {0, 1, 2} [0, 1, 2] ∧ total {0, 1, 2} [0, 1, 2] = 11 := by
  unfold covers
  decide +kernel

theorem duplicate :
    covers {0, 1, 2} [0, 0, 1, 2] ∧ total {0, 1, 2} [0, 0, 1, 2] = 14 := by
  unfold covers
  decide +kernel

theorem irrelevant :
    covers {0, 1, 2} [3, 0, 1, 2] ∧ total {0, 1, 2} [3, 0, 1, 2] = 18 := by
  unfold covers
  decide +kernel

theorem missing :
    ¬ covers {0, 1, 2} [0] ∧ total {0, 1, 2} [0] + 3 < 2 * (family {0, 1, 2}).card := by
  unfold covers
  decide +kernel

end FirstHit
