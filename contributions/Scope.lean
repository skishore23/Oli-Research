import EconCSLib.GameTheory.CoalitionalGame.ShapleyValue

open CoalitionalGame

def Characterization (N : Type*) [DecidableEq N] [Fintype N] : Prop :=
  ∀ φ : CoalitionalGame N ℝ → N → ℝ,
    (SatisfiesEfficiency φ ∧ SatisfiesSymmetry φ ∧ SatisfiesNullPlayer φ ∧
      SatisfiesAdditivity φ) ↔ φ = shapleyValue
