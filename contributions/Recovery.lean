import LeanInfoTheory.Shannon.SemanticBridge.FiniteFamily
import Mathlib.Probability.Distributions.Uniform

open LeanInfoTheory.Shannon

namespace DeviceExample

theorem recover_iff {ι Ω A : Type} [DecidableEq ι] [Fintype A]
    (p : PMF Ω) (X : ι → Ω → A) (i : ι) (s : Finset ι) :
    familyEntropyOf p X (insert i s) = familyEntropyOf p X s ↔
      ∃ f : (s → A) → A, ∀ w ∈ p.support, X i w = f (fun j => X j w) := by
  rw [← Finset.singleton_union, familyEntropyOf_union, familyEntropyOf_eq_entropyOf,
    jointEntropyOf_eq_entropyOf_iff_exists_function]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun y => g y ⟨i, by simp⟩, fun w hw => congrFun (hg w hw) ⟨i, by simp⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun y _ => f y, fun w hw => ?_⟩
    funext j
    rw [Finset.mem_singleton.mp j.property]
    exact hf w hw

-- Device false reads the first bit, device true the second.
def readBit (i : Bool) (w : Bool × Bool) := if i then w.2 else w.1

noncomputable def copied := (PMF.uniformOfFintype Bool).map fun b => (b, b)

theorem copy_recovers :
    familyEntropyOf copied readBit {true, false} = familyEntropyOf copied readBit {false} := by
  apply (recover_iff copied readBit true {false}).2
  refine ⟨fun y => y ⟨false, by simp⟩, fun w hw => ?_⟩
  rw [copied, PMF.mem_support_map_iff] at hw
  obtain ⟨b, _, rfl⟩ := hw
  rfl

theorem independent_fails :
    let p := PMF.uniformOfFintype (Bool × Bool)
    familyEntropyOf p readBit {true, false} ≠ familyEntropyOf p readBit {false} := by
  intro p h
  obtain ⟨f, hf⟩ := (recover_iff p readBit true {false}).1 h
  have a := hf (false, false) (PMF.mem_support_uniformOfFintype _)
  have b := hf (false, true) (PMF.mem_support_uniformOfFintype _)
  have eq : false = true := a.trans ((congrArg f (by
    funext j
    rw [Finset.mem_singleton.mp j.property]
    rfl)).trans b.symm)
  contradiction

end DeviceExample

#print axioms DeviceExample.recover_iff
#print axioms DeviceExample.copy_recovers
#print axioms DeviceExample.independent_fails
