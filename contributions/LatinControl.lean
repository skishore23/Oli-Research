-- This file is appended to the isolated Q13 proof, inside GraphTheory.ES1.

-- The old conclusion accepts an extension that copies the first row.
theorem repeatedRow :
    let g : Unit ↪ Bool := ⟨fun _ ↦ false, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let f : Unit → Bool → Bool := fun _ ↦ id
    let bad : Bool → Bool → Bool := fun _ ↦ id
    (bad ∘ g = f ∧ IsLatin f) ∧ ¬ IsLatin bad := by
  intro g f bad
  refine ⟨⟨rfl, fun _ ↦ injective_id, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (h.2 false (a₁ := false) (a₂ := true) rfl)

theorem originalConclusion [Finite α] (g : β ↪ α) (f : β → α → α) (hf : IsLatin f) :
    ∃ f', f' ∘ g = f ∧ IsLatin f := by
  obtain ⟨sq, hsq, _⟩ := q13 g f hf
  exact ⟨sq, hsq, hf⟩
