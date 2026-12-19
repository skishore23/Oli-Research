import Publication.ChordalPairEntropy.Spec
import Publication.ChordalPairEntropy.EntropyCore
import Publication.ChordalPairEntropy.ChordalDecomp

namespace ChordalPairEntropy

/-- Full classification of chordal pairwise-entropy scenarios (Fritz–Chaves §8, Question 3). -/
theorem result : ChordalPairEntropy.statement := by
  intro n G hchord
  constructor
  · intro hall
    exact ⟨fun hK5 => not_eq_of_hasInducedK5 hK5 hall,
           fun hH6 => not_eq_of_hasInducedH6 hH6 hall⟩
  · rintro ⟨hK5, hH6⟩ f
    exact ⟨pairPolymatroid_sub_pairEntropyClosure hchord hK5 hH6 f,
           pairEntropyClosure_sub_pairPolymatroid G f⟩

end ChordalPairEntropy
