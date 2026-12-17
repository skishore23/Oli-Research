import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Publication.AlonJaegerTarsiUniform.Spec

/-!
# Pure-Kernel Proof of ADR-AJT-001 Cycle 05 General Equality Rigidity (`n < 6 * 2^(p - 4) - 1` and `3n < 2^p`)

This file proves, with zero `sorry`, `admit`, or `native_decide`, that for every prime `p ≥ 5`,
every dimension `n < 6 * 2^(p - 4) - 1`, and every invertible matrix `M ∈ GL_n(ZMod p)`:
1. The degree-`2n` leading part `(∏ Xᵢ)(∏ (MX)ᵢ)` is nonzero modulo `(X₁ᵖ, ..., Xₙᵖ)`.
2. Consequently `twoBasisProd M ≠ 0` in the group algebra `ZMod p[Fin n → ZMod p]`.
3. Consequently `SatisfiesInhomAJT M` holds for all forbidden vectors `c, d : Fin n → ZMod p`.

It also proves `3 * n < 2 ^ p` as an immediate corollary and instantiates concrete
bounds at `p = 5` (`n ≤ 10`, purely algebraic), `p = 7` (`n ≤ 46`), `p = 11` (`n ≤ 766`),
and `p = 79` (`n < 6 * 2^75 - 1`).
-/

namespace AlonJaegerTarsiUniform

open scoped BigOperators
open MvPolynomial

lemma mcoeff_add {p n : ℕ} (α : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) (ZMod p)) :
    (f + g).coeff α = f.coeff α + g.coeff α := by
  simp [AddMonoidAlgebra.coeff_add]

lemma mcoeff_zero {p n : ℕ} (α : Fin n →₀ ℕ) :
    (0 : MvPolynomial (Fin n) (ZMod p)).coeff α = 0 := by
  simp

lemma mvCharP {p n : ℕ} [Fact (Nat.Prime p)] : CharP (MvPolynomial (Fin n) (ZMod p)) p :=
  charP_of_injective_ringHom (MvPolynomial.C_injective (Fin n) (ZMod p)) p

/-! ## Section 1: Monomial degree, homogeneous parts, and truncation modulo `(Xᵢᵖ)` -/

section TruncAndHomog

variable {p n : ℕ}

/-- Total degree of a monomial exponent vector on `Fin n`. -/
def mdeg (α : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, α i

lemma mdeg_zero : mdeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [mdeg]

lemma mdeg_add (α β : Fin n →₀ ℕ) : mdeg (α + β) = mdeg α + mdeg β := by
  simp [mdeg, Finset.sum_add_distrib]

lemma mdeg_single (i : Fin n) (k : ℕ) : mdeg (Finsupp.single i k) = k := by
  simp [mdeg, Finsupp.single_apply]

/-- Truncation projection keeping only monomials with all exponents `< p`. -/
noncomputable def trunc (p : ℕ) {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ α ∈ f.support.filter (fun α => ∀ i, α i < p), monomial α ((f).coeff α)

lemma coeff_trunc (f : MvPolynomial (Fin n) (ZMod p)) (α : Fin n →₀ ℕ) :
    ((trunc p f)).coeff α = if ∀ i, α i < p then (f).coeff α else 0 := by
  classical
  unfold trunc
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hα : ∀ i, α i < p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hα)]
    by_cases hmem : α ∈ f.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro b _ hba; simp [hba]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, hα⟩))
    · have hc0 : (f).coeff α = 0 := by
        simpa [mem_support_iff] using hmem
      rw [hc0]
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with hba
      · subst hba; exact hc0
      · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hα)]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    split_ifs with hba
    · subst hba; exact False.elim (hα hb')
    · rfl

lemma trunc_support_lt {f : MvPolynomial (Fin n) (ZMod p)} {α : Fin n →₀ ℕ}
    (hα : α ∈ (trunc p f).support) (i : Fin n) : α i < p := by
  rw [mem_support_iff, coeff_trunc] at hα
  by_contra h
  have hnot : ¬ ∀ j, α j < p := fun hall => h (hall i)
  simp [hnot] at hα

lemma trunc_eq_self_iff {f : MvPolynomial (Fin n) (ZMod p)} :
    trunc p f = f ↔ ∀ α ∈ f.support, ∀ i, α i < p := by
  constructor
  · intro h α hα i
    rw [← h] at hα
    exact trunc_support_lt hα i
  · intro h
    ext α
    rw [coeff_trunc]
    split_ifs with hlt
    · rfl
    · symm
      by_contra hc
      exact hlt (h α (mem_support_iff.mpr hc))

lemma trunc_idem (f : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (trunc p f) = trunc p f :=
  trunc_eq_self_iff.mpr (fun _ hα i => trunc_support_lt hα i)

lemma trunc_zero : trunc p (0 : MvPolynomial (Fin n) (ZMod p)) = 0 := by
  ext α
  rw [coeff_trunc, mcoeff_zero]
  split_ifs <;> rfl

lemma trunc_add (f g : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (f + g) = trunc p f + trunc p g := by
  ext α
  simp only [mcoeff_add, coeff_trunc]
  split_ifs <;> simp

lemma trunc_sub (f g : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (f - g) = trunc p f - trunc p g := by
  ext α
  simp only [coeff_sub, coeff_trunc]
  split_ifs <;> simp

lemma trunc_C_mul (c : ZMod p) (f : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (C c * f) = C c * trunc p f := by
  ext α
  simp only [coeff_C_mul, coeff_trunc]
  split_ifs <;> simp

lemma trunc_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod p)) :
    trunc p (∑ i ∈ s, f i) = ∑ i ∈ s, trunc p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trunc_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, trunc_add, ih]

lemma trunc_mul_eq_zero_of_right (a x : MvPolynomial (Fin n) (ZMod p)) (hx : trunc p x = 0) :
    trunc p (a * x) = 0 := by
  ext α
  rw [coeff_trunc, mcoeff_zero]
  split_ifs with hα
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    have hlt2 : ∀ i, uv.2 i < p := by
      intro i
      have h1 : (uv.1 + uv.2) i = α i := congrArg (fun f => f i) huv
      have h2 := hα i
      rw [← h1, Finsupp.add_apply] at h2
      omega
    have hx2 : (x).coeff uv.2 = 0 := by
      have h := congrArg (fun g => g.coeff (uv.2)) hx
      simpa [coeff_trunc, hlt2] using h
    simp [hx2]
  · rfl

lemma trunc_mul_eq_zero_of_left (a x : MvPolynomial (Fin n) (ZMod p)) (ha : trunc p a = 0) :
    trunc p (a * x) = 0 := by
  rw [mul_comm]
  exact trunc_mul_eq_zero_of_right x a ha

lemma trunc_mul_left (f g : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (trunc p f * g) = trunc p (f * g) := by
  have h0 : trunc p (f - trunc p f) = 0 := by
    rw [trunc_sub, trunc_idem, sub_self]
  have h1 := trunc_mul_eq_zero_of_left (f - trunc p f) g h0
  rw [sub_mul, trunc_sub, sub_eq_zero] at h1
  exact h1.symm

lemma trunc_mul_right (f g : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (f * trunc p g) = trunc p (f * g) := by
  rw [mul_comm, trunc_mul_left, mul_comm]

/-- The truncation ideal generated by `Xᵢᵖ` for `i : Fin n`. -/
noncomputable def truncIdeal (p n : ℕ) : Ideal (MvPolynomial (Fin n) (ZMod p)) :=
  Ideal.span (Set.range fun i : Fin n => (X i : MvPolynomial (Fin n) (ZMod p)) ^ p)

lemma trunc_X_pow (i : Fin n) :
    trunc p ((X i : MvPolynomial (Fin n) (ZMod p)) ^ p) = 0 := by
  ext α
  rw [coeff_trunc, mcoeff_zero, X_pow_eq_monomial, coeff_monomial]
  split_ifs with hα heq
  · exfalso
    have hi := hα i
    rw [← heq, Finsupp.single_eq_same] at hi
    omega
  · rfl
  · rfl

lemma mem_truncIdeal_iff_trunc_eq_zero {f : MvPolynomial (Fin n) (ZMod p)} :
    f ∈ truncIdeal p n ↔ trunc p f = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      exact trunc_X_pow i
    · exact trunc_zero
    · intro x y _ _ hx hy
      rw [trunc_add, hx, hy, add_zero]
    · intro a x _ hx
      exact trunc_mul_eq_zero_of_right a x hx
  · intro hf
    rw [f.as_sum]
    apply Ideal.sum_mem
    intro α hα
    have hnot : ¬ ∀ i, α i < p := by
      intro hall
      have h0 := congrArg (fun g => g.coeff (α)) hf
      rw [coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hall), mcoeff_zero] at h0
      exact (mem_support_iff.mp hα) h0
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hsplit : α = (α - Finsupp.single i p) + Finsupp.single i p := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hji]
    have hmon : monomial α ((f).coeff α) =
        monomial (α - Finsupp.single i p) ((f).coeff α) *
          (X i : MvPolynomial (Fin n) (ZMod p)) ^ p := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hsplit]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Homogeneous degree-`d` part of a polynomial. -/
noncomputable def homogPart (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ α ∈ f.support.filter (fun α => mdeg α = d), monomial α ((f).coeff α)

lemma coeff_homogPart (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) (α : Fin n →₀ ℕ) :
    ((homogPart d f)).coeff α = if mdeg α = d then (f).coeff α else 0 := by
  classical
  unfold homogPart
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hα : mdeg α = d
  · simp only [hα, ↓reduceIte]
    by_cases hmem : α ∈ f.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro b _ hba; simp [hba]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, hα⟩))
    · have hc0 : (f).coeff α = 0 := by
        simpa [mem_support_iff] using hmem
      rw [hc0]
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with hba
      · subst hba; exact hc0
      · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hα)]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    split_ifs with hba
    · subst hba; exact False.elim (hα hb')
    · rfl

lemma trunc_homogPart (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (homogPart d f) = homogPart d (trunc p f) := by
  ext α
  simp only [coeff_trunc, coeff_homogPart]
  split_ifs <;> rfl

/-- Predicate: every monomial in the support has total degree `d`. -/
def IsHomog (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ α ∈ f.support, mdeg α = d

/-- Predicate: every monomial in the support has total degree `≥ d`. -/
def MinDegGe (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ α ∈ f.support, d ≤ mdeg α

/-- Predicate: every monomial in the support has total degree `≤ d`. -/
def MaxDegLe (d : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ α ∈ f.support, mdeg α ≤ d

lemma isHomog_zero (d : ℕ) : IsHomog d (0 : MvPolynomial (Fin n) (ZMod p)) := by
  intro α hα; simp at hα

lemma isHomog_C (c : ZMod p) : IsHomog 0 (C c : MvPolynomial (Fin n) (ZMod p)) := by
  intro α hα
  rw [mem_support_iff, coeff_C] at hα
  split_ifs at hα with h
  · rw [← h, mdeg_zero]
  · exact False.elim (hα rfl)

lemma isHomog_X (i : Fin n) : IsHomog 1 (X i : MvPolynomial (Fin n) (ZMod p)) := by
  intro α hα
  rw [mem_support_iff, coeff_X] at hα
  split_ifs at hα with h
  · rw [← h, mdeg_single]
  · exact False.elim (hα rfl)

lemma isHomog_add {d : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : IsHomog d f) (hg : IsHomog d g) : IsHomog d (f + g) := by
  intro α hα
  rcases Finset.mem_union.mp (support_add hα) with h | h
  · exact hf α h
  · exact hg α h

lemma isHomog_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod p))
    (hf : ∀ i ∈ s, IsHomog d (f i)) : IsHomog d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomog_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHomog_mul {d₁ d₂ : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : IsHomog d₁ f) (hg : IsHomog d₂ g) : IsHomog (d₁ + d₂) (f * g) := by
  intro α hα
  rw [mem_support_iff, coeff_mul] at hα
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [Finset.mem_antidiagonal] at huv
  have hu : uv.1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hv : uv.2 ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← huv, mdeg_add, hf uv.1 hu, hg uv.2 hv]

lemma isHomog_C_mul {d : ℕ} (c : ZMod p) {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : IsHomog d f) : IsHomog d (C c * f) := by
  simpa using isHomog_mul (isHomog_C c) hf

lemma isHomog_trunc {d : ℕ} {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : IsHomog d f) : IsHomog d (trunc p f) := by
  intro α hα
  rw [mem_support_iff, coeff_trunc] at hα
  split_ifs at hα with hlt
  · exact hf α (mem_support_iff.mpr hα)
  · exact False.elim (hα rfl)

lemma isHomog_prod_one {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod p))
    (hf : ∀ i ∈ s, IsHomog 1 (f i)) : IsHomog s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isHomog_C (1 : ZMod p) : IsHomog 0 (C (1 : ZMod p)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact isHomog_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma minDegGe_mul {d₁ d₂ : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : MinDegGe d₁ f) (hg : MinDegGe d₂ g) : MinDegGe (d₁ + d₂) (f * g) := by
  intro α hα
  rw [mem_support_iff, coeff_mul] at hα
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [Finset.mem_antidiagonal] at huv
  have hu := hf uv.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hv := hg uv.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← huv, mdeg_add]
  omega

lemma homogPart_mul_of_minDegGe {d₁ d₂ : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : MinDegGe d₁ f) (hg : MinDegGe d₂ g) :
    homogPart (d₁ + d₂) (f * g) = homogPart d₁ f * homogPart d₂ g := by
  ext α
  rw [coeff_homogPart, coeff_mul, coeff_mul]
  by_cases hα : mdeg α = d₁ + d₂
  · simp only [hα, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_homogPart, coeff_homogPart]
    by_cases h1 : (f).coeff uv.1 = 0
    · simp [h1]
    · by_cases h2 : (g).coeff uv.2 = 0
      · simp [h2]
      · have hd1 := hf uv.1 (mem_support_iff.mpr h1)
        have hd2 := hg uv.2 (mem_support_iff.mpr h2)
        have hsum : mdeg uv.1 + mdeg uv.2 = d₁ + d₂ := by
          rw [← mdeg_add, huv, hα]
        have heq1 : mdeg uv.1 = d₁ := by omega
        have heq2 : mdeg uv.2 = d₂ := by omega
        simp [heq1, heq2]
  · simp only [hα, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_homogPart, coeff_homogPart]
    split_ifs with h1 h2
    · exfalso
      apply hα
      rw [← huv, mdeg_add, h1, h2]
    · simp
    · simp
    · simp

lemma maxDegLe_mul {d₁ d₂ : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : MaxDegLe d₁ f) (hg : MaxDegLe d₂ g) : MaxDegLe (d₁ + d₂) (f * g) := by
  intro α hα
  rw [mem_support_iff, coeff_mul] at hα
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [Finset.mem_antidiagonal] at huv
  have hu := hf uv.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hv := hg uv.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← huv, mdeg_add]
  omega

lemma homogPart_mul_of_maxDegLe {d₁ d₂ : ℕ} {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : MaxDegLe d₁ f) (hg : MaxDegLe d₂ g) :
    homogPart (d₁ + d₂) (f * g) = homogPart d₁ f * homogPart d₂ g := by
  ext α
  rw [coeff_homogPart, coeff_mul, coeff_mul]
  by_cases hα : mdeg α = d₁ + d₂
  · simp only [hα, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_homogPart, coeff_homogPart]
    by_cases h1 : (f).coeff uv.1 = 0
    · simp [h1]
    · by_cases h2 : (g).coeff uv.2 = 0
      · simp [h2]
      · have hd1 := hf uv.1 (mem_support_iff.mpr h1)
        have hd2 := hg uv.2 (mem_support_iff.mpr h2)
        have hsum : mdeg uv.1 + mdeg uv.2 = d₁ + d₂ := by
          rw [← mdeg_add, huv, hα]
        have heq1 : mdeg uv.1 = d₁ := by omega
        have heq2 : mdeg uv.2 = d₂ := by omega
        simp [heq1, heq2]
  · simp only [hα, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_homogPart, coeff_homogPart]
    split_ifs with h1 h2
    · exfalso
      apply hα
      rw [← huv, mdeg_add, h1, h2]
    · simp
    · simp
    · simp

end TruncAndHomog

/-! ## Section 2: Linear substitution, partial derivatives, and directional derivatives -/

section LinearAndDeriv

variable {p n : ℕ}

/-- Linear form `∑ j, v j * X j`. -/
noncomputable def linForm (v : Fin n → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ j : Fin n, C (v j) * X j

lemma isHomog_linForm (v : Fin n → ZMod p) : IsHomog 1 (linForm v) := by
  apply isHomog_sum
  intro j _
  exact isHomog_C_mul (v j) (isHomog_X j)

/-- Algebra endomorphism substituting `X r ↦ ∑ j, M r j * X j`. -/
noncomputable def linSubst (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.aeval (fun r => linForm (M r))

lemma linSubst_X (M : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n) :
    linSubst M (X r) = linForm (M r) := by
  simp [linSubst]

lemma linSubst_C (M : Matrix (Fin n) (Fin n) (ZMod p)) (c : ZMod p) :
    linSubst M (C c) = C c := by
  simp [linSubst]

lemma linSubst_comp (B M : Matrix (Fin n) (Fin n) (ZMod p)) :
    (linSubst B).comp (linSubst M) = linSubst (M * B) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [AlgHom.comp_apply, linSubst_X, linForm, map_sum, map_mul, linSubst_C]
  trans ∑ j : Fin n, ∑ k : Fin n, C (M r j * B j k) * X k
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← map_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_mul, ← map_sum]
    rfl

lemma linSubst_one :
    linSubst (1 : Matrix (Fin n) (Fin n) (ZMod p)) = AlgHom.id (ZMod p) _ := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [linSubst_X, linForm, Matrix.one_apply, AlgHom.id_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hjr
    have : r ≠ j := hjr.symm
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ r))

lemma sum_pow_char_mv [Fact (Nat.Prime p)] {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) (ZMod p)) :
    (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
  classical
  have : CharP (MvPolynomial (Fin n) (ZMod p)) p := mvCharP
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

lemma linSubst_mem_truncIdeal [Fact (Nat.Prime p)] (M : Matrix (Fin n) (Fin n) (ZMod p))
    {f : MvPolynomial (Fin n) (ZMod p)} (hf : f ∈ truncIdeal p n) :
    linSubst M f ∈ truncIdeal p n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨r, rfl⟩
    rw [map_pow, linSubst_X, linForm, sum_pow_char_mv]
    apply Ideal.sum_mem
    intro j _
    rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

lemma trunc_linSubst_trunc [Fact (Nat.Prime p)] (M : Matrix (Fin n) (Fin n) (ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    trunc p (linSubst M (trunc p f)) = trunc p (linSubst M f) := by
  have hmem : f - trunc p f ∈ truncIdeal p n := by
    rw [mem_truncIdeal_iff_trunc_eq_zero, trunc_sub, trunc_idem, sub_self]
  have hmap := linSubst_mem_truncIdeal M hmem
  rw [map_sub, mem_truncIdeal_iff_trunc_eq_zero, trunc_sub, sub_eq_zero] at hmap
  exact hmap.symm

lemma isHomog_linSubst_monomial (M : Matrix (Fin n) (Fin n) (ZMod p))
    (α : Fin n →₀ ℕ) (c : ZMod p) :
    IsHomog (mdeg α) (linSubst M (monomial α c)) := by
  have hmon : monomial α c = C c * ∏ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p)) ^ (α i) := by
    rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    intro i _; simp
  rw [hmon, map_mul, linSubst_C, map_prod]
  apply isHomog_C_mul
  have hpow : ∀ i : Fin n, IsHomog (α i) (linSubst M (X i ^ α i)) := by
    intro i
    rw [map_pow, linSubst_X]
    induction α i with
    | zero => simpa using (isHomog_C (1 : ZMod p) : IsHomog 0 (C (1 : ZMod p)))
    | succ k ih =>
      rw [pow_succ]
      exact isHomog_mul ih (isHomog_linForm (M i))
  have hprod : ∀ s : Finset (Fin n),
      IsHomog (∑ i ∈ s, α i) (∏ i ∈ s, linSubst M (X i ^ α i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (isHomog_C (1 : ZMod p) : IsHomog 0 (C (1 : ZMod p)))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact isHomog_mul (hpow a) ih
  exact hprod Finset.univ

lemma isHomog_linSubst {d : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p))
    {f : MvPolynomial (Fin n) (ZMod p)} (hf : IsHomog d f) :
    IsHomog d (linSubst M f) := by
  rw [f.as_sum, map_sum]
  apply isHomog_sum
  intro α hα
  rw [← hf α hα]
  exact isHomog_linSubst_monomial M α ((f).coeff α)

lemma coeff_pderiv_clean (i : Fin n) (f : MvPolynomial (Fin n) (ZMod p)) (α : Fin n →₀ ℕ) :
    ((pderiv i f)).coeff α =
      ((α i + 1 : ℕ) : ZMod p) * (f).coeff (α + Finsupp.single i (1 : ℕ)) := by
  rw [f.as_sum, map_sum, coeff_sum, coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [pderiv_monomial, coeff_monomial, coeff_monomial]
  by_cases h0 : β i = 0
  · have hne : β ≠ α + Finsupp.single i (1 : ℕ) := by
      intro heq
      have := congrArg (fun g => g i) heq
      simp [h0] at this
    simp [h0, hne]
  · by_cases hβ : β = α + Finsupp.single i (1 : ℕ)
    · subst hβ
      have hsub : α + Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ) = α := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp
      simp [hsub, mul_comm]
    · have hsubne : β - Finsupp.single i (1 : ℕ) ≠ α := by
        intro hsub
        apply hβ
        ext j
        have hj := congrArg (fun g => g j) hsub
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] at hj
          simp [Finsupp.single_eq_of_ne hji, hj]
      simp [hβ, hsubne]

lemma pderiv_trunc [Fact (Nat.Prime p)] (i : Fin n) (f : MvPolynomial (Fin n) (ZMod p)) :
    pderiv i (trunc p f) = trunc p (pderiv i f) := by
  ext α
  rw [coeff_pderiv_clean, coeff_trunc, coeff_trunc, coeff_pderiv_clean]
  by_cases hα : ∀ j, α j < p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hα)]
    by_cases hlast : α i + 1 < p
    · have hall : ∀ j, (α + Finsupp.single i (1 : ℕ)) j < p := by
        intro j
        by_cases hji : j = i
        · subst hji; simpa using hlast
        · simp [Finsupp.single_eq_of_ne hji, hα j]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    · have heq : α i + 1 = p := by
        have := hα i
        omega
      have hnot : ¬ ∀ j, (α + Finsupp.single i (1 : ℕ)) j < p := by
        intro hall
        have := hall i
        simp [heq] at this
      have hzero : ((α i + 1 : ℕ) : ZMod p) = 0 := by
        rw [heq]; exact ZMod.natCast_self p
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hzero, mul_zero, zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hα)]
    have hnot : ¬ ∀ j, (α + Finsupp.single i (1 : ℕ)) j < p := by
      intro hall
      apply hα
      intro j
      have := hall j
      by_cases hji : j = i
      · subst hji; simp at this; omega
      · simp [Finsupp.single_eq_of_ne hji] at this; exact this
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]

/-- Directional derivative `D_r = ∑ i, B i r * ∂/∂Xᵢ`. -/
noncomputable def dirDeriv (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (f : MvPolynomial (Fin n) (ZMod p)) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i : Fin n, C (B i r) * pderiv i f

lemma dirDeriv_add (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (f g : MvPolynomial (Fin n) (ZMod p)) :
    dirDeriv B r (f + g) = dirDeriv B r f + dirDeriv B r g := by
  simp only [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]

lemma dirDeriv_sum {ι : Type*} (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod p)) :
    dirDeriv B r (∑ a ∈ s, f a) = ∑ a ∈ s, dirDeriv B r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dirDeriv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dirDeriv_add, ih]

lemma dirDeriv_C (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n) (c : ZMod p) :
    dirDeriv B r (C c) = 0 := by
  simp [dirDeriv]

lemma dirDeriv_mul (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (f g : MvPolynomial (Fin n) (ZMod p)) :
    dirDeriv B r (f * g) = f * dirDeriv B r g + g * dirDeriv B r f := by
  simp only [dirDeriv, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma dirDeriv_trunc [Fact (Nat.Prime p)] (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    dirDeriv B r (trunc p f) = trunc p (dirDeriv B r f) := by
  simp only [dirDeriv, trunc_sum, trunc_C_mul, pderiv_trunc]

lemma dirDeriv_linForm (B M : Matrix (Fin n) (Fin n) (ZMod p)) (hMB : M * B = 1)
    (r s : Fin n) :
    dirDeriv B r (linForm (M s)) = if s = r then 1 else 0 := by
  simp only [dirDeriv, linForm, map_sum, pderiv_C_mul, pderiv_X]
  trans ∑ i : Fin n, C (M s i * B i r)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same, mul_comm, map_mul]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  · rw [← map_sum]
    have hEntry : (∑ i : Fin n, M s i * B i r) = (M * B) s r := rfl
    rw [hEntry, hMB, Matrix.one_apply]
    split_ifs <;> simp

lemma dirDeriv_linSubst (B M : Matrix (Fin n) (Fin n) (ZMod p)) (hMB : M * B = 1)
    (r : Fin n) (g : MvPolynomial (Fin n) (ZMod p)) :
    dirDeriv B r (linSubst M g) = linSubst M (pderiv r g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [dirDeriv_C]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, dirDeriv_add, ih₁, ih₂, map_add, map_add]
  | mul_X f s ih =>
    rw [map_mul, linSubst_X, dirDeriv_mul, ih, dirDeriv_linForm B M hMB r s]
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      linSubst_X]
    by_cases hsr : s = r
    · subst hsr; simp [Pi.single_eq_same]
    · simp [hsr]

lemma pderiv_linSubst_inv (B M : Matrix (Fin n) (Fin n) (ZMod p))
    (hMB : M * B = 1) (hBM : B * M = 1)
    (r : Fin n) (f : MvPolynomial (Fin n) (ZMod p)) :
    pderiv r (linSubst B f) = linSubst B (dirDeriv B r f) := by
  have h1 := dirDeriv_linSubst B M hMB r (linSubst B f)
  have hid : linSubst M (linSubst B f) = f := by
    have := congrArg (fun φ => φ f) (linSubst_comp M B)
    simp only [AlgHom.comp_apply, hBM, linSubst_one, AlgHom.id_apply] at this
    exact this
  rw [hid] at h1
  have h2 := congrArg (linSubst B) h1
  have hid2 : linSubst B (linSubst M (pderiv r (linSubst B f))) = pderiv r (linSubst B f) := by
    have := congrArg (fun φ => φ (pderiv r (linSubst B f))) (linSubst_comp B M)
    simp only [AlgHom.comp_apply, hMB, linSubst_one, AlgHom.id_apply] at this
    exact this
  rw [hid2] at h2
  exact h2.symm

lemma coeff_dirDeriv_sq (B : Matrix (Fin n) (Fin n) (ZMod p)) (r : Fin n)
    (f : MvPolynomial (Fin n) (ZMod p)) (β : Fin n →₀ ℕ) :
    ((dirDeriv B r (dirDeriv B r f))).coeff β =
      ∑ a : Fin n, ∑ b : Fin n,
        B a r * B b r *
          (((β a + 1 : ℕ) : ZMod p) *
            ((((β + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              (f).coeff (β + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)))) := by
  simp only [dirDeriv, map_sum, pderiv_C_mul, coeff_sum, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeff_pderiv_clean, coeff_pderiv_clean]
  ring

end LinearAndDeriv

/-! ## Section 3: Main Theorem 1 — Exponential leading-degree bound `n < 5 * 2^(p - 4)` -/

section LeadingTheoremA

variable {p n : ℕ}

/-- Standard squarefree monomial `∏ i, X i`. -/
noncomputable def stdProd (p n : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  ∏ i : Fin n, X i

/-- Row linear-form product `∏ r, ∑ j, M r j * X j`. -/
noncomputable def rowProd (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∏ r : Fin n, linForm (M r)

lemma rowProd_eq_linSubst_stdProd (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    rowProd M = linSubst M (stdProd p n) := by
  simp [rowProd, stdProd, map_prod, linSubst_X]

lemma stdProd_eq_monomial :
    stdProd p n = monomial (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))) (1 : ZMod p) := by
  have h1 : (∏ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p))) =
      monomial (∑ i : Fin n, Finsupp.single i (1 : ℕ)) (1 : ZMod p) := by
    have : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (X i : MvPolynomial (Fin n) (ZMod p))) =
          monomial (∑ i ∈ s, Finsupp.single i (1 : ℕ)) 1 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    exact this Finset.univ
  rw [stdProd, h1]
  apply congrArg (fun e => monomial e (1 : ZMod p))
  apply Finsupp.ext
  intro i
  simp

lemma isHomog_stdProd : IsHomog n (stdProd p n) := by
  simpa [stdProd] using
    isHomog_prod_one (Finset.univ : Finset (Fin n)) (fun i => (X i : MvPolynomial (Fin n) (ZMod p)))
      (fun i _ => isHomog_X i)

lemma isHomog_rowProd (M : Matrix (Fin n) (Fin n) (ZMod p)) : IsHomog n (rowProd M) := by
  rw [rowProd_eq_linSubst_stdProd]
  exact isHomog_linSubst M isHomog_stdProd

lemma pderiv_sq_stdProd (r : Fin n) :
    pderiv r (pderiv r (stdProd p n)) = 0 := by
  ext α
  rw [coeff_pderiv_clean, coeff_pderiv_clean, mcoeff_zero, stdProd_eq_monomial, coeff_monomial]
  split_ifs with h
  · exfalso
    have hr := congrArg (fun g => g r) h
    simp at hr
  · simp

lemma trunc_stdProd_eq_self [Fact (Nat.Prime p)] :
    trunc p (stdProd p n) = stdProd p n := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rw [trunc_eq_self_iff]
  intro α hα i
  rw [stdProd_eq_monomial, mem_support_iff, coeff_monomial] at hα
  split_ifs at hα with heq
  · rw [← heq]; simp; omega
  · exact False.elim (hα rfl)

lemma stdProd_ne_zero [Fact (Nat.Prime p)] :
    stdProd p n ≠ 0 := by
  intro h
  have h1 := congrArg (fun g => g.coeff ((Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))))) h
  rw [stdProd_eq_monomial, coeff_monomial, mcoeff_zero] at h1
  simp at h1

lemma trunc_rowProd_ne_zero [Fact (Nat.Prime p)]
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : IsUnit M.det) :
    trunc p (rowProd M) ≠ 0 := by
  intro h0
  let B : Matrix (Fin n) (Fin n) (ZMod p) := M⁻¹
  have hMB : M * B = 1 := Matrix.mul_nonsing_inv M hM
  have h1 : trunc p (linSubst B (trunc p (rowProd M))) = 0 := by
    rw [h0, map_zero, trunc_zero]
  rw [trunc_linSubst_trunc, rowProd_eq_linSubst_stdProd] at h1
  have hcomp : linSubst B (linSubst M (stdProd p n)) = stdProd p n := by
    have := congrArg (fun φ => φ (stdProd p n)) (linSubst_comp B M)
    simp only [AlgHom.comp_apply, hMB, linSubst_one, AlgHom.id_apply] at this
    exact this
  rw [hcomp, trunc_stdProd_eq_self] at h1
  exact stdProd_ne_zero h1


lemma natCast_ne_zero_of_pos_of_lt {p k : ℕ} [Fact (Nat.Prime p)] (hpos : 0 < k) (hlt : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  have := Nat.le_of_dvd hpos hz
  omega


/-- Squarefree degree bound: if `Q ≠ 0` is reduced, homogeneous of degree `d`, and killed by
`dirDeriv B r ∘ dirDeriv B r` for every `r` for some invertible `B`, then `d ≤ m`. -/
lemma deg_le_dim_of_dirDeriv_sq_eq_zero {p m d : ℕ} [Fact (Nat.Prime p)]
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hQne : Q ≠ 0) (hQt : trunc p Q = Q) (hQh : IsHomog d Q)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hB : IsUnit B.det)
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0) :
    d ≤ m := by
  let M : Matrix (Fin m) (Fin m) (ZMod p) := B⁻¹
  have hMB : M * B = 1 := Matrix.nonsing_inv_mul B hB
  have hBM : B * M = 1 := Matrix.mul_nonsing_inv B hB
  let R : MvPolynomial (Fin m) (ZMod p) := trunc p (linSubst B Q)
  have hRh : IsHomog d R := isHomog_trunc (isHomog_linSubst B hQh)
  have hRne : R ≠ 0 := by
    intro h0
    have hback : trunc p (linSubst M R) = Q := by
      dsimp [R]
      rw [trunc_linSubst_trunc]
      have hcomp : linSubst M (linSubst B Q) = Q := by
        have := congrArg (fun φ => φ Q) (linSubst_comp M B)
        simp only [AlgHom.comp_apply, hBM, linSubst_one, AlgHom.id_apply] at this
        exact this
      rw [hcomp, hQt]
    rw [h0, map_zero, trunc_zero] at hback
    exact hQne hback.symm
  have hRp2 : ∀ r : Fin m, pderiv r (pderiv r R) = 0 := by
    intro r
    dsimp [R]
    rw [pderiv_trunc, pderiv_trunc, pderiv_linSubst_inv B M hMB hBM,
      pderiv_linSubst_inv B M hMB hBM, hD2 r, map_zero, trunc_zero]
  have hsupp_ne : R.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hRne (MvPolynomial.support_eq_empty.mp he)
  rcases hsupp_ne with ⟨β, hβ⟩
  have hle1 : ∀ r : Fin m, β r ≤ 1 := by
    intro r
    have hltp : β r < p := trunc_support_lt hβ r
    by_contra hgt
    have hge2 : 2 ≤ β r := by omega
    let γ : Fin m →₀ ℕ := β - Finsupp.single r (2 : ℕ)
    have hγ : γ + Finsupp.single r (1 : ℕ) + Finsupp.single r (1 : ℕ) = β := by
      ext j
      by_cases hjr : j = r
      · subst hjr
        simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [γ, Finsupp.single_eq_of_ne hjr]
    have hγr : γ r + 1 = β r - 1 := by
      simp only [γ, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have hγr2 : (γ + Finsupp.single r (1 : ℕ)) r + 1 = β r := by
      simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have h0 := congrArg (fun g => g.coeff γ) (hRp2 r)
    rw [coeff_pderiv_clean, coeff_pderiv_clean, mcoeff_zero, hγ, hγr, hγr2] at h0
    have hne1 : ((β r - 1 : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
    have hne2 : ((β r : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero_of_pos_of_lt (by omega) hltp
    have hne3 : R.coeff β ≠ 0 := mem_support_iff.mp hβ
    exact mul_ne_zero hne1 (mul_ne_zero hne2 hne3) h0
  have hdeg : ∑ r : Fin m, β r = d := hRh β hβ
  have hsum_le : ∑ r : Fin m, β r ≤ ∑ _r : Fin m, (1 : ℕ) :=
    Finset.sum_le_sum (fun r _ => hle1 r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
  omega

/-- Extract an invertible `s × s` column submatrix from `s` distinct rows of an invertible `m × m`
matrix `B`. -/
lemma exists_invertible_col_submatrix {p m s : ℕ} [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hB : IsUnit B.det)
    (g : Fin s → Fin m) (hg : Function.Injective g) :
    ∃ col : Fin s → Fin m,
      IsUnit (Matrix.of (fun (t j : Fin s) => B (g t) (col j))).det := by
  classical
  let cols : Fin m → (Fin s → ZMod p) := fun r t => B (g t) r
  have hspan : Submodule.span (ZMod p) (Set.range cols) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let w_full : Fin m → ZMod p := fun i =>
      if h : ∃ t : Fin s, g t = i then w (Classical.choose h) else 0
    have hw_full : ∀ t : Fin s, w_full (g t) = w t := by
      intro t
      have hex : ∃ t' : Fin s, g t' = g t := ⟨t, rfl⟩
      have hch : Classical.choose hex = t := hg (Classical.choose_spec hex)
      simp only [w_full, hex, ↓reduceDIte, hch]
    let x : Fin m → ZMod p := B⁻¹.mulVec w_full
    have hBx : B.mulVec x = w_full := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
    have hcomb : ∑ r : Fin m, x r • cols r = w := by
      ext t
      rw [Finset.sum_apply]
      have ht := congrFun hBx (g t)
      rw [hw_full t] at ht
      rw [← ht, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Pi.smul_apply, smul_eq_mul, cols]
      ring
    rw [← hcomb]
    exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  obtain ⟨T, hTsub, hTspan, hTli⟩ := exists_linearIndependent (ZMod p) (Set.range cols)
  rw [hspan] at hTspan
  let bT : Module.Basis T (ZMod p) (Fin s → ZMod p) :=
    Module.Basis.mk hTli (by rw [Subtype.range_coe_subtype]; exact le_of_eq hTspan.symm)
  have hTfin : Finite T := Finite.Set.subset (Set.range cols) hTsub
  let _instFT : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T = s := by
    have h1 := Module.finrank_eq_card_basis bT
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eT : Fin s ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ j : Fin s, ∃ r : Fin m, cols r = (eT j).val := fun j => hTsub (eT j).property
  let col : Fin s → Fin m := fun j => Classical.choose (hmem j)
  have hcol : ∀ j : Fin s, cols (col j) = (eT j).val := fun j => Classical.choose_spec (hmem j)
  let b : Module.Basis (Fin s) (ZMod p) (Fin s → ZMod p) := bT.reindex eT.symm
  have hb_apply : ∀ j : Fin s, b j = cols (col j) := by
    intro j
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, bT, Module.Basis.coe_mk, hcol]
  have hmat : (Pi.basisFun (ZMod p) (Fin s)).toMatrix b =
      Matrix.of (fun (t j : Fin s) => B (g t) (col j)) := by
    ext t j
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, hb_apply j]
    rfl
  refine ⟨col, ?_⟩
  rw [← hmat]
  have hmul : ((Pi.basisFun (ZMod p) (Fin s)).toMatrix b) *
      (b.toMatrix (Pi.basisFun (ZMod p) (Fin s))) = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun (ZMod p) (Fin s)) b
  exact isUnit_iff_exists_inv.mpr
    ⟨(b.toMatrix (Pi.basisFun (ZMod p) (Fin s))).det,
      by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- Iterated partial derivative along a list of `k` variables `g : Fin k → Fin m`. -/
noncomputable def iterPDeriv {p m : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin m) → MvPolynomial (Fin m) (ZMod p) → MvPolynomial (Fin m) (ZMod p)
  | 0, _, f => f
  | _ + 1, g, f => pderiv (g 0) (iterPDeriv (fun t => g t.succ) f)

lemma pderiv_comm {p m : ℕ} (i j : Fin m) (f : MvPolynomial (Fin m) (ZMod p)) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext α
  rw [coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (α + Finsupp.single i (1 : ℕ)) j = α j := by simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (α + Finsupp.single j (1 : ℕ)) i = α i := by simp [Finsupp.single_eq_of_ne hij]
    rw [h1, h2, add_right_comm]
    ring

lemma pderiv_dirDeriv {p m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod p)) (r i : Fin m)
    (f : MvPolynomial (Fin m) (ZMod p)) :
    pderiv i (dirDeriv B r f) = dirDeriv B r (pderiv i f) := by
  simp only [dirDeriv, map_sum, pderiv_C_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm]

lemma iterPDeriv_zero {p m : ℕ} :
    ∀ {k : ℕ} (g : Fin k → Fin m), iterPDeriv g (0 : MvPolynomial (Fin m) (ZMod p)) = 0
  | 0, _ => rfl
  | _ + 1, g => by simp [iterPDeriv, iterPDeriv_zero (fun t => g t.succ)]

lemma dirDeriv_iterPDeriv {p m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod p)) (r : Fin m) :
    ∀ {k : ℕ} (g : Fin k → Fin m) (f : MvPolynomial (Fin m) (ZMod p)),
      dirDeriv B r (iterPDeriv g f) = iterPDeriv g (dirDeriv B r f)
  | 0, _, _ => rfl
  | _ + 1, g, f => by
    simp only [iterPDeriv]
    rw [← pderiv_dirDeriv, dirDeriv_iterPDeriv B r (fun t => g t.succ) f]

lemma coeff_iterPDeriv {p m : ℕ} :
    ∀ {k : ℕ} (g : Fin k → Fin m) (_hg : Function.Injective g)
      (f : MvPolynomial (Fin m) (ZMod p)) (β : Fin m →₀ ℕ),
      (iterPDeriv g f).coeff β =
        (∏ t : Fin k, ((β (g t) + 1 : ℕ) : ZMod p)) *
          f.coeff (β + ∑ t : Fin k, Finsupp.single (g t) (1 : ℕ))
  | 0, _, _, f, β => by simp [iterPDeriv]
  | k + 1, g, hg, f, β => by
    have hg' : Function.Injective (fun t : Fin k => g t.succ) := fun a b h =>
      Fin.succ_injective _ (hg h)
    simp only [iterPDeriv]
    rw [coeff_pderiv_clean, coeff_iterPDeriv (fun t => g t.succ) hg' f (β + Finsupp.single (g 0) (1 : ℕ))]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hprod :
        ∏ t : Fin k, (((β + Finsupp.single (g 0) (1 : ℕ)) (g t.succ) + 1 : ℕ) : ZMod p) =
        ∏ t : Fin k, ((β (g t.succ) + 1 : ℕ) : ZMod p) := by
      apply Finset.prod_congr rfl
      intro t _
      have hne : g t.succ ≠ g 0 := fun heq => Fin.succ_ne_zero t (hg heq)
      simp [Finsupp.single_eq_of_ne hne]
    rw [hprod, add_assoc]
    ring

/-- Base case of Theorem 1: over any prime `p ≥ 5`, if `Q ≠ 0` is reduced, homogeneous of degree `d`,
killed by every `D_r²` for an invertible `B`, and every monomial in `Q.support` has some exponent
`≥ 3`, then `5 ≤ d`. -/
lemma base_case_a3 {p m d : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hQne : Q ≠ 0) (hQh : IsHomog d Q)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hB : IsUnit B.det)
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hexp3 : ∀ α ∈ Q.support, ∃ i : Fin m, 3 ≤ α i) :
    5 ≤ d := by
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 3) (by omega) (by omega)
  have h6ne : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = (2 : ZMod p) * (3 : ZMod p) := by norm_num
    rw [this]; exact mul_ne_zero h2ne h3ne
  have hrow_ne_zero : ∀ i : Fin m, ∃ r : Fin m, B i r ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    let ei : Fin m → ZMod p := Pi.single i (1 : ZMod p)
    have hvec : Matrix.vecMul ei B = 0 := by
      ext r
      simp [ei, Matrix.vecMul, dotProduct, Pi.single_apply, hall r]
    have hsingle : ei = 0 := by
      have h1 := congrArg (fun v => Matrix.vecMul v B⁻¹) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hB, Matrix.vecMul_one,
        Matrix.zero_vecMul] at h1
      exact h1
    have h10 := congrFun hsingle i
    simp [ei] at h10
  have hsupp_ne : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hQne (MvPolynomial.support_eq_empty.mp he)
  rcases hsupp_ne with ⟨α₀, hα₀⟩
  rcases hexp3 α₀ hα₀ with ⟨i₀, hi₀⟩
  have hd_ge3 : 3 ≤ d := by
    have hdeg := hQh α₀ hα₀
    have hle : α₀ i₀ ≤ ∑ j : Fin m, α₀ j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    change ∑ j : Fin m, α₀ j = d at hdeg
    omega
  by_contra hlt5
  have hd_cases : d = 3 ∨ d = 4 := by omega
  rcases hd_cases with rfl | rfl
  · -- Case d = 3: every monomial is a pure cube `X_i^3`
    have hα₀_eq : α₀ = Finsupp.single i₀ (3 : ℕ) := by
      have hdeg : ∑ j : Fin m, α₀ j = 3 := hQh α₀ hα₀
      have hle : α₀ i₀ ≤ 3 := by
        have := Finset.single_le_sum (f := fun j => α₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hi₀_eq : α₀ i₀ = 3 := by omega
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [hi₀_eq]
      · rw [Finsupp.single_eq_of_ne hji]
        by_contra hnz
        have hpos : 0 < α₀ j := Nat.pos_of_ne_zero hnz
        have hsub : ({i₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun k => α₀ k) hsub
        rw [Finset.sum_pair (Ne.symm hji)] at hsum
        omega
    rcases hrow_ne_zero i₀ with ⟨r, hr⟩
    have h0 := congrArg (fun g => g.coeff (Finsupp.single i₀ (1 : ℕ))) (hD2 r)
    rw [coeff_dirDeriv_sq, mcoeff_zero] at h0
    have hsum_single :
        (∑ a : Fin m, ∑ b : Fin m,
          B a r * B b r *
            (((Finsupp.single i₀ (1 : ℕ) a + 1 : ℕ) : ZMod p) *
              ((((Finsupp.single i₀ (1 : ℕ) + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
                Q.coeff (Finsupp.single i₀ (1 : ℕ) + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
        B i₀ r * B i₀ r * ((2 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p) * Q.coeff (Finsupp.single i₀ (3 : ℕ)) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · have h3eq : Finsupp.single i₀ (1 : ℕ) + Finsupp.single i₀ (1 : ℕ) + Finsupp.single i₀ (1 : ℕ) =
              Finsupp.single i₀ (3 : ℕ) := by
            ext k; by_cases hk : k = i₀ <;> simp [hk]
          rw [h3eq]
          simp only [Finsupp.single_eq_same, Finsupp.add_apply]
          ring
        · intro b _ hbi
          have hcz : Q.coeff (Finsupp.single i₀ (1 : ℕ) + Finsupp.single i₀ (1 : ℕ) + Finsupp.single b (1 : ℕ)) = 0 := by
            by_contra hnz
            rcases hexp3 _ (mem_support_iff.mpr hnz) with ⟨k, hk⟩
            by_cases hki : k = i₀
            · subst hki; simp [Finsupp.single_eq_of_ne (Ne.symm hbi)] at hk
            · by_cases hkb : k = b
              · subst hkb; simp [Finsupp.single_eq_of_ne hbi] at hk
              · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkb] at hk
          simp [hcz]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro a _ hai
        apply Finset.sum_eq_zero
        intro b _
        have hcz : Q.coeff (Finsupp.single i₀ (1 : ℕ) + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) = 0 := by
          by_contra hnz
          rcases hexp3 _ (mem_support_iff.mpr hnz) with ⟨k, hk⟩
          have hbound : (Finsupp.single i₀ (1 : ℕ) + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k ≤ 2 := by
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            split_ifs with h1 h2 h3 <;> omega
          omega
        simp [hcz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_single] at h0
    have hcoeff_ne : Q.coeff (Finsupp.single i₀ (3 : ℕ)) ≠ 0 := by
      rw [← hα₀_eq]; exact mem_support_iff.mp hα₀
    have hprod_ne : B i₀ r * B i₀ r * ((2 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p) *
        Q.coeff (Finsupp.single i₀ (3 : ℕ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hr) ?_) ?_) hcoeff_ne
      · simpa using h2ne
      · simpa using h3ne
    exact hprod_ne h0
  · -- Case d = 4: every monomial is `X_i^4` or `X_i^3 X_j` (`i ≠ j`)
    let u : Fin m → ZMod p := fun i => Q.coeff (Finsupp.single i (4 : ℕ))
    let a : Fin m → Fin m → ZMod p := fun i j =>
      Q.coeff (Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ))
    -- Step 1: coefficient at `X_i X_j` (`i ≠ j`) gives `a i j * B i r ^ 2 + a j i * B j r ^ 2 = 0`
    have hpair : ∀ i j : Fin m, i ≠ j → ∀ r : Fin m,
        a i j * (B i r * B i r) + a j i * (B j r * B j r) = 0 := by
      intro i j hij r
      let γ : Fin m →₀ ℕ := Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)
      have h0 := congrArg (fun g => g.coeff γ) (hD2 r)
      rw [coeff_dirDeriv_sq, mcoeff_zero] at h0
      have hterm0 : ∀ x y : Fin m, (x, y) ≠ (i, i) → (x, y) ≠ (j, j) →
          Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ)) = 0 := by
        intro x y hxi hxj
        by_contra hnz
        rcases hexp3 _ (mem_support_iff.mpr hnz) with ⟨k, hk⟩
        have hle2 : (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ)) k ≤ 2 := by
          dsimp [γ]
          simp only [Finsupp.single_apply]
          by_cases h1 : i = k <;> by_cases h2 : j = k <;> by_cases h3 : x = k <;> by_cases h4 : y = k <;>
            simp only [h1, h2, h3, h4, ↓reduceIte] <;> try omega
          all_goals
            first
            | exact False.elim (hxi (Prod.ext (h3.trans h1.symm) (h4.trans h1.symm)))
            | exact False.elim (hxj (Prod.ext (h3.trans h2.symm) (h4.trans h2.symm)))
        omega
      have hsum_eq :
          (∑ x : Fin m, ∑ y : Fin m,
            B x r * B y r *
              (((γ x + 1 : ℕ) : ZMod p) *
                ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                  Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
          (6 : ZMod p) * (a i j * (B i r * B i r) + a j i * (B j r * B j r)) := by
        have hsplit : ∀ x : Fin m,
            (∑ y : Fin m,
              B x r * B y r *
                (((γ x + 1 : ℕ) : ZMod p) *
                  ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                    Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
            if x = i then (6 : ZMod p) * (a i j * (B i r * B i r))
            else if x = j then (6 : ZMod p) * (a j i * (B j r * B j r))
            else 0 := by
          intro x
          by_cases hxi : x = i
          · subst x
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single i]
            · have hγi : γ i = 1 := by simp [γ, Finsupp.single_eq_of_ne hij]
              have hm : γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) =
                  Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) := by
                ext k; dsimp [γ]; simp only [Finsupp.single_apply]
                by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
              rw [hm]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same, hγi]
              dsimp [a]; ring
            · intro y _ hyi
              have hne1 : (i, y) ≠ (i, i) := fun h => hyi (congrArg Prod.snd h)
              have hne2 : (i, y) ≠ (j, j) := fun h => hij (congrArg Prod.fst h)
              rw [hterm0 i y hne1 hne2]; simp
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · by_cases hxj : x = j
            · subst x
              simp only [hxi, ↓reduceIte]
              rw [Finset.sum_eq_single j]
              · have hγj : γ j = 1 := by simp [γ, Finsupp.single_eq_of_ne (Ne.symm hij)]
                have hm : γ + Finsupp.single j (1 : ℕ) + Finsupp.single j (1 : ℕ) =
                    Finsupp.single j (3 : ℕ) + Finsupp.single i (1 : ℕ) := by
                  ext k; dsimp [γ]; simp only [Finsupp.single_apply]
                  by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
                rw [hm]
                simp only [Finsupp.add_apply, Finsupp.single_eq_same, hγj]
                dsimp [a]; ring
              · intro y _ hyj
                have hne1 : (j, y) ≠ (i, i) := fun h => hij (congrArg Prod.fst h).symm
                have hne2 : (j, y) ≠ (j, j) := fun h => hyj (congrArg Prod.snd h)
                rw [hterm0 j y hne1 hne2]; simp
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp only [hxi, hxj, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro y _
              have hne1 : (x, y) ≠ (i, i) := fun h => hxi (congrArg Prod.fst h)
              have hne2 : (x, y) ≠ (j, j) := fun h => hxj (congrArg Prod.fst h)
              rw [hterm0 x y hne1 hne2]; simp
        simp_rw [hsplit]
        rw [Finset.sum_eq_add i j hij]
        · simp only [↓reduceIte, hij.symm]; ring
        · intro x _ ⟨hxi, hxj⟩; simp [hxi, hxj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum_eq] at h0
      exact (mul_eq_zero.mp h0).resolve_left h6ne
    -- Same support: if `a i j ≠ 0` (`i ≠ j`), then `B i r = 0 → B j r = 0`
    have hsame_supp : ∀ i j : Fin m, i ≠ j → a i j ≠ 0 → ∀ r : Fin m, B i r = 0 → B j r = 0 := by
      intro i j hij haij r hBir
      have haji : a j i ≠ 0 := by
        intro hz
        rcases hrow_ne_zero i with ⟨r₀, hr₀⟩
        have hp := hpair i j hij r₀
        rw [hz, zero_mul, add_zero] at hp
        exact mul_ne_zero haij (mul_ne_zero hr₀ hr₀) hp
      have hp := hpair i j hij r
      rw [hBir, zero_mul, mul_zero, zero_add] at hp
      have hsq : B j r * B j r = 0 := (mul_eq_zero.mp hp).resolve_left haji
      exact mul_self_eq_zero.mp hsq
    -- Step 2: coefficient at `X_i^2` gives `2 * u i * row_i(B) + ∑_{j ≠ i} a i j * row_j(B) = 0`
    have hcoeff_zero_all : ∀ i : Fin m, u i = 0 ∧ ∀ j : Fin m, j ≠ i → a i j = 0 := by
      intro i
      have hrow_comb : ∀ r : Fin m,
          B i r * ((2 : ZMod p) * u i * B i r + ∑ j ∈ Finset.univ.erase i, a i j * B j r) = 0 := by
        intro r
        let γ : Fin m →₀ ℕ := Finsupp.single i (2 : ℕ)
        have h0 := congrArg (fun g => g.coeff γ) (hD2 r)
        rw [coeff_dirDeriv_sq, mcoeff_zero] at h0
        have hterm0 : ∀ x y : Fin m, x ≠ i → y ≠ i →
            Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ)) = 0 := by
          intro x y hxi hyi
          by_contra hnz
          rcases hexp3 _ (mem_support_iff.mpr hnz) with ⟨k, hk⟩
          have hle2 : (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ)) k ≤ 2 := by
            dsimp [γ]
            simp only [Finsupp.single_apply]
            by_cases h1 : i = k <;> by_cases h2 : x = k <;> by_cases h3 : y = k <;>
              simp only [h1, h2, h3, ↓reduceIte] <;> omega
          omega
        have hsum_eq :
            (∑ x : Fin m, ∑ y : Fin m,
              B x r * B y r *
                (((γ x + 1 : ℕ) : ZMod p) *
                  ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                    Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
            (6 : ZMod p) *
              (B i r * ((2 : ZMod p) * u i * B i r + ∑ j ∈ Finset.univ.erase i, a i j * B j r)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          -- Term x = i:
          have hx_i :
              (∑ y : Fin m,
                B i r * B y r *
                  (((γ i + 1 : ℕ) : ZMod p) *
                    ((((γ + Finsupp.single i (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                      Q.coeff (γ + Finsupp.single i (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
              (12 : ZMod p) * u i * (B i r * B i r) +
                (3 : ZMod p) * B i r * (∑ j ∈ Finset.univ.erase i, a i j * B j r) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            congr 1
            · have hm4 : γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) =
                  Finsupp.single i (4 : ℕ) := by
                ext k; dsimp [γ]; simp only [Finsupp.single_apply]
                by_cases h1 : i = k <;> simp only [h1, ↓reduceIte]; omega
              rw [hm4]
              simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same]
              dsimp [u]; ring
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hm31 : γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
                  Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) := by
                ext k; dsimp [γ]; simp only [Finsupp.single_apply]
                by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
              rw [hm31]
              simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hji]
              dsimp [a]; ring
          -- Terms x ≠ i: only y = i survives
          have hx_ne :
              (∑ x ∈ Finset.univ.erase i, ∑ y : Fin m,
                B x r * B y r *
                  (((γ x + 1 : ℕ) : ZMod p) *
                    ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                      Q.coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
              (3 : ZMod p) * B i r * (∑ j ∈ Finset.univ.erase i, a i j * B j r) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            rw [Finset.sum_eq_single i]
            · have hm31 : γ + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) =
                  Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) := by
                ext k; dsimp [γ]; simp only [Finsupp.single_apply]
                by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
              rw [hm31]
              simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (Ne.symm hji), Finsupp.single_eq_of_ne hji]
              dsimp [a]; ring
            · intro y _ hyi
              rw [hterm0 j y hji hyi]; simp
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hx_i, hx_ne]
          ring
        rw [hsum_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_left h6ne
      -- Cancel `B i r` or use `hsame_supp` when `B i r = 0`
      have hlin_zero : ∀ r : Fin m,
          (2 : ZMod p) * u i * B i r + ∑ j ∈ Finset.univ.erase i, a i j * B j r = 0 := by
        intro r
        by_cases hBir : B i r = 0
        · rw [hBir, mul_zero, zero_add]
          apply Finset.sum_eq_zero
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases haij : a i j = 0
          · simp [haij]
          · rw [hsame_supp i j hji.symm haij r hBir, mul_zero]
        · exact (mul_eq_zero.mp (hrow_comb r)).resolve_left hBir
      let v : Fin m → ZMod p := fun j => if j = i then (2 : ZMod p) * u i else a i j
      have hvB : Matrix.vecMul v B = 0 := by
        ext r
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h1 : v i * B i r = (2 : ZMod p) * u i * B i r := by simp [v]
        have h2 : ∑ j ∈ Finset.univ.erase i, v j * B j r =
            ∑ j ∈ Finset.univ.erase i, a i j * B j r := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [v, hji]
        rw [h1, h2]
        exact hlin_zero r
      have hv0 : v = 0 := by
        have h1 := congrArg (fun w => Matrix.vecMul w B⁻¹) hvB
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hB, Matrix.vecMul_one,
          Matrix.zero_vecMul] at h1
        exact h1
      refine ⟨?_, ?_⟩
      · have hvi := congrFun hv0 i
        simp only [v, ↓reduceIte, Pi.zero_apply] at hvi
        exact (mul_eq_zero.mp hvi).resolve_left h2ne
      · intro j hji
        have hvj := congrFun hv0 j
        simp only [v, hji, ↓reduceIte, Pi.zero_apply] at hvj
        exact hvj
    -- Every monomial of degree 4 with an exponent ≥ 3 vanishes in Q, contradicting α₀ ∈ Q.support
    have hdeg₀ : ∑ k : Fin m, α₀ k = 4 := hQh α₀ hα₀
    have hi₀_le : α₀ i₀ ≤ 4 := by
      have := Finset.single_le_sum (f := fun k => α₀ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have hcases : α₀ i₀ = 4 ∨ α₀ i₀ = 3 := by omega
    rcases hcases with h4 | h3
    · have hαeq : α₀ = Finsupp.single i₀ (4 : ℕ) := by
        ext k
        by_cases hki : k = i₀
        · subst hki; simp [h4]
        · rw [Finsupp.single_eq_of_ne hki]
          by_contra hnz
          have hpos : 0 < α₀ k := Nat.pos_of_ne_zero hnz
          have hsub : ({i₀, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset (f := fun t => α₀ t) hsub
          rw [Finset.sum_pair (Ne.symm hki)] at hsum
          omega
      have hc0 : Q.coeff α₀ = 0 := by rw [hαeq]; exact (hcoeff_zero_all i₀).1
      exact mem_support_iff.mp hα₀ hc0
    · have hsum_rest : ∑ k ∈ Finset.univ.erase i₀, α₀ k = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdeg₀
        omega
      have hexj : ∃ j ∈ Finset.univ.erase i₀, α₀ j ≠ 0 := by
        by_contra hall
        push Not at hall
        have := Finset.sum_eq_zero hall
        omega
      rcases hexj with ⟨j₀, hj₀, hαj₀⟩
      have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀).1
      have hαj₀_eq : α₀ j₀ = 1 := by
        have hle := Finset.single_le_sum (f := fun k => α₀ k) (fun _ _ => Nat.zero_le _) hj₀
        omega
      have hαeq : α₀ = Finsupp.single i₀ (3 : ℕ) + Finsupp.single j₀ (1 : ℕ) := by
        ext k
        by_cases hki : k = i₀
        · subst hki; simp [h3, Finsupp.single_eq_of_ne hj₀_ne.symm]
        · by_cases hkj : k = j₀
          · subst hkj; simp [hαj₀_eq, Finsupp.single_eq_of_ne hj₀_ne]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj, add_zero]
            by_contra hnz
            have hpos : 0 < α₀ k := Nat.pos_of_ne_zero hnz
            have hmemk : k ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
            have hsub : ({j₀, k} : Finset (Fin m)) ⊆ Finset.univ.erase i₀ := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hj₀
              · exact hmemk
            have hsum := Finset.sum_le_sum_of_subset (f := fun t => α₀ t) hsub
            rw [Finset.sum_pair (Ne.symm hkj)] at hsum
            omega
      have hc0 : Q.coeff α₀ = 0 := by rw [hαeq]; exact (hcoeff_zero_all i₀).2 j₀ hj₀_ne
      exact mem_support_iff.mp hα₀ hc0

/-- Exponential degree lower bound (Oli Cycle 04 Theorem 1 core):
For every prime `p ≥ 5`, every threshold `3 ≤ a ≤ p - 1`, and every nonzero reduced homogeneous
degree-`d` polynomial `Q` on `Fin m` annihilated by `D_r²` for some invertible `B` such that
every monomial in `Q.support` has an exponent `≥ a`, we have `5 * 2 ^ (a - 3) ≤ d`. -/

lemma eq_C_mul_trunc_rowProd_of_dirDeriv_sq_eq_zero [Fact (Nat.Prime p)]
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : IsUnit M.det)
    (U : MvPolynomial (Fin n) (ZMod p))
    (hUt : trunc p U = U) (hUh : IsHomog n U)
    (hD2 : ∀ r : Fin n, dirDeriv M⁻¹ r (dirDeriv M⁻¹ r U) = 0) :
    ∃ c : ZMod p, U = C c * trunc p (rowProd M) := by
  let B : Matrix (Fin n) (Fin n) (ZMod p) := M⁻¹
  have hMB : M * B = 1 := Matrix.mul_nonsing_inv M hM
  have hBM : B * M = 1 := Matrix.nonsing_inv_mul M hM
  let V : MvPolynomial (Fin n) (ZMod p) := trunc p (linSubst B U)
  have hVh : IsHomog n V := isHomog_trunc (isHomog_linSubst B hUh)
  have hVp2 : ∀ r : Fin n, pderiv r (pderiv r V) = 0 := by
    intro r
    dsimp [V]
    rw [pderiv_trunc, pderiv_trunc, pderiv_linSubst_inv B M hMB hBM,
      pderiv_linSubst_inv B M hMB hBM, hD2 r, map_zero, trunc_zero]
  have hVsupp : ∀ β ∈ V.support, β = Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ)) := by
    intro β hβ
    have hle1 : ∀ r : Fin n, β r ≤ 1 := by
      intro r
      have hltp : β r < p := trunc_support_lt hβ r
      by_contra hgt
      have hge2 : 2 ≤ β r := by omega
      let γ : Fin n →₀ ℕ := β - Finsupp.single r (2 : ℕ)
      have hγ : γ + Finsupp.single r (1 : ℕ) + Finsupp.single r (1 : ℕ) = β := by
        ext j
        by_cases hjr : j = r
        · subst hjr
          simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [γ, Finsupp.single_eq_of_ne hjr]
      have hγr : γ r + 1 = β r - 1 := by
        simp only [γ, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hγr2 : (γ + Finsupp.single r (1 : ℕ)) r + 1 = β r := by
        simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have h0 := congrArg (fun g => g.coeff (γ)) (hVp2 r)
      rw [coeff_pderiv_clean, coeff_pderiv_clean, mcoeff_zero, hγ, hγr, hγr2] at h0
      have hne1 : ((β r - 1 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        have hpos : 0 < β r - 1 := by omega
        have hle := Nat.le_of_dvd hpos hz
        omega
      have hne2 : ((β r : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        have hpos : 0 < β r := by omega
        have hle := Nat.le_of_dvd hpos hz
        omega
      have hne3 : (V).coeff β ≠ 0 := mem_support_iff.mp hβ
      exact mul_ne_zero hne1 (mul_ne_zero hne2 hne3) h0
    have hsum : ∑ r : Fin n, β r = n := hVh β hβ
    have hsum1 : ∑ _r : Fin n, (1 : ℕ) = n := by simp
    have heq1 : ∀ r : Fin n, β r = 1 := by
      intro r
      by_contra hne
      have hlt : β r < 1 := by have := hle1 r; omega
      have hstrict : ∑ i : Fin n, β i < ∑ _i : Fin n, (1 : ℕ) :=
        Finset.sum_lt_sum (fun i _ => hle1 i) ⟨r, Finset.mem_univ r, hlt⟩
      omega
    ext r
    simp [heq1 r]
  let ones : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))
  refine ⟨(V).coeff ones, ?_⟩
  have hVeq : V = C ((V).coeff ones) * stdProd p n := by
    ext β
    rw [stdProd_eq_monomial, coeff_C_mul, coeff_monomial]
    by_cases hβ : ones = β
    · subst β; simp [ones]
    · have hβ' : (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))) ≠ β := hβ
      simp only [hβ', ↓reduceIte, mul_zero]
      by_contra hne
      exact hβ (hVsupp β (mem_support_iff.mpr hne)).symm
  have hback : trunc p (linSubst M V) = U := by
    dsimp [V]
    rw [trunc_linSubst_trunc]
    have hcomp : linSubst M (linSubst B U) = U := by
      have := congrArg (fun φ => φ U) (linSubst_comp M B)
      simp only [AlgHom.comp_apply, hBM, linSubst_one, AlgHom.id_apply] at this
      exact this
    rw [hcomp, hUt]
  rw [← hback]
  conv_lhs => rw [hVeq]
  rw [map_mul, linSubst_C, trunc_C_mul, ← rowProd_eq_linSubst_stdProd]



/-! ## Section 3B: General Equality Rigidity (`d = 2s ⇒ ∂_S Q = c * ∏_{i ∈ S} X_i`) -/

/-- Directional derivative along an arbitrary vector `v : Fin m → ZMod p`. -/
noncomputable def dirVec {p m : ℕ} (v : Fin m → ZMod p)
    (f : MvPolynomial (Fin m) (ZMod p)) : MvPolynomial (Fin m) (ZMod p) :=
  ∑ i : Fin m, C (v i) * pderiv i f

lemma dirVec_add {p m : ℕ} (v : Fin m → ZMod p) (f g : MvPolynomial (Fin m) (ZMod p)) :
    dirVec v (f + g) = dirVec v f + dirVec v g := by
  simp [dirVec, map_add, mul_add, Finset.sum_add_distrib]

lemma dirVec_C {p m : ℕ} (v : Fin m → ZMod p) (c : ZMod p) :
    dirVec v (C c) = 0 := by
  simp [dirVec]

lemma dirVec_C_mul {p m : ℕ} (v : Fin m → ZMod p) (c : ZMod p)
    (f : MvPolynomial (Fin m) (ZMod p)) :
    dirVec v (C c * f) = C c * dirVec v f := by
  simp only [dirVec, pderiv_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma dirVec_smul {p m : ℕ} (μ : ZMod p) (v : Fin m → ZMod p)
    (f : MvPolynomial (Fin m) (ZMod p)) :
    dirVec (μ • v) f = C μ * dirVec v f := by
  simp only [dirVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma dirVec_mul {p m : ℕ} (v : Fin m → ZMod p) (f g : MvPolynomial (Fin m) (ZMod p)) :
    dirVec v (f * g) = dirVec v f * g + f * dirVec v g := by
  simp only [dirVec, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

lemma dirVec_trunc {p m : ℕ} [Fact (Nat.Prime p)] (v : Fin m → ZMod p)
    (f : MvPolynomial (Fin m) (ZMod p)) :
    dirVec v (trunc p f) = trunc p (dirVec v f) := by
  simp only [dirVec, pderiv_trunc, trunc_sum, trunc_C_mul]

lemma dirVec_linForm {p m : ℕ} (v : Fin m → ZMod p) (u : Fin m → ZMod p) :
    dirVec v (linForm u) = C (∑ i : Fin m, u i * v i) := by
  simp only [dirVec, linForm, map_sum, pderiv_C_mul, pderiv_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, mul_comm]
  · intro j _ hji; simp [hji]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma dirVec_linSubst {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p))
    (v : Fin m → ZMod p) (g : MvPolynomial (Fin m) (ZMod p)) :
    dirVec v (linSubst M g) = linSubst M (dirVec (M.mulVec v) g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [dirVec_C]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, dirVec_add, ih₁, ih₂, dirVec_add, map_add]
  | mul_X f r ih =>
    rw [map_mul, linSubst_X, dirVec_mul, ih, dirVec_linForm, dirVec_mul, map_add, map_mul,
      map_mul, linSubst_X]
    congr 1
    congr 1
    have hr : dirVec (M.mulVec v) (X r) = C ((M.mulVec v) r) := by
      simp only [dirVec, pderiv_X]
      rw [Finset.sum_eq_single r]
      · simp [Pi.single_eq_same]
      · intro j _ hjr; simp [hjr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hr, linSubst_C]
    rfl

lemma dirVec_single {p m : ℕ} (j : Fin m) (f : MvPolynomial (Fin m) (ZMod p)) :
    dirVec (Pi.single j (1 : ZMod p)) f = pderiv j f := by
  dsimp [dirVec]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma dirDeriv_linSubst_general {p m : ℕ} (Φ B : Matrix (Fin m) (Fin m) (ZMod p)) (r : Fin m)
    (g : MvPolynomial (Fin m) (ZMod p)) :
    dirDeriv B r (linSubst Φ g) = linSubst Φ (dirDeriv (Φ * B) r g) := by
  have h1 : dirDeriv B r (linSubst Φ g) = dirVec (fun i => B i r) (linSubst Φ g) := rfl
  have h2 : dirDeriv (Φ * B) r g = dirVec (Φ.mulVec (fun i => B i r)) g := by
    simp only [dirDeriv, dirVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [h1, h2, dirVec_linSubst]

lemma coeff_dirVec_sq {p m : ℕ} (v : Fin m → ZMod p)
    (f : MvPolynomial (Fin m) (ZMod p)) (β : Fin m →₀ ℕ) :
    (dirVec v (dirVec v f)).coeff β =
      ∑ a : Fin m, ∑ b : Fin m,
        v a * v b *
          (((β a + 1 : ℕ) : ZMod p) *
            ((((β + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              f.coeff (β + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)))) := by
  simp only [dirVec, map_sum, pderiv_C_mul, coeff_sum, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeff_pderiv_clean, coeff_pderiv_clean]
  ring

/-- Key line-restriction lemma (Section 1): if `U = C c * trunc p (rowProd M)` (`c ≠ 0`, `M`
invertible, `p ≥ 5`) and `dirVec v (dirVec v U) = 0`, then `M.mulVec v` has at most one nonzero
coordinate. -/
lemma mulVec_at_most_one_nonzero_of_dirVec_sq_rowProd {p s : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (M : Matrix (Fin s) (Fin s) (ZMod p)) (hM : IsUnit M.det)
    (c : ZMod p) (hc : c ≠ 0) (v : Fin s → ZMod p)
    (hD2 : dirVec v (dirVec v (C c * trunc p (rowProd M))) = 0) :
    ∀ a b : Fin s, a ≠ b → M.mulVec v a = 0 ∨ M.mulVec v b = 0 := by
  let w : Fin s → ZMod p := M.mulVec v
  have h1 : dirVec v (dirVec v (trunc p (rowProd M))) = 0 := by
    rw [dirVec_C_mul, dirVec_C_mul] at hD2
    have hmul : C c⁻¹ * (C c * dirVec v (dirVec v (trunc p (rowProd M)))) = 0 := by
      rw [hD2, mul_zero]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hmul
    exact hmul
  rw [dirVec_trunc, dirVec_trunc, rowProd_eq_linSubst_stdProd, dirVec_linSubst, dirVec_linSubst] at h1
  have h2 : trunc p (dirVec w (dirVec w (stdProd p s))) = 0 := by
    have hinv := congrArg (fun f => trunc p (linSubst M⁻¹ f)) h1
    rw [map_zero, trunc_zero, trunc_linSubst_trunc] at hinv
    have hcomp : linSubst M⁻¹ (linSubst M (dirVec w (dirVec w (stdProd p s)))) =
        dirVec w (dirVec w (stdProd p s)) := by
      have := congrArg (fun φ => φ (dirVec w (dirVec w (stdProd p s)))) (linSubst_comp M⁻¹ M)
      simp only [AlgHom.comp_apply, Matrix.mul_nonsing_inv M hM, linSubst_one, AlgHom.id_apply] at this
      exact this
    rw [hcomp] at hinv
    exact hinv
  intro a b hab
  let ones : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin s => (1 : ℕ))
  let γ : Fin s →₀ ℕ := ones - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ)
  have hγ_apply : ∀ t : Fin s, γ t = if t = a ∨ t = b then 0 else 1 := by
    intro t
    have h1o : ones t = 1 := rfl
    simp only [γ, Finsupp.tsub_apply, h1o, Finsupp.single_apply]
    by_cases hta : t = a
    · subst hta; simp [hab]
    · by_cases htb : t = b
      · subst htb; simp [Ne.symm hab]
      · simp [hta, htb, Ne.symm hta, Ne.symm htb]
  have hγ_lt : ∀ t : Fin s, γ t < p := by
    intro t; rw [hγ_apply]; split_ifs <;> omega
  have hcoeff0 : (dirVec w (dirVec w (stdProd p s))).coeff γ = 0 := by
    have := congrArg (fun f => f.coeff γ) h2
    rw [coeff_trunc, mcoeff_zero, ite_eq_left_of_eq_true _ _ (eq_true hγ_lt)] at this
    exact this
  rw [coeff_dirVec_sq] at hcoeff0
  have heq_ones : ∀ x y : Fin s,
      (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ) = ones) ↔
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    constructor
    · intro heq
      have ha_val := congrArg (fun f => f a) heq
      have hb_val := congrArg (fun f => f b) heq
      have h1a : ones a = 1 := rfl
      have h1b : ones b = 1 := rfl
      simp only [Finsupp.add_apply, hγ_apply, h1a, h1b, true_or, or_true, ↓reduceIte, zero_add,
        Finsupp.single_apply] at ha_val hb_val
      by_cases hxa : x = a
      · have hxb : x ≠ b := fun h => hab (hxa.symm.trans h)
        simp only [hxb, ↓reduceIte, zero_add] at hb_val
        by_cases hyb : y = b
        · exact Or.inl ⟨hxa, hyb⟩
        · simp [hyb] at hb_val
      · simp only [hxa, ↓reduceIte, zero_add] at ha_val
        have hya : y = a := by
          by_contra h
          simp [h] at ha_val
        have hyb : y ≠ b := fun h => hab (hya.symm.trans h)
        simp only [hyb, ↓reduceIte, add_zero] at hb_val
        have hxb : x = b := by
          by_contra h
          simp [h] at hb_val
        exact Or.inr ⟨hxb, hya⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · subst x; subst y
        ext t
        have h1t : ones t = 1 := rfl
        simp only [Finsupp.add_apply, hγ_apply, h1t, Finsupp.single_apply]
        by_cases hta : t = a
        · subst hta; simp [hab, Ne.symm hab]
        · by_cases htb : t = b
          · subst htb; simp [hab, Ne.symm hab]
          · simp [hta, htb, Ne.symm hta, Ne.symm htb]
      · subst x; subst y
        ext t
        have h1t : ones t = 1 := rfl
        simp only [Finsupp.add_apply, hγ_apply, h1t, Finsupp.single_apply]
        by_cases hta : t = a
        · subst hta; simp [hab, Ne.symm hab]
        · by_cases htb : t = b
          · subst htb; simp [hab, Ne.symm hab]
          · simp [hta, htb, Ne.symm hta, Ne.symm htb]
  have hsum_val :
      (∑ x : Fin s, ∑ y : Fin s,
        w x * w y *
          (((γ x + 1 : ℕ) : ZMod p) *
            ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
              (stdProd p s).coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
      (2 : ZMod p) * (w a * w b) := by
    have hinner : ∀ x : Fin s,
        (∑ y : Fin s,
          w x * w y *
            (((γ x + 1 : ℕ) : ZMod p) *
              ((((γ + Finsupp.single x (1 : ℕ)) y + 1 : ℕ) : ZMod p) *
                (stdProd p s).coeff (γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ))))) =
        if x = a then w a * w b else if x = b then w b * w a else 0 := by
      intro x
      by_cases hxa : x = a
      · subst x
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single b]
        · have heq := (heq_ones a b).mpr (Or.inl ⟨rfl, rfl⟩)
          rw [heq, stdProd_eq_monomial, coeff_monomial]
          have hγa : γ a = 0 := by simp [hγ_apply]
          have hγb : (γ + Finsupp.single a (1 : ℕ)) b = 0 := by
            simp [Finsupp.add_apply, hγ_apply, Finsupp.single_eq_of_ne (Ne.symm hab)]
          rw [hγa, hγb]
          simp [ones]
        · intro y _ hyb
          have hne : γ + Finsupp.single a (1 : ℕ) + Finsupp.single y (1 : ℕ) ≠ ones := by
            intro heq
            rcases (heq_ones a y).mp heq with ⟨_, rfl⟩ | ⟨hba, _⟩
            · exact hyb rfl
            · exact hab hba
          rw [stdProd_eq_monomial, coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne.symm)]
          simp
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · by_cases hxb : x = b
        · subst x
          simp only [hxa, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · have heq := (heq_ones b a).mpr (Or.inr ⟨rfl, rfl⟩)
            rw [heq, stdProd_eq_monomial, coeff_monomial]
            have hγb : γ b = 0 := by simp [hγ_apply]
            have hγa : (γ + Finsupp.single b (1 : ℕ)) a = 0 := by
              simp [Finsupp.add_apply, hγ_apply, Finsupp.single_eq_of_ne hab]
            rw [hγb, hγa]
            simp [ones]
          · intro y _ hya
            have hne : γ + Finsupp.single b (1 : ℕ) + Finsupp.single y (1 : ℕ) ≠ ones := by
              intro heq
              rcases (heq_ones b y).mp heq with ⟨hba, _⟩ | ⟨_, rfl⟩
              · exact hab hba.symm
              · exact hya rfl
            rw [stdProd_eq_monomial, coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne.symm)]
            simp
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hxa, hxb, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro y _
          have hne : γ + Finsupp.single x (1 : ℕ) + Finsupp.single y (1 : ℕ) ≠ ones := by
            intro heq
            rcases (heq_ones x y).mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hxa rfl
            · exact hxb rfl
          rw [stdProd_eq_monomial, coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne.symm)]
          simp
    simp_rw [hinner]
    rw [Finset.sum_eq_add a b hab]
    · simp only [↓reduceIte, hab.symm]; ring
    · intro x _ ⟨hxa, hxb⟩; simp [hxa, hxb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum_val] at hcoeff0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  exact mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left h2ne)

/-- Any `k + 1` vectors in `Fin k → ZMod p` are linearly dependent. -/
lemma exists_nontrivial_linDep_succ {p k : ℕ} [Fact (Nat.Prime p)]
    (f : Fin (k + 1) → (Fin k → ZMod p)) :
    ∃ c : Fin (k + 1) → ZMod p, (∃ i, c i ≠ 0) ∧ ∑ i : Fin (k + 1), c i • f i = 0 := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ i, c i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    exact hno c hex hc
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- If an invertible `s × s` matrix `M` has at most one nonzero entry in every column,
then `trunc p (rowProd M) = C d * stdProd p s` for some scalar `d`. -/
lemma monomial_matrix_rowProd {p s : ℕ} [Fact (Nat.Prime p)]
    (M : Matrix (Fin s) (Fin s) (ZMod p)) (hM : IsUnit M.det)
    (hcol : ∀ j : Fin s, ∀ a b : Fin s, a ≠ b → M a j = 0 ∨ M b j = 0) :
    ∃ d : ZMod p, trunc p (rowProd M) = C d * stdProd p s := by
  classical
  have hcol_ne : ∀ j : Fin s, ∃ a : Fin s, M a j ≠ 0 := by
    intro j
    by_contra hall; push Not at hall
    let ej : Fin s → ZMod p := Pi.single j (1 : ZMod p)
    have h0 : M.mulVec ej = 0 := by
      ext a; simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply, hall a]
    have h1 := congrArg (M⁻¹.mulVec) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h10 := congrFun h1 j
    simp [ej] at h10
  let σ : Fin s → Fin s := fun j => Classical.choose (hcol_ne j)
  have hσ_ne : ∀ j : Fin s, M (σ j) j ≠ 0 := fun j => Classical.choose_spec (hcol_ne j)
  have hσ_only : ∀ j a : Fin s, a ≠ σ j → M a j = 0 := fun j a ha =>
    (hcol j a (σ j) ha).resolve_right (hσ_ne j)
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ heq
    by_contra hne
    let v : Fin s → ZMod p := M (σ j₂) j₂ • Pi.single j₁ (1 : ZMod p) - M (σ j₁) j₁ • Pi.single j₂ (1 : ZMod p)
    have hMv : M.mulVec v = 0 := by
      ext a
      simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Pi.zero_apply]
      have hsum : ∑ k : Fin s, M a k * (M (σ j₂) j₂ * (if k = j₁ then 1 else 0) -
          M (σ j₁) j₁ * (if k = j₂ then 1 else 0)) =
          M a j₁ * M (σ j₂) j₂ - M a j₂ * M (σ j₁) j₁ := by
        rw [Finset.sum_eq_add j₁ j₂ hne]
        · simp [hne, Ne.symm hne]; ring
        · intro k _ ⟨hk1, hk2⟩; simp [hk1, hk2]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum]
      by_cases ha : a = σ j₁
      · subst a; rw [heq]; ring
      · have ha2 : a ≠ σ j₂ := by rwa [← heq]
        rw [hσ_only j₁ a ha, hσ_only j₂ a ha2]; ring
    have hv0 : v = 0 := by
      have h1 := congrArg (M⁻¹.mulVec) hMv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hv1 := congrFun hv0 j₁
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hv1
    exact hσ_ne j₂ hv1
  let eσ : Fin s ≃ Fin s := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hrow_eq : ∀ i : Fin s, linForm (fun j => M i j) = C (M i (eσ.symm i)) * X (eσ.symm i) := by
    intro i
    dsimp [linForm]
    rw [Finset.sum_eq_single (eσ.symm i)]
    · intro j _ hj
      have hne : i ≠ σ j := by
        intro heq
        apply hj
        exact eσ.injective (by simpa [eσ] using heq.symm)
      rw [hσ_only j i hne, map_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨∏ i : Fin s, M i (eσ.symm i), ?_⟩
  have hprod_eq : rowProd M = C (∏ i : Fin s, M i (eσ.symm i)) * stdProd p s := by
    dsimp [rowProd, stdProd]
    simp_rw [hrow_eq]
    rw [Finset.prod_mul_distrib, map_prod]
    congr 1
    exact Fintype.prod_equiv eσ.symm (fun i => X (eσ.symm i)) (fun j => X j) (fun _ => rfl)
  rw [hprod_eq, trunc_C_mul, trunc_stdProd_eq_self]

/-- Computing the two key coefficients of a split lift polynomial `P` on `Fin (s' + 1)`. -/
lemma split_rowProd_two_coeffs {p s' : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (l₀ : Fin s') (c_slope : Fin s' → ZMod p) (a b lam : ZMod p) :
    let x' : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      X (Fin.last s') - ∑ h ∈ Finset.univ.erase l₀, C (c_slope h) * X (Fin.castSucc h)
    let Z : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∏ h ∈ Finset.univ.erase l₀, X (Fin.castSucc h)
    let P : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      C lam * trunc p ((x' - C a * X (Fin.castSucc l₀)) * (x' - C b * X (Fin.castSucc l₀)) * Z)
    let oneA : Fin (s' + 1) →₀ ℕ := ∑ h : Fin s', Finsupp.single (Fin.castSucc h) (1 : ℕ)
    P.coeff (oneA + Finsupp.single (Fin.castSucc l₀) (1 : ℕ)) = lam * (a * b) ∧
    P.coeff (oneA + Finsupp.single (Fin.last s') (1 : ℕ)) = -(lam * (a + b)) := by
  intro x' Z P oneA
  have honeA_eval : ∀ t : Fin (s' + 1),
      oneA t = if t = Fin.last s' then 0 else 1 := by
    intro t
    have hsum_eval : ∀ (T : Finset (Fin s')),
        (∑ h ∈ T, Finsupp.single (Fin.castSucc h) (1 : ℕ)) t =
        ∑ h ∈ T, (Finsupp.single (Fin.castSucc h) (1 : ℕ)) t := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert u T hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, Finsupp.add_apply, ih]
    dsimp [oneA]
    rw [hsum_eval]
    refine Fin.lastCases ?_ ?_ t
    · simp only [↓reduceIte]
      apply Finset.sum_eq_zero
      intro h _
      exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h).symm
    · intro h₀
      simp only [Fin.castSucc_ne_last h₀, ↓reduceIte]
      rw [Finset.sum_eq_single h₀]
      · simp
      · intro h _ hh₀
        exact Finsupp.single_eq_of_ne (fun heq => hh₀ (Fin.castSucc_injective s' heq).symm)
      · intro h; exact False.elim (h (Finset.mem_univ _))
  let zExp : Fin (s' + 1) →₀ ℕ := ∑ h ∈ Finset.univ.erase l₀, Finsupp.single (Fin.castSucc h) (1 : ℕ)
  have hZ_eq : Z = monomial zExp (1 : ZMod p) := by
    dsimp [Z, zExp]
    have hprod_mon : ∀ (T : Finset (Fin s')),
        (∏ h ∈ T, (X (Fin.castSucc h) : MvPolynomial (Fin (s' + 1)) (ZMod p))) =
        monomial (∑ h ∈ T, Finsupp.single (Fin.castSucc h) (1 : ℕ)) (1 : ZMod p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert u T hu ih =>
        rw [Finset.prod_insert hu, Finset.sum_insert hu, ih, X, monomial_mul_monomial, one_mul]
    exact hprod_mon (Finset.univ.erase l₀)
  have honeA_split : oneA = zExp + Finsupp.single (Fin.castSucc l₀) (1 : ℕ) := by
    dsimp [oneA, zExp]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
    exact add_comm _ _
  have hx'_sq_coeff : ∀ β : Fin (s' + 1) →₀ ℕ,
      (∀ h ∈ Finset.univ.erase l₀, β (Fin.castSucc h) = 0) →
      (x' * x').coeff β = if β = Finsupp.single (Fin.last s') (2 : ℕ) then 1 else 0 := by
    intro β hβ0
    let R : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∑ h ∈ Finset.univ.erase l₀, C (c_slope h) * X (Fin.castSucc h)
    have hR_coeff : ∀ α : Fin (s' + 1) →₀ ℕ,
        R.coeff α ≠ 0 → ∃ h ∈ Finset.univ.erase l₀, α (Fin.castSucc h) ≥ 1 := by
      intro α hne
      dsimp [R] at hne
      rw [coeff_sum] at hne
      have hex : ∃ h ∈ Finset.univ.erase l₀, (C (c_slope h) * X (Fin.castSucc h)).coeff α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (Finset.sum_eq_zero hall)
      rcases hex with ⟨h, hh, hch⟩
      rw [coeff_C_mul, coeff_X] at hch
      by_cases heq : Finsupp.single (Fin.castSucc h) (1 : ℕ) = α
      · subst α; exact ⟨h, hh, by simp⟩
      · simp [heq] at hch
    have hprod_R_zero : ∀ f : MvPolynomial (Fin (s' + 1)) (ZMod p), (R * f).coeff β = 0 := by
      intro f
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro uv huv
      by_cases h1 : R.coeff uv.1 = 0
      · simp [h1]
      · rcases hR_coeff uv.1 h1 with ⟨h, hh, hge⟩
        have hsum := congrArg (fun g => g (Fin.castSucc h)) (Finset.mem_antidiagonal.mp huv)
        rw [Finsupp.add_apply, hβ0 h hh] at hsum
        omega
    have hexpand : x' * x' = X (Fin.last s') * X (Fin.last s') -
        R * (2 * X (Fin.last s') - R) := by
      dsimp [x', R]; ring
    rw [hexpand, coeff_sub, hprod_R_zero, sub_zero]
    have hXX : (X (Fin.last s') : MvPolynomial (Fin (s' + 1)) (ZMod p)) * X (Fin.last s') =
        monomial (Finsupp.single (Fin.last s') (2 : ℕ)) (1 : ZMod p) := by
      rw [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hXX, coeff_monomial]
    by_cases heq : β = Finsupp.single (Fin.last s') (2 : ℕ)
    · subst β; simp
    · simp [heq, Ne.symm heq]
  have hx'_coeff : ∀ β : Fin (s' + 1) →₀ ℕ,
      (∀ h ∈ Finset.univ.erase l₀, β (Fin.castSucc h) = 0) →
      x'.coeff β = if β = Finsupp.single (Fin.last s') (1 : ℕ) then 1 else 0 := by
    intro β hβ0
    dsimp [x']
    rw [coeff_X, coeff_sum]
    have hsum0 : ∑ h ∈ Finset.univ.erase l₀, (C (c_slope h) * X (Fin.castSucc h)).coeff β = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      rw [coeff_C_mul, coeff_X]
      split_ifs with heq
      · exfalso
        have := congrArg (fun g => g (Fin.castSucc h)) heq
        rw [Finsupp.single_eq_same, hβ0 h hh] at this
        omega
      · simp
    rw [hsum0, sub_zero]
    by_cases heq : β = Finsupp.single (Fin.last s') (1 : ℕ)
    · subst β; simp
    · simp [heq, Ne.symm heq]
  have hQ_eq : (x' - C a * X (Fin.castSucc l₀)) * (x' - C b * X (Fin.castSucc l₀)) =
      x' * x' - C (a + b) * (x' * X (Fin.castSucc l₀)) +
        C (a * b) * monomial (Finsupp.single (Fin.castSucc l₀) (2 : ℕ)) (1 : ZMod p) := by
    have hsq : (X (Fin.castSucc l₀) : MvPolynomial (Fin (s' + 1)) (ZMod p)) * X (Fin.castSucc l₀) =
        monomial (Finsupp.single (Fin.castSucc l₀) (2 : ℕ)) (1 : ZMod p) := by
      rw [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [← hsq, map_add, map_mul]
    ring
  have hlt1 : ∀ t : Fin (s' + 1), (oneA + Finsupp.single (Fin.castSucc l₀) (1 : ℕ)) t < p := by
    intro t
    rw [Finsupp.add_apply, honeA_eval]
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  have hlt2 : ∀ t : Fin (s' + 1), (oneA + Finsupp.single (Fin.last s') (1 : ℕ)) t < p := by
    intro t
    rw [Finsupp.add_apply, honeA_eval]
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  constructor
  · dsimp [P]
    rw [coeff_C_mul, coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hlt1), hZ_eq, mul_comm _ (monomial zExp 1)]
    have hexp_eq : oneA + Finsupp.single (Fin.castSucc l₀) (1 : ℕ) =
        zExp + Finsupp.single (Fin.castSucc l₀) (2 : ℕ) := by
      rw [honeA_split, add_assoc, ← Finsupp.single_add]
    rw [hexp_eq, coeff_monomial_mul', one_mul]
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
    rw [hQ_eq, mcoeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_monomial]
    have h0_off : ∀ h ∈ Finset.univ.erase l₀, (Finsupp.single (Fin.castSucc l₀) (2 : ℕ)) (Fin.castSucc h) = 0 := by
      intro h hh
      have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
      exact Finsupp.single_eq_of_ne (fun heq => hhl (Fin.castSucc_injective s' heq))
    rw [hx'_sq_coeff _ h0_off]
    have hne_last : Finsupp.single (Fin.castSucc l₀) (2 : ℕ) ≠ Finsupp.single (Fin.last s') (2 : ℕ) := by
      intro heq
      have := congrArg (fun g => g (Fin.last s')) heq
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last l₀).symm] at this
      omega
    have hmid0 : (x' * X (Fin.castSucc l₀)).coeff (Finsupp.single (Fin.castSucc l₀) (2 : ℕ)) = 0 := by
      rw [mul_comm, X]
      have hsplit2 : Finsupp.single (Fin.castSucc l₀) (2 : ℕ) =
          Finsupp.single (Fin.castSucc l₀) (1 : ℕ) + Finsupp.single (Fin.castSucc l₀) (1 : ℕ) := by
        rw [← Finsupp.single_add]
      rw [hsplit2, coeff_monomial_mul', one_mul]
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
      have h0_off1 : ∀ h ∈ Finset.univ.erase l₀, (Finsupp.single (Fin.castSucc l₀) (1 : ℕ)) (Fin.castSucc h) = 0 := by
        intro h hh
        have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
        exact Finsupp.single_eq_of_ne (fun heq => hhl (Fin.castSucc_injective s' heq))
      rw [hx'_coeff _ h0_off1]
      have hne_l : Finsupp.single (Fin.castSucc l₀) (1 : ℕ) ≠ Finsupp.single (Fin.last s') (1 : ℕ) := by
        intro heq
        have := congrArg (fun g => g (Fin.last s')) heq
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last l₀).symm] at this
        omega
      simp [hne_l]
    simp [hne_last, hmid0]
  · dsimp [P]
    rw [coeff_C_mul, coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hlt2), hZ_eq, mul_comm _ (monomial zExp 1)]
    have hexp_eq : oneA + Finsupp.single (Fin.last s') (1 : ℕ) =
        zExp + (Finsupp.single (Fin.castSucc l₀) (1 : ℕ) + Finsupp.single (Fin.last s') (1 : ℕ)) := by
      rw [honeA_split, add_assoc]
    rw [hexp_eq, coeff_monomial_mul', one_mul]
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
    rw [hQ_eq, mcoeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_monomial]
    let β2 : Fin (s' + 1) →₀ ℕ := Finsupp.single (Fin.castSucc l₀) (1 : ℕ) + Finsupp.single (Fin.last s') (1 : ℕ)
    have h0_off : ∀ h ∈ Finset.univ.erase l₀, β2 (Fin.castSucc h) = 0 := by
      intro h hh
      have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
      simp only [β2, Finsupp.add_apply]
      rw [Finsupp.single_eq_of_ne (fun heq => hhl (Fin.castSucc_injective s' heq)),
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h), add_zero]
    change lam * ((x' * x').coeff β2 - (a + b) * (x' * X (Fin.castSucc l₀)).coeff β2 +
      a * b * if Finsupp.single (Fin.castSucc l₀) (2 : ℕ) = β2 then 1 else 0) = -(lam * (a + b))
    rw [hx'_sq_coeff β2 h0_off]
    have hne1 : β2 ≠ Finsupp.single (Fin.last s') (2 : ℕ) := by
      intro heq
      have := congrArg (fun g => g (Fin.castSucc l₀)) heq
      simp only [β2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last l₀)] at this
      omega
    have hne2 : Finsupp.single (Fin.castSucc l₀) (2 : ℕ) ≠ β2 := by
      intro heq
      have := congrArg (fun g => g (Fin.last s')) heq
      simp only [β2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last l₀).symm] at this
      omega
    have hmid1 : (x' * X (Fin.castSucc l₀)).coeff β2 = 1 := by
      rw [mul_comm, X]
      dsimp [β2]
      rw [coeff_monomial_mul', one_mul]
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
      have h0_off' : ∀ h ∈ Finset.univ.erase l₀, (Finsupp.single (Fin.last s') (1 : ℕ)) (Fin.castSucc h) = 0 := by
        intro h _
        exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last h)
      rw [hx'_coeff _ h0_off']
      simp
    simp only [hne1, hne2, hmid1, ↓reduceIte]
    ring

/-- Explicit dual row product for a split lift matrix `W` on `Fin (s' + 1)`. -/
lemma split_lift_rowProd_eq {p s' : ℕ} [Fact (Nat.Prime p)]
    (l₀ : Fin s') (c_slope : Fin s' → ZMod p) (a b : ZMod p) (hab : a ≠ b) :
    let W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t col =>
      Fin.lastCases
        (if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then b else 0)
        (fun h =>
          if h = l₀ then (if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then a else 0)
          else (if t = Fin.castSucc h then 1 else if t = Fin.last s' then c_slope h else 0))
        col)
    let x' : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      X (Fin.last s') - ∑ h ∈ Finset.univ.erase l₀, C (c_slope h) * X (Fin.castSucc h)
    let Z : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∏ h ∈ Finset.univ.erase l₀, X (Fin.castSucc h)
    ∃ M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p),
      M * W = 1 ∧ W * M = 1 ∧ IsUnit M.det ∧
      ∃ κ : ZMod p, κ ≠ 0 ∧
        rowProd M = C κ * ((x' - C a * X (Fin.castSucc l₀)) * (x' - C b * X (Fin.castSucc l₀)) * Z) := by
  intro W x' Z
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun row t =>
    Fin.lastCases
      (Fin.lastCases (b - a)⁻¹ (fun h => if h = l₀ then (b - a)⁻¹ * (-a) else (b - a)⁻¹ * (-c_slope h)) t)
      (fun r =>
        if r = l₀ then
          Fin.lastCases (a - b)⁻¹ (fun h => if h = l₀ then (a - b)⁻¹ * (-b) else (a - b)⁻¹ * (-c_slope h)) t
        else if t = Fin.castSucc r then 1 else 0)
      row)
  have hMW : M * W = 1 := by
    ext row col
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ row
    · refine Fin.lastCases ?_ ?_ col
      · simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte]
        rw [Finset.sum_eq_single l₀]
        · simp only [↓reduceIte, (Fin.castSucc_ne_last l₀).symm]
          have : (b - a)⁻¹ * -a * 1 + (b - a)⁻¹ * b = (b - a)⁻¹ * (b - a) := by ring
          rw [this, inv_mul_cancel₀ hba]
        · intro h _ hhl
          have hne : Fin.castSucc h ≠ Fin.castSucc l₀ := fun heq => hhl (Fin.castSucc_injective s' heq)
          simp [hne, Fin.castSucc_ne_last h]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro c
        simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          (Fin.castSucc_ne_last c).symm, ↓reduceIte]
        by_cases hcl : c = l₀
        · subst c
          simp only [↓reduceIte, (Fin.castSucc_ne_last l₀).symm]
          rw [Finset.sum_eq_single l₀]
          · simp only [↓reduceIte]; ring
          · intro h _ hhl
            have hne : Fin.castSucc h ≠ Fin.castSucc l₀ := fun heq => hhl (Fin.castSucc_injective s' heq)
            simp [hne, Fin.castSucc_ne_last h]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hcl, ↓reduceIte]
          rw [Finset.sum_eq_single c]
          · simp only [hcl, ↓reduceIte]; ring
          · intro h _ hhc
            have hne : Fin.castSucc h ≠ Fin.castSucc c := fun heq => hhc (Fin.castSucc_injective s' heq)
            simp [hne, Fin.castSucc_ne_last h]
          · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro r
      by_cases hrl : r = l₀
      · subst r
        refine Fin.lastCases ?_ ?_ col
        · simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
            Fin.castSucc_ne_last, ↓reduceIte]
          rw [Finset.sum_eq_single l₀]
          · simp only [↓reduceIte, (Fin.castSucc_ne_last l₀).symm]; ring
          · intro h _ hhl
            have hne : Fin.castSucc h ≠ Fin.castSucc l₀ := fun heq => hhl (Fin.castSucc_injective s' heq)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro c
          simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte]
          by_cases hcl : c = l₀
          · subst c
            simp only [↓reduceIte, (Fin.castSucc_ne_last l₀).symm]
            rw [Finset.sum_eq_single l₀]
            · simp only [↓reduceIte]
              have : (a - b)⁻¹ * -b * 1 + (a - b)⁻¹ * a = (a - b)⁻¹ * (a - b) := by ring
              rw [this, inv_mul_cancel₀ hab']
            · intro h _ hhl
              have hne : Fin.castSucc h ≠ Fin.castSucc l₀ := fun heq => hhl (Fin.castSucc_injective s' heq)
              simp [hne, Fin.castSucc_ne_last h]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · have hne : Fin.castSucc l₀ ≠ Fin.castSucc c := fun heq => hcl (Fin.castSucc_injective s' heq).symm
            simp only [hcl, hne, ↓reduceIte, (Fin.castSucc_ne_last c).symm]
            rw [Finset.sum_eq_single c]
            · simp only [hcl, ↓reduceIte]; ring
            · intro h _ hhc
              have hne' : Fin.castSucc h ≠ Fin.castSucc c := fun heq => hhc (Fin.castSucc_injective s' heq)
              simp [hne', Fin.castSucc_ne_last h]
            · intro h; exact False.elim (h (Finset.mem_univ _))
      · refine Fin.lastCases ?_ ?_ col
        · simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, hrl,
            Fin.castSucc_ne_last, (Fin.castSucc_ne_last r).symm, ↓reduceIte]
          rw [Finset.sum_eq_single r]
          · have hne : Fin.castSucc r ≠ Fin.castSucc l₀ := fun heq => hrl (Fin.castSucc_injective s' heq)
            simp [hne]
          · intro h _ hhr
            have hne : Fin.castSucc h ≠ Fin.castSucc r := fun heq => hhr (Fin.castSucc_injective s' heq)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro c
          simp only [M, W, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, hrl,
            (Fin.castSucc_ne_last r).symm, ↓reduceIte]
          rw [Finset.sum_eq_single r]
          · by_cases hcl : c = l₀
            · subst c
              have hne : Fin.castSucc r ≠ Fin.castSucc l₀ := fun heq => hrl (Fin.castSucc_injective s' heq)
              simp [hne, Fin.castSucc_ne_last r]
            · by_cases hrc : r = c
              · subst c; simp [hrl]
              · have hne : Fin.castSucc r ≠ Fin.castSucc c := fun heq => hrc (Fin.castSucc_injective s' heq)
                simp [hcl, hne, Fin.castSucc_ne_last r]
          · intro h _ hhr
            have hne : Fin.castSucc h ≠ Fin.castSucc r := fun heq => hhr (Fin.castSucc_injective s' heq)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
  have hMdet : IsUnit M.det :=
    isUnit_iff_exists_inv.mpr ⟨W.det, by rw [← Matrix.det_mul, hMW, Matrix.det_one]⟩
  have hW_eq : W = M⁻¹ := by
    calc W = 1 * W := (Matrix.one_mul W).symm
      _ = (M⁻¹ * M) * W := by rw [Matrix.nonsing_inv_mul M hMdet]
      _ = M⁻¹ * (M * W) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ := by rw [hMW, Matrix.mul_one]
  have hWM : W * M = 1 := by rw [hW_eq, Matrix.nonsing_inv_mul M hMdet]
  refine ⟨M, hMW, hWM, hMdet, (a - b)⁻¹ * (b - a)⁻¹, mul_ne_zero (inv_ne_zero hab') (inv_ne_zero hba), ?_⟩
  dsimp [rowProd]
  rw [Fin.prod_univ_castSucc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  have hrow_last : linForm (fun t => M (Fin.last s') t) = C (b - a)⁻¹ * (x' - C a * X (Fin.castSucc l₀)) := by
    dsimp [linForm, x']
    rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
    simp only [M, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte]
    have hsum_er : ∑ h ∈ Finset.univ.erase l₀, C ((if h = l₀ then (b - a)⁻¹ * -a else (b - a)⁻¹ * -c_slope h)) *
        X (Fin.castSucc h) =
        -(C (b - a)⁻¹ * ∑ h ∈ Finset.univ.erase l₀, C (c_slope h) * X (Fin.castSucc h)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
      simp only [hhl, ↓reduceIte, map_mul, map_neg]
      ring
    rw [hsum_er, map_mul, map_neg]
    ring
  have hrow_l₀ : linForm (fun t => M (Fin.castSucc l₀) t) = C (a - b)⁻¹ * (x' - C b * X (Fin.castSucc l₀)) := by
    dsimp [linForm, x']
    rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
    simp only [M, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte]
    have hsum_er : ∑ h ∈ Finset.univ.erase l₀, C ((if h = l₀ then (a - b)⁻¹ * -b else (a - b)⁻¹ * -c_slope h)) *
        X (Fin.castSucc h) =
        -(C (a - b)⁻¹ * ∑ h ∈ Finset.univ.erase l₀, C (c_slope h) * X (Fin.castSucc h)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
      simp only [hhl, ↓reduceIte, map_mul, map_neg]
      ring
    rw [hsum_er, map_mul, map_neg]
    ring
  have hrow_other : ∀ h ∈ Finset.univ.erase l₀,
      linForm (fun t => M (Fin.castSucc h) t) = X (Fin.castSucc h) := by
    intro h hh
    have hhl : h ≠ l₀ := (Finset.mem_erase.mp hh).1
    dsimp [linForm]
    rw [Finset.sum_eq_single (Fin.castSucc h)]
    · simp [M, hhl]
    · intro t _ hth
      simp [M, hhl, hth]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hrow_last, hrow_l₀, Finset.prod_congr rfl hrow_other]
  dsimp [Z]
  rw [map_mul]
  ring

/-- Helper: restrict a polynomial supported on `Set.range g` (`g : Fin k → Fin m` injective)
to `Fin k`, transferring `dirVec` annihilation directly. -/
lemma restrict_dirVec_sq_eq_zero {p m k : ℕ}
    (g : Fin k → Fin m) (hg : Function.Injective g)
    (F : MvPolynomial (Fin m) (ZMod p))
    (hsupp : ∀ β ∈ F.support, ∀ i : Fin m, i ∉ Set.range g → β i = 0)
    (v : Fin m → ZMod p) (hD2 : dirVec v (dirVec v F) = 0) :
    let restrictExp : (Fin m →₀ ℕ) → (Fin k →₀ ℕ) := fun β =>
      Finsupp.equivFunOnFinite.symm (fun t => β (g t))
    let F' : MvPolynomial (Fin k) (ZMod p) :=
      ∑ β ∈ F.support, monomial (restrictExp β) (F.coeff β)
    dirVec (fun t => v (g t)) (dirVec (fun t => v (g t)) F') = 0 := by
  classical
  intro restrictExp F'
  have hmap_restrict : ∀ β ∈ F.support, Finsupp.mapDomain g (restrictExp β) = β := by
    intro β hβ
    ext i
    by_cases hi : i ∈ Set.range g
    · rcases hi with ⟨t, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective hg]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi, hsupp β hβ i hi]
  have hF'_coeff : ∀ γ : Fin k →₀ ℕ, F'.coeff γ = F.coeff (Finsupp.mapDomain g γ) := by
    intro γ
    dsimp [F']
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    by_cases hmem : Finsupp.mapDomain g γ ∈ F.support
    · rw [Finset.sum_eq_single (Finsupp.mapDomain g γ)]
      · have heq : restrictExp (Finsupp.mapDomain g γ) = γ := by
          ext t; simp [restrictExp, Finsupp.mapDomain_apply_of_injective hg]
        simp [heq]
      · intro β hβ hne
        have hneq : restrictExp β ≠ γ := by
          intro heq; apply hne; rw [← heq, hmap_restrict β hβ]
        simp [hneq]
      · intro h; exact False.elim (h hmem)
    · have hz : F.coeff (Finsupp.mapDomain g γ) = 0 := by simpa [mem_support_iff] using hmem
      rw [hz]
      apply Finset.sum_eq_zero
      intro β hβ
      split_ifs with heq
      · exfalso; apply hmem; rw [← heq, hmap_restrict β hβ]; exact hβ
      · rfl
  ext γ
  rw [coeff_dirVec_sq, mcoeff_zero]
  have hfull := congrArg (fun f => f.coeff (Finsupp.mapDomain g γ)) hD2
  rw [coeff_dirVec_sq, mcoeff_zero] at hfull
  rw [← hfull]
  have hzero_out : ∀ a b : Fin m, (a ∉ Set.range g ∨ b ∉ Set.range g) →
      F.coeff (Finsupp.mapDomain g γ + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) = 0 := by
    intro a b hab
    by_contra hnz
    have hzo := hsupp _ (mem_support_iff.mpr hnz)
    rcases hab with ha | hb
    · have := hzo a ha; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
    · have := hzo b hb; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
  let S : Finset (Fin m) := Finset.univ.image g
  have hmemS : ∀ i : Fin m, i ∈ S ↔ i ∈ Set.range g := by
    intro i; simp [S]
  have hsum_outer :
      (∑ a : Fin m, ∑ b : Fin m,
        v a * v b *
          ((((Finsupp.mapDomain g γ) a + 1 : ℕ) : ZMod p) *
            (((((Finsupp.mapDomain g γ) + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              F.coeff (Finsupp.mapDomain g γ + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
      ∑ t₁ : Fin k, ∑ t₂ : Fin k,
        v (g t₁) * v (g t₂) *
          ((((Finsupp.mapDomain g γ) (g t₁) + 1 : ℕ) : ZMod p) *
            (((((Finsupp.mapDomain g γ) + Finsupp.single (g t₁) (1 : ℕ)) (g t₂) + 1 : ℕ) : ZMod p) *
              F.coeff (Finsupp.mapDomain g γ + Finsupp.single (g t₁) (1 : ℕ) + Finsupp.single (g t₂) (1 : ℕ)))) := by
    trans (∑ a ∈ S, ∑ b ∈ S,
        v a * v b *
          ((((Finsupp.mapDomain g γ) a + 1 : ℕ) : ZMod p) *
            (((((Finsupp.mapDomain g γ) + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              F.coeff (Finsupp.mapDomain g γ + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)))))
    · rw [← Finset.sum_subset (Finset.subset_univ S)]
      · apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro b _ hb
        rw [hzero_out a b (Or.inr (by rwa [← hmemS]))]; simp
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        rw [hzero_out a b (Or.inl (by rwa [← hmemS]))]; simp
    · symm
      refine Finset.sum_bij (fun t₁ _ => g t₁) (fun t₁ _ => Finset.mem_image_of_mem g (Finset.mem_univ _))
        (fun t₁ _ t₂ _ h => hg h) (fun a ha => by rcases Finset.mem_image.mp ha with ⟨t₁, _, rfl⟩; exact ⟨t₁, Finset.mem_univ _, rfl⟩) ?_
      intro t₁ _
      refine Finset.sum_bij (fun t₂ _ => g t₂) (fun t₂ _ => Finset.mem_image_of_mem g (Finset.mem_univ _))
        (fun t₂ _ t₃ _ h => hg h) (fun b hb => by rcases Finset.mem_image.mp hb with ⟨t₂, _, rfl⟩; exact ⟨t₂, Finset.mem_univ _, rfl⟩) ?_
      intro t₂ _
      rfl
  rw [hsum_outer]
  apply Finset.sum_congr rfl
  intro t₁ _
  apply Finset.sum_congr rfl
  intro t₂ _
  have h1 : (Finsupp.mapDomain g γ) (g t₁) = γ t₁ := Finsupp.mapDomain_apply_of_injective hg γ t₁
  have h2 : (Finsupp.mapDomain g γ + Finsupp.single (g t₁) (1 : ℕ)) (g t₂) =
      (γ + Finsupp.single t₁ (1 : ℕ)) t₂ := by
    simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hg]
    by_cases ht : t₂ = t₁
    · subst ht; simp
    · have hne : g t₂ ≠ g t₁ := fun h => ht (hg h)
      simp [Finsupp.single_eq_of_ne ht, Finsupp.single_eq_of_ne hne]
  have h3 : Finsupp.mapDomain g (γ + Finsupp.single t₁ (1 : ℕ) + Finsupp.single t₂ (1 : ℕ)) =
      Finsupp.mapDomain g γ + Finsupp.single (g t₁) (1 : ℕ) + Finsupp.single (g t₂) (1 : ℕ) := by
    simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rw [h1, h2, hF'_coeff, h3]

/-- Helper: every column of an invertible `k × k` matrix `W` whose columns contain
all `B_{g, r}` (up to scalar) must be hit by at least one column `r : Fin m`. -/
lemma every_line_hit_of_spanning_cols {p m k : ℕ} [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hB : IsUnit B.det)
    (g : Fin k → Fin m) (hg : Function.Injective g)
    (W : Matrix (Fin k) (Fin k) (ZMod p)) (hW : IsUnit W.det)
    (hline : ∀ r : Fin m, (fun t => B (g t) r) = 0 ∨
      ∃ a : Fin k, ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => B (g t) r) = μ • (fun t => W t a)) :
    ∀ a : Fin k, ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => B (g t) r) = μ • (fun t => W t a) := by
  intro a
  by_contra hno
  push Not at hno
  let u : Fin k → ZMod p := fun t => W⁻¹ a t
  have hu_ne : ∃ t : Fin k, u t ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : (W⁻¹ * W) a a = 0 := by
      rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro t _; simp [u, hall t]
    rw [Matrix.nonsing_inv_mul W hW, Matrix.one_apply_eq] at h1
    exact one_ne_zero h1
  let v : Fin m → ZMod p := fun i =>
    if h : ∃ t : Fin k, g t = i then u (Classical.choose h) else 0
  have hv_g : ∀ t : Fin k, v (g t) = u t := by
    intro t
    have hex : ∃ t' : Fin k, g t' = g t := ⟨t, rfl⟩
    have hch : Classical.choose hex = t := hg (Classical.choose_spec hex)
    simp only [v, hex, ↓reduceDIte, hch]
  have hvB : Matrix.vecMul v B = 0 := by
    ext r
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    let S : Finset (Fin m) := Finset.univ.image g
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_image (fun t₁ _ t₂ _ h => hg h)]
      simp_rw [hv_g]
      rcases hline r with h0 | ⟨b, μ, hμ, hcol⟩
      · apply Finset.sum_eq_zero
        intro t _
        have h0t := congrFun h0 t
        simp [h0t]
      · have hba : b ≠ a := by
          intro heq; subst b; exact hno r μ hμ hcol
        have hsum : ∑ t : Fin k, u t * B (g t) r = μ * (W⁻¹ * W) a b := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          have ht := congrFun hcol t
          simp only [Pi.smul_apply, smul_eq_mul] at ht
          rw [ht]; dsimp [u]; ring
        rw [hsum, Matrix.nonsing_inv_mul W hW, Matrix.one_apply_ne hba.symm, mul_zero]
    · intro i _ hi
      have hnot : ¬ ∃ t : Fin k, g t = i := by
        rintro ⟨t, rfl⟩; exact hi (Finset.mem_image_of_mem g (Finset.mem_univ t))
      simp [v, hnot]
  have hv0 : v = 0 := by
    have h1 := congrArg (fun w => Matrix.vecMul w B⁻¹) hvB
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hB, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  rcases hu_ne with ⟨t, ht⟩
  have := congrFun hv0 (g t)
  rw [hv_g t, Pi.zero_apply] at this
  exact ht this

/-- Helper for Case 2: exclude a split lift in the normalized `B'` coordinates where every column
restricted to `A` (`gA : Fin s' → Fin m`) is either `0` or a scalar multiple of a standard basis
vector `Pi.single h 1`. -/
lemma no_split_lift_in_normalized_coords {p m s' : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (A : Finset (Fin m)) (gA : Fin s' → Fin m) (hgA : Function.Injective gA)
    (hgA_mem : ∀ h : Fin s', gA h ∈ A) (hmemA_iff : ∀ i : Fin m, i ∈ A ↔ ∃ h : Fin s', gA h = i)
    (B' : Matrix (Fin m) (Fin m) (ZMod p)) (hB'det : IsUnit B'.det)
    (V' : MvPolynomial (Fin m) (ZMod p))
    (hV'_trunc : trunc p V' = V') (hV'_homog : IsHomog (s' + 2) V')
    (hV'_D2 : ∀ r : Fin m, dirDeriv B' r (dirDeriv B' r V') = 0)
    (hV'_no2 : ∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ → pderiv j₁ (pderiv j₂ V') = 0)
    (hB'_A_class : ∀ r : Fin m,
      (∀ h : Fin s', B' (gA h) r = 0) ∨
      ∃ h₀ : Fin s', ∃ μ : ZMod p, μ ≠ 0 ∧ ∀ h : Fin s', B' (gA h) r = if h = h₀ then μ else 0)
    (hB'_A_hit : ∀ h₀ : Fin s', ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧
      ∀ h : Fin s', B' (gA h) r = if h = h₀ then μ else 0)
    (l₀ : Fin s') (i₀ : Fin m) (hi₀A : i₀ ∉ A) (hi₀_act : pderiv i₀ V' ≠ 0)
    (hi₀_split : ∃ r₁ r₂ : Fin m, ∃ μ₁ μ₂ : ZMod p, μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
      (∀ h : Fin s', B' (gA h) r₁ = if h = l₀ then μ₁ else 0) ∧
      (∀ h : Fin s', B' (gA h) r₂ = if h = l₀ then μ₂ else 0) ∧
      B' i₀ r₁ * μ₁⁻¹ ≠ B' i₀ r₂ * μ₂⁻¹) :
    False := by
  classical
  let oneA : Fin m →₀ ℕ := ∑ h : Fin s', Finsupp.single (gA h) (1 : ℕ)
  have honeA_apply : ∀ i : Fin m, oneA i = if i ∈ A then 1 else 0 := by
    intro i
    have hsum_eval : ∀ (T : Finset (Fin s')),
        (∑ h ∈ T, Finsupp.single (gA h) (1 : ℕ)) i = ∑ h ∈ T, (Finsupp.single (gA h) (1 : ℕ)) i := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    dsimp [oneA]; rw [hsum_eval]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      rcases (hmemA_iff i).mp hi with ⟨h₀, rfl⟩
      rw [Finset.sum_eq_single h₀]
      · simp
      · intro h _ hh₀; exact Finsupp.single_eq_of_ne (fun heq => hh₀ (hgA heq).symm)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero; intro h _
      exact Finsupp.single_eq_of_ne (fun heq => hi (heq ▸ hgA_mem h))
  let Cl₀ : Finset (Fin m) := Finset.univ.filter (fun r =>
    B' (gA l₀) r ≠ 0 ∧ ∀ h : Fin s', h ≠ l₀ → B' (gA h) r = 0)
  have hCl₀_mem : ∀ r : Fin m, r ∈ Cl₀ ↔ (B' (gA l₀) r ≠ 0 ∧ ∀ h : Fin s', h ≠ l₀ → B' (gA h) r = 0) := by
    intro r; simp [Cl₀]
  -- Line structure for every active `j ∉ A` in `B'` coordinates
  have hactive_lines' : ∀ j : Fin m, j ∉ A → pderiv j V' ≠ 0 →
      let gj : Fin (s' + 1) → Fin m := Fin.snoc gA j
      ∃ (W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p)), IsUnit W.det ∧
        (∀ r : Fin m, (fun t => B' (gj t) r) = 0 ∨
          ∃ a : Fin (s' + 1), ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => B' (gj t) r) = μ • (fun t => W t a)) ∧
        (∀ (W' : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p)) (M' : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p)),
          M' * W' = 1 → W' * M' = 1 → IsUnit M'.det →
          (∀ col : Fin (s' + 1), ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => W' t col) = μ • (fun t => B' (gj t) r)) →
          ∃ c : ZMod p, c ≠ 0 ∧
            ∀ γ : Fin (s' + 1) →₀ ℕ,
              (pderiv j V').coeff (Finsupp.mapDomain gj γ) = (C c * trunc p (rowProd M')).coeff γ) := by
    intro j hjA hjne gj
    have hgj_inj : Function.Injective gj := by
      intro t₁ t₂ heq
      revert heq
      refine Fin.lastCases ?_ ?_ t₁ <;> refine Fin.lastCases ?_ ?_ t₂
      · intro _; rfl
      · intro h₂ heq; simp only [gj, Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hjA (heq ▸ hgA_mem h₂))
      · intro h₁ heq; simp only [gj, Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hjA (heq.symm ▸ hgA_mem h₁))
      · intro h₁ h₂ heq; simp only [gj, Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hgA heq)
    have hgj_supp : ∀ β ∈ (pderiv j V').support, ∀ i : Fin m, i ∉ Set.range gj → β i = 0 := by
      intro β hβ i hi
      have hiA : i ∉ A := by
        intro hA; rcases (hmemA_iff i).mp hA with ⟨h, rfl⟩
        exact hi ⟨Fin.castSucc h, by simp [gj]⟩
      have hij : i ≠ j := fun heq => hi ⟨Fin.last s', by simp [gj, heq]⟩
      by_contra hβi
      have hpos : 0 < β i := Nat.pos_of_ne_zero hβi
      have hmemV : β + Finsupp.single j (1 : ℕ) ∈ V'.support := by
        have hne := mem_support_iff.mp hβ; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hlt : β i < p := by
        have h1 : (β + Finsupp.single j (1 : ℕ)) i < p := by
          rw [← hV'_trunc] at hmemV; exact trunc_support_lt hmemV i
        simp only [Finsupp.add_apply] at h1; omega
      have h0 := congrArg (fun f => f.coeff (β - Finsupp.single i (1 : ℕ))) (hV'_no2 i j hiA hjA hij)
      rw [coeff_pderiv_clean, mcoeff_zero] at h0
      have hadd : β - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) = β := by
        ext x; by_cases hxi : x = i
        · subst hxi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hxi]
      have hval : (β - Finsupp.single i (1 : ℕ)) i + 1 = β i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, hval] at h0
      exact mul_ne_zero (natCast_ne_zero_of_pos_of_lt hpos hlt) (mem_support_iff.mp hβ) h0
    let restrictExp : (Fin m →₀ ℕ) → (Fin (s' + 1) →₀ ℕ) := fun β =>
      Finsupp.equivFunOnFinite.symm (fun t => β (gj t))
    let Uj : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∑ β ∈ (pderiv j V').support, monomial (restrictExp β) ((pderiv j V').coeff β)
    have hmap_r : ∀ β ∈ (pderiv j V').support, Finsupp.mapDomain gj (restrictExp β) = β := by
      intro β hβ; ext x
      by_cases hx : x ∈ Set.range gj
      · rcases hx with ⟨t, rfl⟩; rw [Finsupp.mapDomain_apply_of_injective hgj_inj]; rfl
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hx, hgj_supp β hβ x hx]
    have hUj_coeff : ∀ γ, Uj.coeff γ = (pderiv j V').coeff (Finsupp.mapDomain gj γ) := by
      intro γ; dsimp [Uj]; rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V').support
      · rw [Finset.sum_eq_single (Finsupp.mapDomain gj γ)]
        · have heq : restrictExp (Finsupp.mapDomain gj γ) = γ := by
            ext t; simp [restrictExp, Finsupp.mapDomain_apply_of_injective hgj_inj]
          simp [heq]
        · intro β hβ hne
          have hneq : restrictExp β ≠ γ := fun heq => hne (by rw [← heq, hmap_r β hβ])
          simp [hneq]
        · intro h; exact False.elim (h hmem)
      · have hz : (pderiv j V').coeff (Finsupp.mapDomain gj γ) = 0 := by simpa [mem_support_iff] using hmem
        rw [hz]; apply Finset.sum_eq_zero; intro β hβ; split_ifs with heq
        · exfalso; exact hmem (by rw [← heq, hmap_r β hβ]; exact hβ)
        · rfl
    have hUj_ne : Uj ≠ 0 := by
      intro h0; apply hjne; ext β; rw [mcoeff_zero]
      by_cases hβ : β ∈ (pderiv j V').support
      · have := congrArg (fun f => f.coeff (restrictExp β)) h0
        rw [hUj_coeff, hmap_r β hβ, mcoeff_zero] at this; exact this
      · simpa [mem_support_iff] using hβ
    have hUj_trunc : trunc p Uj = Uj := trunc_eq_self_iff.mpr (fun γ hγ t => by
      have hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V').support := by
        rw [mem_support_iff, hUj_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hmemV : Finsupp.mapDomain gj γ + Finsupp.single j (1 : ℕ) ∈ V'.support := by
        have hne := mem_support_iff.mp hmem; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hlt : (Finsupp.mapDomain gj γ + Finsupp.single j (1 : ℕ)) (gj t) < p := by
        rw [← hV'_trunc] at hmemV; exact trunc_support_lt hmemV (gj t)
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hgj_inj] at hlt; omega)
    have hUj_homog : IsHomog (s' + 1) Uj := by
      intro γ hγ
      have hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V').support := by
        rw [mem_support_iff, hUj_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hmemV : Finsupp.mapDomain gj γ + Finsupp.single j (1 : ℕ) ∈ V'.support := by
        have hne := mem_support_iff.mp hmem; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hdeg := hV'_homog _ hmemV
      rw [mdeg_add, mdeg_single] at hdeg
      have hmd : mdeg (Finsupp.mapDomain gj γ) = mdeg γ := by
        unfold mdeg
        have h1 : (Finsupp.mapDomain gj γ).sum (fun _ n => n) = ∑ i : Fin m, (Finsupp.mapDomain gj γ) i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h2 : γ.sum (fun _ n => n) = ∑ t : Fin (s' + 1), γ t :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h3 : (Finsupp.mapDomain gj γ).sum (fun _ n => n) = γ.sum (fun _ n => n) :=
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      omega
    have hUj_dirVec : ∀ r : Fin m,
        dirVec (fun t => B' (gj t) r) (dirVec (fun t => B' (gj t) r) Uj) = 0 := by
      intro r
      have hpD2 : dirDeriv B' r (dirDeriv B' r (pderiv j V')) = 0 := by
        rw [← pderiv_dirDeriv, ← pderiv_dirDeriv, hV'_D2 r, map_zero]
      exact restrict_dirVec_sq_eq_zero gj hgj_inj (pderiv j V') hgj_supp (fun i => B' i r) hpD2
    obtain ⟨col, hWdet⟩ := exists_invertible_col_submatrix B' hB'det gj hgj_inj
    let W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t a => B' (gj t) (col a))
    let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := W⁻¹
    have hMdet : IsUnit M.det :=
      isUnit_iff_exists_inv.mpr ⟨W.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul W hWdet, Matrix.det_one]⟩
    have hMinv : M⁻¹ = W := Matrix.nonsing_inv_nonsing_inv W hWdet
    have hUj_D2 : ∀ a : Fin (s' + 1), dirDeriv M⁻¹ a (dirDeriv M⁻¹ a Uj) = 0 := by
      intro a; rw [hMinv]; exact hUj_dirVec (col a)
    obtain ⟨c, hUj_eq⟩ := eq_C_mul_trunc_rowProd_of_dirDeriv_sq_eq_zero M hMdet Uj hUj_trunc hUj_homog hUj_D2
    have hc_ne : c ≠ 0 := fun hc0 => hUj_ne (by rw [hUj_eq, hc0, map_zero, zero_mul])
    refine ⟨W, hWdet, ?_, ?_⟩
    · intro r
      let v : Fin (s' + 1) → ZMod p := fun t => B' (gj t) r
      by_cases hv0 : v = 0
      · exact Or.inl hv0
      · right
        have hmv_at_most := mulVec_at_most_one_nonzero_of_dirVec_sq_rowProd hp5 M hMdet c hc_ne v
          (by rw [← hUj_eq]; exact hUj_dirVec r)
        have hmv_ne : M.mulVec v ≠ 0 := by
          intro h0; apply hv0
          have h1 := congrArg (W.mulVec) h0
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        have hex_a : ∃ a : Fin (s' + 1), M.mulVec v a ≠ 0 := by
          by_contra hall; push Not at hall; exact hmv_ne (funext hall)
        rcases hex_a with ⟨a, ha⟩
        refine ⟨a, M.mulVec v a, ha, ?_⟩
        have hmv_eq : M.mulVec v = M.mulVec v a • Pi.single a (1 : ZMod p) := by
          ext b
          by_cases hba : b = a
          · subst b; simp
          · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hba, mul_zero]
            exact (hmv_at_most b a hba).resolve_right ha
        have hback := congrArg (W.mulVec) hmv_eq
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWdet, Matrix.one_mulVec, Matrix.mulVec_smul] at hback
        ext t
        have ht := congrFun hback t
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using ht
    · intro W' M' hMW' hWM' hM'det hW'cols
      have hM'inv : M'⁻¹ = W' := by
        have h1 : M'⁻¹ * (M' * W') = M'⁻¹ * 1 := congrArg (M'⁻¹ * ·) hMW'
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M' hM'det, Matrix.one_mul, Matrix.mul_one] at h1
        exact h1.symm
      have hD2' : ∀ col : Fin (s' + 1), dirDeriv M'⁻¹ col (dirDeriv M'⁻¹ col Uj) = 0 := by
        intro col
        rw [hM'inv]
        rcases hW'cols col with ⟨r, μ, _, hcol⟩
        change dirVec (fun t => W' t col) (dirVec (fun t => W' t col) Uj) = 0
        rw [hcol, dirVec_smul, dirVec_smul, dirVec_C_mul, hUj_dirVec r, mul_zero, mul_zero]
      obtain ⟨c', hc'eq⟩ := eq_C_mul_trunc_rowProd_of_dirDeriv_sq_eq_zero M' hM'det Uj hUj_trunc hUj_homog hD2'
      have hc'ne : c' ≠ 0 := fun hz => hUj_ne (by rw [hc'eq, hz, map_zero, zero_mul])
      refine ⟨c', hc'ne, fun γ => ?_⟩
      rw [← hUj_coeff γ, hc'eq]
  -- Classify EVERY active `j ∉ A` that does NOT have constant slope on `Cl₀`!
  have hsplit_info : ∀ j : Fin m, j ∉ A → pderiv j V' ≠ 0 →
      (¬ ∃ c_const : ZMod p, ∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = c_const) →
      ∃ (a_j b_j lam_j : ZMod p) (c_sl : Fin s' → ZMod p),
        a_j ≠ b_j ∧ lam_j ≠ 0 ∧
        (∀ r : Fin m, (∀ h : Fin s', B' (gA h) r = 0) → B' j r = 0) ∧
        (∀ h : Fin s', h ≠ l₀ → ∀ r : Fin m,
          (B' (gA h) r ≠ 0 ∧ ∀ h' : Fin s', h' ≠ h → B' (gA h') r = 0) →
          B' j r = c_sl h * B' (gA h) r) ∧
        (∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = a_j ∨ B' j r * (B' (gA l₀) r)⁻¹ = b_j) ∧
        (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) = lam_j * (a_j * b_j) ∧
        (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ)) = -(lam_j * (a_j + b_j)) := by
    intro j hjA hjne hnot_const
    push Not at hnot_const
    rcases hB'_A_hit l₀ with ⟨r₀, μ₀, hμ₀, hr₀⟩
    have hr₀_mem : r₀ ∈ Cl₀ := (hCl₀_mem r₀).mpr ⟨by rw [hr₀ l₀]; simpa using hμ₀, fun h hh => by simp [hr₀ h, hh]⟩
    rcases hnot_const (B' j r₀ * (B' (gA l₀) r₀)⁻¹) with ⟨r₁, hr₁_mem, hsl_ne⟩
    let a_j : ZMod p := B' j r₀ * (B' (gA l₀) r₀)⁻¹
    let b_j : ZMod p := B' j r₁ * (B' (gA l₀) r₁)⁻¹
    have hab : a_j ≠ b_j := hsl_ne.symm
    let gj : Fin (s' + 1) → Fin m := Fin.snoc gA j
    obtain ⟨W, hWdet, hWlines, hWchar⟩ := hactive_lines' j hjA hjne
    -- Locate the `s' + 1` distinct columns of `W`: one for each `h ≠ l₀` plus TWO (`col_a ≠ col_b`) for `l₀`!
    have hhit_h : ∀ h : Fin s', h ≠ l₀ →
        ∃ (r_h : Fin m) (col_h : Fin (s' + 1)) (c_h : ZMod p) (ν_h : ZMod p),
          ν_h ≠ 0 ∧ (B' (gA h) r_h ≠ 0 ∧ ∀ h' : Fin s', h' ≠ h → B' (gA h') r_h = 0) ∧
          (fun t => W t col_h) = ν_h • (fun t => if t = Fin.castSucc h then 1 else if t = Fin.last s' then c_h else 0) ∧
          (fun t => B' (gj t) r_h) = B' (gA h) r_h • (fun t => if t = Fin.castSucc h then 1 else if t = Fin.last s' then c_h else 0) := by
      intro h hhl
      rcases hB'_A_hit h with ⟨r_h, μ_h, hμ_h, hr_h⟩
      have hBgh : B' (gA h) r_h = μ_h := by simpa using hr_h h
      have hBgh_ne : B' (gA h) r_h ≠ 0 := hBgh ▸ hμ_h
      let c_h : ZMod p := B' j r_h * μ_h⁻¹
      have hvec_r : (fun t => B' (gj t) r_h) = μ_h • (fun t => if t = Fin.castSucc h then 1 else if t = Fin.last s' then c_h else 0) := by
        ext t; refine Fin.lastCases ?_ ?_ t
        · simp only [gj, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, (Fin.castSucc_ne_last h).symm, ↓reduceIte, c_h]
          rw [mul_comm μ_h, mul_assoc, inv_mul_cancel₀ hμ_h, mul_one]
        · intro h'
          simp only [gj, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.castSucc_ne_last h', ↓reduceIte]
          by_cases hh' : h' = h
          · subst h'; simp [hr_h h]
          · have hne : Fin.castSucc h' ≠ Fin.castSucc h := fun heq => hh' (Fin.castSucc_injective s' heq)
            simp [hne, hr_h h', hh']
      rcases hWlines r_h with h0 | ⟨col_h, η, hη, hcol⟩
      · exfalso; have := congrFun h0 (Fin.castSucc h); simp [hBgh] at this; exact hμ_h this
      · refine ⟨r_h, col_h, c_h, η⁻¹ * μ_h, mul_ne_zero (inv_ne_zero hη) hμ_h,
          ⟨hBgh_ne, fun h' hh' => by simp [hr_h h', hh']⟩, ?_, by rwa [hBgh]⟩
        rw [hvec_r] at hcol
        have := congrArg (η⁻¹ • ·) hcol.symm
        simpa [smul_smul, inv_mul_cancel₀ hη] using this
    -- Locate the two columns `col_a, col_b` of `W` from `r₀` and `r₁` in `Cl₀`!
    have hhit_l₀ : ∀ (r : Fin m), r ∈ Cl₀ →
        ∃ (col : Fin (s' + 1)) (ν : ZMod p), ν ≠ 0 ∧
          (fun t => W t col) = ν • (fun t => if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then B' j r * (B' (gA l₀) r)⁻¹ else 0) ∧
          (fun t => B' (gj t) r) = B' (gA l₀) r • (fun t => if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then B' j r * (B' (gA l₀) r)⁻¹ else 0) := by
      intro r hr
      rcases (hCl₀_mem r).mp hr with ⟨hμ, hrest⟩
      have hvec_r : (fun t => B' (gj t) r) = B' (gA l₀) r • (fun t => if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then B' j r * (B' (gA l₀) r)⁻¹ else 0) := by
        ext t; refine Fin.lastCases ?_ ?_ t
        · simp only [gj, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, (Fin.castSucc_ne_last l₀).symm, ↓reduceIte]
          rw [mul_comm (B' (gA l₀) r), mul_assoc, inv_mul_cancel₀ hμ, mul_one]
        · intro h'
          simp only [gj, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.castSucc_ne_last h', ↓reduceIte]
          by_cases hh' : h' = l₀
          · subst h'; simp
          · have hne : Fin.castSucc h' ≠ Fin.castSucc l₀ := fun heq => hh' (Fin.castSucc_injective s' heq)
            simp [hne, hrest h' hh']
      rcases hWlines r with h0 | ⟨col, η, hη, hcol⟩
      · exfalso; have := congrFun h0 (Fin.castSucc l₀); simp at this; exact hμ this
      · refine ⟨col, η⁻¹ * B' (gA l₀) r, mul_ne_zero (inv_ne_zero hη) hμ, ?_, hvec_r⟩
        rw [hvec_r] at hcol
        have := congrArg (η⁻¹ • ·) hcol.symm
        simpa [smul_smul, inv_mul_cancel₀ hη] using this
    rcases hhit_l₀ r₀ hr₀_mem with ⟨col_a, ν_a, hν_a, hWa, hBa⟩
    rcases hhit_l₀ r₁ hr₁_mem with ⟨col_b, ν_b, hν_b, hWb, hBb⟩
    let c_sl : Fin s' → ZMod p := fun h =>
      if hh : h = l₀ then 0 else Classical.choose (Classical.choose_spec (Classical.choose_spec (hhit_h h hh)))
    let col_map : Fin (s' + 1) → Fin (s' + 1) := Fin.lastCases col_b (fun h =>
      if hh : h = l₀ then col_a else Classical.choose (Classical.choose_spec (hhit_h h hh)))
    let ν_map : Fin (s' + 1) → ZMod p := Fin.lastCases ν_b (fun h =>
      if hh : h = l₀ then ν_a else Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hhit_h h hh)))))
    have hν_map_ne : ∀ u : Fin (s' + 1), ν_map u ≠ 0 := by
      intro u; refine Fin.lastCases ?_ ?_ u
      · simp [ν_map, hν_b]
      · intro h; by_cases hh : h = l₀
        · simp [ν_map, hh, hν_a]
        · simp only [ν_map, Fin.lastCases_castSucc, hh, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hhit_h h hh))))).1
    -- Explicit standard split matrix `W_split`
    let W_split : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t col =>
      Fin.lastCases
        (if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then b_j else 0)
        (fun h =>
          if h = l₀ then (if t = Fin.castSucc l₀ then 1 else if t = Fin.last s' then a_j else 0)
          else (if t = Fin.castSucc h then 1 else if t = Fin.last s' then c_sl h else 0))
        col)
    have hW_col_map : ∀ u : Fin (s' + 1), (fun t => W t (col_map u)) = ν_map u • (fun t => W_split t u) := by
      intro u; refine Fin.lastCases ?_ ?_ u
      · simpa [col_map, ν_map, W_split, b_j] using hWb
      · intro h; by_cases hh : h = l₀
        · subst h; simpa [col_map, ν_map, W_split, a_j] using hWa
        · simp only [col_map, ν_map, W_split, Matrix.of_apply, Fin.lastCases_castSucc, hh, ↓reduceDIte, ↓reduceIte, c_sl]
          exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hhit_h h hh))))).2.2.1
    have hcol_map_inj : Function.Injective col_map := by
      intro u₁ u₂ heq
      by_contra hne
      have h1 := hW_col_map u₁
      rw [heq, hW_col_map u₂] at h1
      -- Columns `u₁` and `u₂` of `W_split` are proportional, impossible since `W_split` is invertible!
      obtain ⟨M_sp, hMspW, _, _, _, _, _⟩ := split_lift_rowProd_eq l₀ c_sl a_j b_j hab
      let w : Fin (s' + 1) → ZMod p := ν_map u₁ • Pi.single u₁ (1 : ZMod p) - ν_map u₂ • Pi.single u₂ (1 : ZMod p)
      have hWsp_w : W_split.mulVec w = 0 := by
        ext t
        simp only [w, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, Pi.zero_apply]
        rw [Finset.sum_eq_add u₁ u₂ hne]
        · simp only [↓reduceIte, hne, Ne.symm hne, mul_one, mul_zero, sub_zero]
          have := congrFun h1 t; simp only [Pi.smul_apply, smul_eq_mul] at this
          linear_combination -this
        · intro x _ ⟨hx1, hx2⟩; simp [hx1, hx2]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hw0 : w = 0 := by
        have := congrArg (M_sp.mulVec) hWsp_w
        rw [Matrix.mulVec_mulVec, hMspW, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have := congrFun hw0 u₁
      simp [w, hne] at this
      exact hν_map_ne u₁ this
    have hcol_map_bij : Function.Bijective col_map := Finite.injective_iff_bijective.mp hcol_map_inj
    -- Every column of `W_split` is a nonzero multiple of some `B' (gj _) r`!
    obtain ⟨M_sp, hMspW, hWMsp, hMsp_det, κ_sp, hκ_sp, hrow_sp⟩ := split_lift_rowProd_eq l₀ c_sl a_j b_j hab
    have hWsp_hit : ∀ u : Fin (s' + 1), ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧
        (fun t => W_split t u) = μ • (fun t => B' (gj t) r) := by
      intro u; refine Fin.lastCases ?_ ?_ u
      · refine ⟨r₁, (B' (gA l₀) r₁)⁻¹, inv_ne_zero ((hCl₀_mem r₁).mp hr₁_mem).1, ?_⟩
        rw [hBb, smul_smul, inv_mul_cancel₀ ((hCl₀_mem r₁).mp hr₁_mem).1, one_smul]
        ext t; simp [W_split, b_j]
      · intro h; by_cases hh : h = l₀
        · subst h
          refine ⟨r₀, (B' (gA l₀) r₀)⁻¹, inv_ne_zero ((hCl₀_mem r₀).mp hr₀_mem).1, ?_⟩
          rw [hBa, smul_smul, inv_mul_cancel₀ ((hCl₀_mem r₀).mp hr₀_mem).1, one_smul]
          ext t; simp [W_split, a_j]
        · let r_h := Classical.choose (hhit_h h hh)
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hhit_h h hh))))
          have hBr_ne : B' (gA h) r_h ≠ 0 := hspec.2.1.1
          refine ⟨r_h, (B' (gA h) r_h)⁻¹, inv_ne_zero hBr_ne, ?_⟩
          have hBr := hspec.2.2.2
          rw [hBr, smul_smul, inv_mul_cancel₀ hBr_ne, one_smul]
          ext t; simp [W_split, hh, c_sl]
    obtain ⟨c_u, hc_u_ne, hUj_coeffs⟩ := hWchar W_split M_sp hMspW hWMsp hMsp_det hWsp_hit
    refine ⟨a_j, b_j, c_u * κ_sp, c_sl, hab, mul_ne_zero hc_u_ne hκ_sp, ?_, ?_, ?_, ?_, ?_⟩
    · -- Zero on `C_0`
      intro r hA0
      rcases hWlines r with h0 | ⟨col, μ, hμ, hcol⟩
      · have := congrFun h0 (Fin.last s'); simpa [gj] using this
      · exfalso
        rcases hcol_map_bij.2 col with ⟨u, rfl⟩
        rw [hW_col_map u, smul_smul] at hcol
        have hμν : μ * ν_map u ≠ 0 := mul_ne_zero hμ (hν_map_ne u)
        revert hcol hμν
        refine Fin.lastCases ?_ ?_ u
        · intro hcol hμν
          have := congrFun hcol (Fin.castSucc l₀)
          simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
            Fin.lastCases_last, ↓reduceIte, mul_one] at this
          rw [hA0 l₀] at this; exact hμν this.symm
        · intro h hcol hμν
          have := congrFun hcol (Fin.castSucc h)
          simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
            Fin.lastCases_castSucc] at this
          by_cases hh : h = l₀
          · subst h; simp only [↓reduceIte, mul_one] at this; rw [hA0 l₀] at this; exact hμν this.symm
          · simp only [hh, ↓reduceIte, mul_one] at this; rw [hA0 h] at this; exact hμν this.symm
    · -- Single slope `c_sl h` on `C_h` for `h ≠ l₀`
      intro h hhl r ⟨hBh_ne, hrest⟩
      rcases hWlines r with h0 | ⟨col, μ, hμ, hcol⟩
      · exfalso; have := congrFun h0 (Fin.castSucc h); simp at this; exact hBh_ne this
      · rcases hcol_map_bij.2 col with ⟨u, rfl⟩
        rw [hW_col_map u, smul_smul] at hcol
        have hμν : μ * ν_map u ≠ 0 := mul_ne_zero hμ (hν_map_ne u)
        have hu_eq : u = Fin.castSucc h := by
          revert hcol hμν
          refine Fin.lastCases ?_ ?_ u
          · intro hcol hμν
            exfalso
            have := congrFun hcol (Fin.castSucc l₀)
            simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
              Fin.lastCases_last, ↓reduceIte, mul_one] at this
            rw [hrest l₀ hhl.symm] at this; exact hμν this.symm
          · intro h' hcol hμν
            by_cases hh' : h' = h
            · subst h'; rfl
            · exfalso
              have := congrFun hcol (Fin.castSucc h')
              simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
                Fin.lastCases_castSucc] at this
              by_cases h'l : h' = l₀
              · subst h'; simp only [↓reduceIte, mul_one] at this
                rw [hrest l₀ hhl.symm] at this; exact hμν this.symm
              · simp only [h'l, ↓reduceIte, mul_one] at this
                rw [hrest h' hh'] at this; exact hμν this.symm
        subst u
        have h1 := congrFun hcol (Fin.castSucc h)
        have h2 := congrFun hcol (Fin.last s')
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
          Fin.lastCases_castSucc, hhl, ↓reduceIte, mul_one, (Fin.castSucc_ne_last h).symm] at h1 h2
        rw [h1, h2]; ring
    · -- Two slopes `a_j, b_j` on `Cl₀`
      intro r hr
      rcases (hCl₀_mem r).mp hr with ⟨hBl₀_ne, hrest⟩
      rcases hWlines r with h0 | ⟨col, μ, hμ, hcol⟩
      · exfalso; have := congrFun h0 (Fin.castSucc l₀); simp at this; exact hBl₀_ne this
      · rcases hcol_map_bij.2 col with ⟨u, rfl⟩
        rw [hW_col_map u, smul_smul] at hcol
        have hμν : μ * ν_map u ≠ 0 := mul_ne_zero hμ (hν_map_ne u)
        revert hcol hμν
        refine Fin.lastCases ?_ ?_ u
        · intro hcol hμν
          right
          have h1 := congrFun hcol (Fin.castSucc l₀)
          have h2 := congrFun hcol (Fin.last s')
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
            Fin.lastCases_last, ↓reduceIte, mul_one, (Fin.castSucc_ne_last l₀).symm] at h1 h2
          rw [h1, h2]; rw [mul_comm (μ * ν_map (Fin.last s')), mul_assoc, mul_inv_cancel₀ hμν, mul_one]
        · intro h hcol hμν
          by_cases hh : h = l₀
          · subst h; left
            have h1 := congrFun hcol (Fin.castSucc l₀)
            have h2 := congrFun hcol (Fin.last s')
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
              Fin.lastCases_castSucc, ↓reduceIte, mul_one, (Fin.castSucc_ne_last l₀).symm] at h1 h2
            rw [h1, h2]; rw [mul_comm (μ * ν_map (Fin.castSucc l₀)), mul_assoc, mul_inv_cancel₀ hμν, mul_one]
          · exfalso
            have := congrFun hcol (Fin.castSucc h)
            simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, W_split, Matrix.of_apply,
              Fin.lastCases_castSucc, hh, ↓reduceIte, mul_one] at this
            rw [hrest h hh] at this; exact hμν this.symm
    · -- First coefficient `(pderiv j V').coeff (oneA + single (gA l₀) 1) = (c_u * κ_sp) * (a_j * b_j)`
      let oneA_s : Fin (s' + 1) →₀ ℕ := ∑ h : Fin s', Finsupp.single (Fin.castSucc h) (1 : ℕ)
      have hmap_oneA : Finsupp.mapDomain gj oneA_s = oneA := by
        dsimp [oneA_s, oneA]
        have hsum : ∀ T : Finset (Fin s'),
            Finsupp.mapDomain gj (∑ h ∈ T, Finsupp.single (Fin.castSucc h) (1 : ℕ)) =
            ∑ h ∈ T, Finsupp.single (gA h) (1 : ℕ) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert u T hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu, Finsupp.mapDomain_add,
              Finsupp.mapDomain_single, ih]
            simp [gj]
        exact hsum Finset.univ
      have hmap1 : Finsupp.mapDomain gj (oneA_s + Finsupp.single (Fin.castSucc l₀) (1 : ℕ)) =
          oneA + Finsupp.single (gA l₀) (1 : ℕ) := by
        rw [Finsupp.mapDomain_add, hmap_oneA, Finsupp.mapDomain_single]; simp [gj]
      rw [← hmap1, hUj_coeffs, hrow_sp, trunc_C_mul, ← mul_assoc, ← map_mul]
      exact (split_rowProd_two_coeffs hp5 l₀ c_sl a_j b_j (c_u * κ_sp)).1
    · -- Second coefficient `(pderiv j V').coeff (oneA + single j 1) = -((c_u * κ_sp) * (a_j + b_j))`
      let oneA_s : Fin (s' + 1) →₀ ℕ := ∑ h : Fin s', Finsupp.single (Fin.castSucc h) (1 : ℕ)
      have hmap_oneA : Finsupp.mapDomain gj oneA_s = oneA := by
        dsimp [oneA_s, oneA]
        have hsum : ∀ T : Finset (Fin s'),
            Finsupp.mapDomain gj (∑ h ∈ T, Finsupp.single (Fin.castSucc h) (1 : ℕ)) =
            ∑ h ∈ T, Finsupp.single (gA h) (1 : ℕ) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert u T hu ih =>
            rw [Finset.sum_insert hu, Finset.sum_insert hu, Finsupp.mapDomain_add,
              Finsupp.mapDomain_single, ih]
            simp [gj]
        exact hsum Finset.univ
      have hmap2 : Finsupp.mapDomain gj (oneA_s + Finsupp.single (Fin.last s') (1 : ℕ)) =
          oneA + Finsupp.single j (1 : ℕ) := by
        rw [Finsupp.mapDomain_add, hmap_oneA, Finsupp.mapDomain_single]; simp [gj]
      rw [← hmap2, hUj_coeffs, hrow_sp, trunc_C_mul, ← mul_assoc, ← map_mul]
      exact (split_rowProd_two_coeffs hp5 l₀ c_sl a_j b_j (c_u * κ_sp)).2
  -- Partition `Finset.univ \ A` into `Split` (active & non-constant on `Cl₀`) and `Rest`
  let Split : Finset (Fin m) := Finset.univ.filter (fun j =>
    j ∉ A ∧ pderiv j V' ≠ 0 ∧ ¬ ∃ c_const : ZMod p, ∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = c_const)
  have hi₀_split_mem : i₀ ∈ Split := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i₀, hi₀A, hi₀_act, ?_⟩
    rintro ⟨c_const, hc⟩
    rcases hi₀_split with ⟨r₁, r₂, μ₁, μ₂, hμ₁, hμ₂, hr₁, hr₂, hne⟩
    have hr₁m : r₁ ∈ Cl₀ := (hCl₀_mem r₁).mpr ⟨by rw [hr₁ l₀]; simpa using hμ₁, fun h hh => by simp [hr₁ h, hh]⟩
    have hr₂m : r₂ ∈ Cl₀ := (hCl₀_mem r₂).mpr ⟨by rw [hr₂ l₀]; simpa using hμ₂, fun h hh => by simp [hr₂ h, hh]⟩
    have e1 := hc r₁ hr₁m; have e2 := hc r₂ hr₂m
    have hB1 : B' (gA l₀) r₁ = μ₁ := by simpa using hr₁ l₀
    have hB2 : B' (gA l₀) r₂ = μ₂ := by simpa using hr₂ l₀
    rw [hB1] at e1; rw [hB2] at e2
    exact hne (e1.trans e2.symm)
  -- Extract split parameters for each `j ∈ Split`
  let aS : Fin m → ZMod p := fun j =>
    if hj : j ∈ Split then
      Classical.choose (hsplit_info j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj).2.2.2)
    else 0
  let bS : Fin m → ZMod p := fun j =>
    if hj : j ∈ Split then
      Classical.choose (Classical.choose_spec (hsplit_info j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj).2.2.2))
    else 0
  let lamS : Fin m → ZMod p := fun j =>
    if hj : j ∈ Split then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hsplit_info j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj).2.2.2)))
    else 0
  let cSl : Fin m → Fin s' → ZMod p := fun j =>
    if hj : j ∈ Split then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsplit_info j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj).2.2.2))))
    else fun _ => 0
  have hSplit_props : ∀ j ∈ Split,
      aS j ≠ bS j ∧ lamS j ≠ 0 ∧
      (∀ r : Fin m, (∀ h : Fin s', B' (gA h) r = 0) → B' j r = 0) ∧
      (∀ h : Fin s', h ≠ l₀ → ∀ r : Fin m,
        (B' (gA h) r ≠ 0 ∧ ∀ h' : Fin s', h' ≠ h → B' (gA h') r = 0) →
        B' j r = cSl j h * B' (gA h) r) ∧
      (∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = aS j ∨ B' j r * (B' (gA l₀) r)⁻¹ = bS j) ∧
      (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) = lamS j * (aS j * bS j) ∧
      (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ)) = -(lamS j * (aS j + bS j)) := by
    intro j hj
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hsplit_info j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2.1 (Finset.mem_filter.mp hj).2.2.2))))
    simpa only [aS, bS, lamS, cSl, hj, ↓reduceDIte] using hsp
  -- For `j ∉ A` with `j ∉ Split`, define its constant contribution `restConst j` on `Cl₀`!
  let restConst : Fin m → ZMod p := fun j =>
    if hj : j ∉ A ∧ pderiv j V' ≠ 0 ∧ ∃ c_const : ZMod p, ∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = c_const then
      let c₀ := Classical.choose hj.2.2
      (4 : ZMod p) * c₀ * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) +
        c₀ * c₀ * (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ))
    else 0
  let wS : Fin m → ZMod p := fun j => -(lamS j * ((aS j - bS j) * (aS j - bS j)))
  have hwS_ne : ∀ j ∈ Split, wS j ≠ 0 := by
    intro j hj
    rcases hSplit_props j hj with ⟨hab, hlam, _⟩
    have hsub : aS j - bS j ≠ 0 := sub_ne_zero.mpr hab
    exact neg_ne_zero.mpr (mul_ne_zero hlam (mul_ne_zero hsub hsub))
  -- Evaluate `coeff_dirDeriv_sq B' r V' oneA = 0` for every `r ∈ Cl₀`!
  let κ_l₀ : ZMod p :=
    -( (6 : ZMod p) * V'.coeff (oneA + Finsupp.single (gA l₀) (2 : ℕ)) +
       (∑ j ∈ (Finset.univ \ A) \ Split, restConst j) +
       (∑ j ∈ Split, lamS j * (aS j + bS j) * (aS j * bS j)) )
  have hCl₀_eq : ∀ r ∈ Cl₀, ∑ j ∈ Split, wS j * (B' j r * (B' (gA l₀) r)⁻¹) = κ_l₀ := by
    intro r hr
    rcases (hCl₀_mem r).mp hr with ⟨hμ, hrestA⟩
    let μ : ZMod p := B' (gA l₀) r
    let v : Fin m → ZMod p := μ⁻¹ • (fun i => B' i r)
    have hv_gA : ∀ h : Fin s', v (gA h) = if h = l₀ then 1 else 0 := by
      intro h; by_cases hh : h = l₀
      · subst h; simp [v, μ, inv_mul_cancel₀ hμ]
      · simp [v, hrestA h hh, hh]
    have hv_out : ∀ j : Fin m, v j = B' j r * μ⁻¹ := fun j => by
      simp [v, mul_comm]
    have hD2v : dirVec v (dirVec v V') = 0 := by
      dsimp [v]; rw [dirVec_smul, dirVec_smul, dirVec_C_mul]
      change C μ⁻¹ * (C μ⁻¹ * dirDeriv B' r (dirDeriv B' r V')) = 0
      rw [hV'_D2 r, mul_zero, mul_zero]
    have h0 := congrArg (fun f => f.coeff oneA) hD2v
    rw [coeff_dirVec_sq, mcoeff_zero] at h0
    -- Every term with `a ∈ A, a ≠ gA l₀` or `b ∈ A, b ≠ gA l₀` vanishes since `v a = 0` or `v b = 0`!
    -- Every term with `a, b ∉ A, a ≠ b` vanishes by `hV'_no2`!
    have hV'_pair0 : ∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ →
        V'.coeff (oneA + Finsupp.single j₁ (1 : ℕ) + Finsupp.single j₂ (1 : ℕ)) = 0 := by
      intro j₁ j₂ hj₁ hj₂ hne12
      have h0p := congrArg (fun f => f.coeff oneA) (hV'_no2 j₁ j₂ hj₁ hj₂ hne12)
      rw [coeff_pderiv_clean, coeff_pderiv_clean, mcoeff_zero] at h0p
      have h1 : oneA j₁ = 0 := by rw [honeA_apply, ite_eq_right_of_eq_false _ _ (eq_false hj₁)]
      have h2 : (oneA + Finsupp.single j₁ (1 : ℕ)) j₂ = 0 := by
        rw [Finsupp.add_apply, honeA_apply, ite_eq_right_of_eq_false _ _ (eq_false hj₂),
          Finsupp.single_eq_of_ne hne12.symm, add_zero]
      simpa [h1, h2] using h0p
    have hsum_eval :
        (∑ a : Fin m, ∑ b : Fin m,
          v a * v b *
            (((oneA a + 1 : ℕ) : ZMod p) *
              ((((oneA + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
                V'.coeff (oneA + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
        (6 : ZMod p) * V'.coeff (oneA + Finsupp.single (gA l₀) (2 : ℕ)) +
        ∑ j ∈ Finset.univ \ A,
          ((4 : ZMod p) * v j * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) +
            v j * v j * (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ))) := by
      let Out : Finset (Fin m) := Finset.univ \ A
      let ActiveSet : Finset (Fin m) := insert (gA l₀) Out
      have hgAl_notOut : gA l₀ ∉ Out := by simp [Out, hgA_mem l₀]
      have hv_zero_off : ∀ x : Fin m, x ∉ ActiveSet → v x = 0 := by
        intro x hx
        have hxA : x ∈ A := by
          by_contra hnot; exact hx (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩))
        rcases (hmemA_iff x).mp hxA with ⟨h, rfl⟩
        have hhl : h ≠ l₀ := fun heq => hx (heq ▸ Finset.mem_insert_self _ _)
        rw [hv_gA h, ite_eq_right_of_eq_false _ _ (eq_false hhl)]
      rw [← Finset.sum_subset (Finset.subset_univ ActiveSet)]
      swap
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; rw [hv_zero_off a ha]; simp
      have hsub_inner : ∀ a ∈ ActiveSet,
          (∑ b : Fin m, v a * v b * (((oneA a + 1 : ℕ) : ZMod p) *
            ((((oneA + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              V'.coeff (oneA + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
          ∑ b ∈ ActiveSet, v a * v b * (((oneA a + 1 : ℕ) : ZMod p) *
            ((((oneA + Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              V'.coeff (oneA + Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)))) := by
        intro a _
        rw [← Finset.sum_subset (Finset.subset_univ ActiveSet)]
        intro b _ hb; rw [hv_zero_off b hb]; simp
      rw [Finset.sum_congr rfl hsub_inner]
      rw [Finset.sum_insert hgAl_notOut]
      -- First term `a = gA l₀`
      have ha_l₀ :
          (∑ b ∈ ActiveSet, v (gA l₀) * v b * (((oneA (gA l₀) + 1 : ℕ) : ZMod p) *
            ((((oneA + Finsupp.single (gA l₀) (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              V'.coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
          (6 : ZMod p) * V'.coeff (oneA + Finsupp.single (gA l₀) (2 : ℕ)) +
          ∑ j ∈ Out, (2 : ZMod p) * v j * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) := by
        rw [Finset.sum_insert hgAl_notOut]
        congr 1
        · have h1 : v (gA l₀) = 1 := by simp [hv_gA l₀]
          have h2 : oneA (gA l₀) = 1 := by simp [honeA_apply, hgA_mem l₀]
          have h3 : oneA + Finsupp.single (gA l₀) (1 : ℕ) + Finsupp.single (gA l₀) (1 : ℕ) =
              oneA + Finsupp.single (gA l₀) (2 : ℕ) := by rw [add_assoc, ← Finsupp.single_add]
          rw [h1, h3, Finsupp.add_apply, h2, Finsupp.single_eq_same]
          norm_num; ring
        · apply Finset.sum_congr rfl
          intro j hj
          have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
          have hjl : j ≠ gA l₀ := fun heq => hjA (heq ▸ hgA_mem l₀)
          have h1 : v (gA l₀) = 1 := by simp [hv_gA l₀]
          have h2 : oneA (gA l₀) = 1 := by simp [honeA_apply, hgA_mem l₀]
          have h3 : oneA j = 0 := by simp [honeA_apply, hjA]
          rw [h1, coeff_pderiv_clean, Finsupp.add_apply, h2, h3, Finsupp.single_eq_of_ne hjl]
          norm_num; ring
      -- Remaining terms `a = j ∈ Out`: only `b = gA l₀` and `b = j` survive!
      have ha_Out :
          (∑ j ∈ Out, ∑ b ∈ ActiveSet, v j * v b * (((oneA j + 1 : ℕ) : ZMod p) *
            ((((oneA + Finsupp.single j (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
              V'.coeff (oneA + Finsupp.single j (1 : ℕ) + Finsupp.single b (1 : ℕ))))) =
          ∑ j ∈ Out, ((2 : ZMod p) * v j * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) +
            v j * v j * (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
        have hjl : j ≠ gA l₀ := fun heq => hjA (heq ▸ hgA_mem l₀)
        rw [Finset.sum_insert hgAl_notOut]
        congr 1
        · have h1 : v (gA l₀) = 1 := by simp [hv_gA l₀]
          have h2 : oneA (gA l₀) = 1 := by simp [honeA_apply, hgA_mem l₀]
          have h3 : oneA j = 0 := by simp [honeA_apply, hjA]
          have hcomm : oneA + Finsupp.single j (1 : ℕ) + Finsupp.single (gA l₀) (1 : ℕ) =
              oneA + Finsupp.single (gA l₀) (1 : ℕ) + Finsupp.single j (1 : ℕ) := by rw [add_right_comm]
          rw [h1, hcomm, coeff_pderiv_clean, Finsupp.add_apply, Finsupp.add_apply, h2, h3,
            Finsupp.single_eq_of_ne hjl.symm, Finsupp.single_eq_of_ne hjl]
          norm_num; ring
        · rw [Finset.sum_eq_single j]
          · have h3 : oneA j = 0 := by simp [honeA_apply, hjA]
            rw [coeff_pderiv_clean, Finsupp.add_apply, h3, Finsupp.single_eq_same]
            norm_num
          · intro j' hj' hjj'
            have hj'A : j' ∉ A := (Finset.mem_sdiff.mp hj').2
            rw [hV'_pair0 j j' hjA hj'A hjj'.symm]; simp
          · intro hnot; exact False.elim (hnot hj)
      rw [ha_l₀, ha_Out, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum_eval] at h0
    -- Split `Finset.univ \ A` into `Split` and `(Finset.univ \ A) \ Split`
    have hSplit_sub : Split ⊆ Finset.univ \ A := fun j hj =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    rw [← Finset.sum_sdiff hSplit_sub] at h0
    have hRest_eq :
        (∑ j ∈ (Finset.univ \ A) \ Split,
          ((4 : ZMod p) * v j * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) +
            v j * v j * (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ)))) =
        ∑ j ∈ (Finset.univ \ A) \ Split, restConst j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjA : j ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have hj_notS : j ∉ Split := (Finset.mem_sdiff.mp hj).2
      by_cases hact : pderiv j V' = 0
      · simp [restConst, hact]
      · have hex_c : ∃ c_const : ZMod p, ∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = c_const := by
          by_contra hnot; exact hj_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjA, hact, hnot⟩)
        have hcond : j ∉ A ∧ pderiv j V' ≠ 0 ∧ ∃ c_const : ZMod p, ∀ r ∈ Cl₀, B' j r * (B' (gA l₀) r)⁻¹ = c_const :=
          ⟨hjA, hact, hex_c⟩
        have hval : v j = Classical.choose hex_c := by
          rw [hv_out j]; exact Classical.choose_spec hex_c r hr
        dsimp only [restConst]
        split_ifs
        rw [hval]
    have hSplit_eq :
        (∑ j ∈ Split,
          ((4 : ZMod p) * v j * (pderiv j V').coeff (oneA + Finsupp.single (gA l₀) (1 : ℕ)) +
            v j * v j * (pderiv j V').coeff (oneA + Finsupp.single j (1 : ℕ)))) =
        (∑ j ∈ Split, wS j * (B' j r * (B' (gA l₀) r)⁻¹)) +
        (∑ j ∈ Split, lamS j * (aS j + bS j) * (aS j * bS j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rcases hSplit_props j hj with ⟨_, _, _, _, htwo, hc1, hc2⟩
      rw [hc1, hc2, hv_out j]
      have hquad : (B' j r * μ⁻¹) * (B' j r * μ⁻¹) =
          (aS j + bS j) * (B' j r * μ⁻¹) - aS j * bS j := by
        rcases htwo r hr with hA | hB
        · rw [hA]; ring
        · rw [hB]; ring
      dsimp [wS, μ] at hquad ⊢
      linear_combination -(lamS j * (aS j + bS j)) * hquad
    rw [hRest_eq, hSplit_eq] at h0
    dsimp [κ_l₀]
    linear_combination h0
  -- Build the row-dependence vector `rowV` on `B'` contradicting `IsUnit B'.det`!
  let κ_other : Fin s' → ZMod p := fun h =>
    if h = l₀ then κ_l₀ else ∑ j ∈ Split, wS j * cSl j h
  let rowV : Fin m → ZMod p := fun i =>
    if i ∈ Split then wS i
    else if hi : i ∈ A then -(κ_other (Classical.choose ((hmemA_iff i).mp hi)))
    else 0
  have hrowV_split : ∀ j ∈ Split, rowV j = wS j := fun j hj => by simp [rowV, hj]
  have hrowV_A : ∀ h : Fin s', rowV (gA h) = -(κ_other h) := by
    intro h
    have hnotS : gA h ∉ Split := fun hS => (Finset.mem_filter.mp hS).2.1 (hgA_mem h)
    have hch : Classical.choose ((hmemA_iff (gA h)).mp (hgA_mem h)) = h :=
      hgA (Classical.choose_spec ((hmemA_iff (gA h)).mp (hgA_mem h)))
    simp only [rowV, hnotS, ↓reduceIte, hgA_mem h, ↓reduceDIte, hch]
  have hrowV_B' : Matrix.vecMul rowV B' = 0 := by
    ext r
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hdisj : Disjoint Split A := Finset.disjoint_left.mpr (fun j hj => (Finset.mem_filter.mp hj).2.1)
    rw [← Finset.sum_subset (Finset.subset_univ (Split ∪ A))]
    swap
    · intro i _ hi
      have h1 : i ∉ Split := fun h => hi (Finset.mem_union_left A h)
      have h2 : i ∉ A := fun h => hi (Finset.mem_union_right Split h)
      simp [rowV, h1, h2]
    rw [Finset.sum_union hdisj]
    have hsum_split : ∑ j ∈ Split, rowV j * B' j r = ∑ j ∈ Split, wS j * B' j r :=
      Finset.sum_congr rfl (fun j hj => by rw [hrowV_split j hj])
    have hsum_A : ∑ i ∈ A, rowV i * B' i r = -(∑ h : Fin s', κ_other h * B' (gA h) r) := by
      have himg : A = Finset.univ.image gA := by
        ext i; simp [hmemA_iff]
      rw [himg, Finset.sum_image (fun h₁ _ h₂ _ heq => hgA heq), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro h _; rw [hrowV_A h]; ring
    rw [hsum_split, hsum_A]
    rcases hB'_A_class r with hA0 | ⟨h₀, μ, hμ, hBh⟩
    · have h1 : ∑ j ∈ Split, wS j * B' j r = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [(hSplit_props j hj).2.2.1 r hA0, mul_zero])
      have h2 : ∑ h : Fin s', κ_other h * B' (gA h) r = 0 :=
        Finset.sum_eq_zero (fun h _ => by rw [hA0 h, mul_zero])
      rw [h1, h2]; ring
    · have hA_val : ∑ h : Fin s', κ_other h * B' (gA h) r = κ_other h₀ * μ := by
        rw [Finset.sum_eq_single h₀]
        · simp [hBh h₀]
        · intro h _ hh₀; simp [hBh h, hh₀]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hA_val]
      by_cases hh₀ : h₀ = l₀
      · subst h₀
        have hBl₀ : B' (gA l₀) r = μ := by simpa using hBh l₀
        have hr_mem : r ∈ Cl₀ := (hCl₀_mem r).mpr ⟨hBl₀ ▸ hμ, fun h hh => by simp [hBh h, hh]⟩
        have hsum_l₀ : ∑ j ∈ Split, wS j * B' j r = κ_l₀ * μ := by
          rw [← hCl₀_eq r hr_mem, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [hBl₀]; rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hμ, mul_one]
        rw [hsum_l₀]; simp [κ_other]
      · have hBh₀ : B' (gA h₀) r = μ := by simpa using hBh h₀
        have hsum_h₀ : ∑ j ∈ Split, wS j * B' j r = (∑ j ∈ Split, wS j * cSl j h₀) * μ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          have hBjr := (hSplit_props j hj).2.2.2.1 h₀ hh₀ r
            ⟨hBh₀ ▸ hμ, fun h' hh' => by simp [hBh h', hh']⟩
          rw [hBjr, hBh₀]; ring
        rw [hsum_h₀]; simp [κ_other, hh₀]
  have hrowV0 : rowV = 0 := by
    have h1 := congrArg (fun w => Matrix.vecMul w B'⁻¹) hrowV_B'
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B' hB'det, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  have := congrFun hrowV0 i₀
  rw [hrowV_split i₀ hi₀_split_mem, Pi.zero_apply] at this
  exact hwS_ne i₀ hi₀_split_mem this

set_option maxHeartbeats 1200000 in
/-- Core Lemma of Cycle 05 Section 2 (vertical column existence at equality `d = 2s`). -/
lemma exists_vertical_col_at_equality {p m s' : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hQt : trunc p Q = Q) (hQh : IsHomog (2 * (s' + 1)) Q)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hmax : ∀ α ∈ Q.support, α.support.card ≤ s' + 1)
    (S : Finset (Fin m)) (hScard : S.card = s' + 1)
    (g : Fin (s' + 1) → Fin m) (hg : Function.Injective g) (hg_mem : ∀ t, g t ∈ S)
    (hU_ne : iterPDeriv g Q ≠ 0)
    (idx : Fin (s' + 1)) :
    ∃ r : Fin m, B (g idx) r ≠ 0 ∧ ∀ t : Fin (s' + 1), t ≠ idx → B (g t) r = 0 := by
  classical
  let i₀ : Fin m := g idx
  let A : Finset (Fin m) := S.erase i₀
  have hi₀S : i₀ ∈ S := hg_mem idx
  have hAcard : A.card = s' := by
    rw [Finset.card_erase_of_mem hi₀S, hScard]; omega
  let eA : Fin s' ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  let gA : Fin s' → Fin m := fun h => (eA h).val
  have hgA : Function.Injective gA := fun h₁ h₂ h => eA.injective (Subtype.ext h)
  have hgA_mem : ∀ h : Fin s', gA h ∈ A := fun h => (eA h).property
  have hi₀_notA : i₀ ∉ A := Finset.notMem_erase i₀ S
  have hmemA_iff : ∀ i : Fin m, i ∈ A ↔ ∃ h : Fin s', gA h = i := by
    intro i; constructor
    · intro hi; exact ⟨eA.symm ⟨i, hi⟩, by simp [gA]⟩
    · rintro ⟨h, rfl⟩; exact hgA_mem h
  have hmemS_eq : ∀ t : Fin (s' + 1), t ≠ idx → g t ∈ A := fun t ht =>
    Finset.mem_erase.mpr ⟨fun heq => ht (hg heq), hg_mem t⟩
  let oneA : Fin m →₀ ℕ := ∑ h : Fin s', Finsupp.single (gA h) (1 : ℕ)
  have honeA_apply : ∀ i : Fin m, oneA i = if i ∈ A then 1 else 0 := by
    intro i
    have hsum_eval : ∀ (T : Finset (Fin s')),
        (∑ h ∈ T, Finsupp.single (gA h) (1 : ℕ)) i = ∑ h ∈ T, (Finsupp.single (gA h) (1 : ℕ)) i := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    dsimp [oneA]; rw [hsum_eval]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      let h₀ : Fin s' := eA.symm ⟨i, hi⟩
      have hgh₀ : gA h₀ = i := by simp [gA, h₀]
      rw [Finset.sum_eq_single h₀]
      · simp [hgh₀]
      · intro h _ hh₀
        have hne : gA h ≠ i := fun heq => hh₀ (hgA (heq.trans hgh₀.symm))
        simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro h _
      have hne : gA h ≠ i := fun heq => hi (heq ▸ hgA_mem h)
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
  have hmdeg_oneA : mdeg oneA = s' := by
    unfold mdeg; simp_rw [honeA_apply]; simp [hAcard]
  let V : MvPolynomial (Fin m) (ZMod p) := iterPDeriv gA Q
  have hV_coeff : ∀ β : Fin m →₀ ℕ,
      V.coeff β = (∏ h : Fin s', ((β (gA h) + 1 : ℕ) : ZMod p)) * Q.coeff (β + oneA) :=
    fun β => coeff_iterPDeriv gA hgA Q β
  have hV_D2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r V) = 0 := by
    intro r; dsimp [V]; rw [dirDeriv_iterPDeriv, dirDeriv_iterPDeriv, hD2 r, iterPDeriv_zero]
  have hV_props : ∀ β ∈ V.support,
      (β + oneA) ∈ Q.support ∧
      mdeg β = s' + 2 ∧
      (∀ i : Fin m, β i < p) ∧
      (∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ → β j₁ = 0 ∨ β j₂ = 0) := by
    intro β hβ
    have hne := mem_support_iff.mp hβ
    rw [hV_coeff] at hne
    have hQmem : (β + oneA) ∈ Q.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hdeg : mdeg β = s' + 2 := by
      have := hQh (β + oneA) hQmem
      rw [mdeg_add, hmdeg_oneA] at this; omega
    have hltp : ∀ i : Fin m, β i < p := by
      intro i
      have hlt : (β + oneA) i < p := by rw [← hQt] at hQmem; exact trunc_support_lt hQmem i
      simp only [Finsupp.add_apply] at hlt; omega
    have hno2 : ∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ → β j₁ = 0 ∨ β j₂ = 0 := by
      intro j₁ j₂ hj₁ hj₂ hne12
      by_contra hboth; push Not at hboth
      have hsub : insert j₁ (insert j₂ A) ⊆ (β + oneA).support := by
        intro x hx
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, honeA_apply]
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxA
        · omega
        · omega
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hxA)]; omega
      have hcard_le := Finset.card_le_card hsub
      have hcard_ins : (insert j₁ (insert j₂ A)).card = s' + 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hj₂, hAcard]
        simp [hj₁, hne12]
      have hmax_le := hmax (β + oneA) hQmem
      omega
    exact ⟨hQmem, hdeg, hltp, hno2⟩
  have hV_trunc : trunc p V = V := trunc_eq_self_iff.mpr (fun β hβ => (hV_props β hβ).2.2.1)
  have hV_homog : IsHomog (s' + 2) V := fun β hβ => (hV_props β hβ).2.1
  have hV_pderiv2_zero : ∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ → pderiv j₁ (pderiv j₂ V) = 0 := by
    intro j₁ j₂ hj₁ hj₂ hne12
    ext β
    rw [coeff_pderiv_clean, coeff_pderiv_clean, mcoeff_zero]
    by_cases hmem : β + Finsupp.single j₁ (1 : ℕ) + Finsupp.single j₂ (1 : ℕ) ∈ V.support
    · exfalso
      rcases (hV_props _ hmem).2.2.2 j₁ j₂ hj₁ hj₂ hne12 with h1 | h2
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h2; omega
    · have hz : V.coeff (β + Finsupp.single j₁ (1 : ℕ) + Finsupp.single j₂ (1 : ℕ)) = 0 := by
        simpa [mem_support_iff] using hmem
      simp [hz]
  have hi₀_active : pderiv i₀ V ≠ 0 := by
    have hsupp_ne : (iterPDeriv g Q).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hU_ne (MvPolynomial.support_eq_empty.mp he)
    rcases hsupp_ne with ⟨β, hβ⟩
    have hne := mem_support_iff.mp hβ
    rw [coeff_iterPDeriv g hg Q β] at hne
    have hQmem : (β + ∑ t : Fin (s' + 1), Finsupp.single (g t) (1 : ℕ)) ∈ Q.support :=
      mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hsum_eq : ∑ t : Fin (s' + 1), Finsupp.single (g t) (1 : ℕ) = oneA + Finsupp.single i₀ (1 : ℕ) := by
      have hsum_eval : ∀ (T : Finset (Fin (s' + 1))) (x : Fin m),
          (∑ t ∈ T, Finsupp.single (g t) (1 : ℕ)) x = ∑ t ∈ T, (Finsupp.single (g t) (1 : ℕ)) x := by
        intro T x
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      ext x
      rw [hsum_eval, Finsupp.add_apply, honeA_apply]
      by_cases hxS : x ∈ S
      · have hbi : ∃ t : Fin (s' + 1), g t = x := by
          have himg : Finset.univ.image g = S := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact hg_mem t
            · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin, hScard]
          rw [← himg] at hxS; rcases Finset.mem_image.mp hxS with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        rcases hbi with ⟨t, rfl⟩
        rw [Finset.sum_eq_single t]
        · by_cases hti : t = idx
          · subst hti; simp [i₀, hi₀_notA]
          · have htA : g t ∈ A := hmemS_eq t hti
            have hne' : g t ≠ i₀ := fun heq => hti (hg heq)
            simp [htA, Finsupp.single_eq_of_ne hne']
        · intro t' _ ht't
          exact Finsupp.single_eq_of_ne (fun heq => ht't (hg heq).symm)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hxA : x ∉ A := fun h => hxS (Finset.mem_of_mem_erase h)
        have hxi₀ : x ≠ i₀ := fun heq => hxS (heq ▸ hi₀S)
        simp only [hxA, ↓reduceIte, Finsupp.single_eq_of_ne hxi₀, add_zero]
        apply Finset.sum_eq_zero
        intro t _
        exact Finsupp.single_eq_of_ne (fun heq => hxS (heq ▸ hg_mem t))
    intro h0
    have hc := congrArg (fun f => f.coeff β) h0
    rw [coeff_pderiv_clean, hV_coeff, mcoeff_zero, add_assoc, add_comm (Finsupp.single i₀ (1 : ℕ)) oneA,
      ← hsum_eq] at hc
    have hlt_all : ∀ x : Fin m, (β + ∑ t : Fin (s' + 1), Finsupp.single (g t) (1 : ℕ)) x < p := by
      intro x; rw [← hQt] at hQmem; exact trunc_support_lt hQmem x
    have hmul_ne : ((β i₀ + 1 : ℕ) : ZMod p) ≠ 0 := by
      have hlt := hlt_all i₀
      rw [hsum_eq, Finsupp.add_apply, Finsupp.add_apply, honeA_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hi₀_notA), Finsupp.single_eq_same] at hlt
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
    have hprod_ne : (∏ h : Fin s', (((β + Finsupp.single i₀ (1 : ℕ)) (gA h) + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro h _
      have hlt := hlt_all (gA h)
      have hne_i : gA h ≠ i₀ := fun heq => hi₀_notA (heq ▸ hgA_mem h)
      rw [hsum_eq, Finsupp.add_apply, Finsupp.add_apply, honeA_apply,
        ite_eq_left_of_eq_true _ _ (eq_true (hgA_mem h)), Finsupp.single_eq_of_ne hne_i] at hlt
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne_i, add_zero]
      exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
    exact mul_ne_zero hmul_ne (mul_ne_zero hprod_ne (mem_support_iff.mp hQmem)) hc
  have hex_j₀ : ∃ j₀ : Fin m, j₀ ∉ A ∧ j₀ ≠ i₀ ∧ pderiv j₀ V ≠ 0 := by
    by_contra hno; push Not at hno
    have hV_only_S : ∀ β ∈ V.support, ∀ j : Fin m, j ∉ Set.range g → β j = 0 := by
      intro β hβ j hj
      have hjS : j ∉ S := by
        intro hmem
        have himg : Finset.univ.image g = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact hg_mem t
          · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin, hScard]
        rw [← himg] at hmem; rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
        exact hj ⟨t, rfl⟩
      have hjA : j ∉ A := fun h => hjS (Finset.mem_of_mem_erase h)
      have hji : j ≠ i₀ := fun heq => hjS (heq ▸ hi₀S)
      have hp0 := hno j hjA hji
      by_contra hβj
      have hpos : 0 < β j := Nat.pos_of_ne_zero hβj
      have hlt : β j < p := (hV_props β hβ).2.2.1 j
      have hc := congrArg (fun f => f.coeff (β - Finsupp.single j (1 : ℕ))) hp0
      rw [coeff_pderiv_clean, mcoeff_zero] at hc
      have hadd : β - Finsupp.single j (1 : ℕ) + Finsupp.single j (1 : ℕ) = β := by
        ext x; by_cases hxj : x = j
        · subst hxj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hxj]
      have hval : (β - Finsupp.single j (1 : ℕ)) j + 1 = β j := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, hval] at hc
      exact mul_ne_zero (natCast_ne_zero_of_pos_of_lt hpos hlt) (mem_support_iff.mp hβ) hc
    let restrictExp : (Fin m →₀ ℕ) → (Fin (s' + 1) →₀ ℕ) := fun β =>
      Finsupp.equivFunOnFinite.symm (fun t => β (g t))
    let V' : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∑ β ∈ V.support, monomial (restrictExp β) (V.coeff β)
    have hmap_r : ∀ β ∈ V.support, Finsupp.mapDomain g (restrictExp β) = β := by
      intro β hβ; ext x
      by_cases hx : x ∈ Set.range g
      · rcases hx with ⟨t, rfl⟩; rw [Finsupp.mapDomain_apply_of_injective hg]; rfl
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hx, hV_only_S β hβ x hx]
    have hV'_coeff : ∀ γ, V'.coeff γ = V.coeff (Finsupp.mapDomain g γ) := by
      intro γ; dsimp [V']; rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hmem : Finsupp.mapDomain g γ ∈ V.support
      · rw [Finset.sum_eq_single (Finsupp.mapDomain g γ)]
        · have heq : restrictExp (Finsupp.mapDomain g γ) = γ := by
            ext t; simp [restrictExp, Finsupp.mapDomain_apply_of_injective hg]
          simp [heq]
        · intro β hβ hne
          have hneq : restrictExp β ≠ γ := fun heq => hne (by rw [← heq, hmap_r β hβ])
          simp [hneq]
        · intro h; exact False.elim (h hmem)
      · have hz : V.coeff (Finsupp.mapDomain g γ) = 0 := by simpa [mem_support_iff] using hmem
        rw [hz]; apply Finset.sum_eq_zero; intro β hβ; split_ifs with heq
        · exfalso; exact hmem (by rw [← heq, hmap_r β hβ]; exact hβ)
        · rfl
    have hV_ne : V ≠ 0 := fun h0 => hi₀_active (by rw [h0, map_zero])
    have hV'_ne : V' ≠ 0 := by
      intro h0; apply hV_ne; ext β; rw [mcoeff_zero]
      by_cases hβ : β ∈ V.support
      · have := congrArg (fun f => f.coeff (restrictExp β)) h0
        rw [hV'_coeff, hmap_r β hβ, mcoeff_zero] at this; exact this
      · simpa [mem_support_iff] using hβ
    have hV'_trunc : trunc p V' = V' := trunc_eq_self_iff.mpr (fun γ hγ t => by
      have hmem : Finsupp.mapDomain g γ ∈ V.support := by
        rw [mem_support_iff, hV'_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hlt := (hV_props _ hmem).2.2.1 (g t)
      rwa [Finsupp.mapDomain_apply_of_injective hg] at hlt)
    have hV'_homog : IsHomog (s' + 2) V' := by
      intro γ hγ
      have hmem : Finsupp.mapDomain g γ ∈ V.support := by
        rw [mem_support_iff, hV'_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hdeg := (hV_props _ hmem).2.1
      have hmd : mdeg (Finsupp.mapDomain g γ) = mdeg γ := by
        unfold mdeg
        have h1 : (Finsupp.mapDomain g γ).sum (fun _ n => n) = ∑ i : Fin m, (Finsupp.mapDomain g γ) i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h2 : γ.sum (fun _ n => n) = ∑ t : Fin (s' + 1), γ t :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h3 : (Finsupp.mapDomain g γ).sum (fun _ n => n) = γ.sum (fun _ n => n) :=
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      omega
    obtain ⟨col, hB'det⟩ := exists_invertible_col_submatrix B hBdet g hg
    let B' : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t j => B (g t) (col j))
    have hV'_D2 : ∀ j : Fin (s' + 1), dirDeriv B' j (dirDeriv B' j V') = 0 := fun j =>
      restrict_dirVec_sq_eq_zero g hg V hV_only_S (fun i => B i (col j)) (hV_D2 (col j))
    have hle := deg_le_dim_of_dirDeriv_sq_eq_zero V' hV'_ne hV'_trunc hV'_homog B' hB'det hV'_D2
    omega
  have hactive_lines : ∀ j : Fin m, j ∉ A → pderiv j V ≠ 0 →
      let gj : Fin (s' + 1) → Fin m := Fin.snoc gA j
      ∃ W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p), IsUnit W.det ∧
        ∀ r : Fin m, (fun t => B (gj t) r) = 0 ∨
          ∃ a : Fin (s' + 1), ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => B (gj t) r) = μ • (fun t => W t a) := by
    intro j hjA hjne gj
    have hgj_inj : Function.Injective gj := by
      intro t₁ t₂ heq
      revert heq
      refine Fin.lastCases ?_ ?_ t₁ <;> refine Fin.lastCases ?_ ?_ t₂
      · intro _; rfl
      · intro h₂ heq; simp only [gj, Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hjA (heq ▸ hgA_mem h₂))
      · intro h₁ heq; simp only [gj, Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hjA (heq.symm ▸ hgA_mem h₁))
      · intro h₁ h₂ heq; simp only [gj, Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hgA heq)
    have hgj_supp : ∀ β ∈ (pderiv j V).support, ∀ i : Fin m, i ∉ Set.range gj → β i = 0 := by
      intro β hβ i hi
      have hmemV : β + Finsupp.single j (1 : ℕ) ∈ V.support := by
        have hne := mem_support_iff.mp hβ; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hiA : i ∉ A := by
        intro hA; rcases (hmemA_iff i).mp hA with ⟨h, rfl⟩
        exact hi ⟨Fin.castSucc h, by simp [gj]⟩
      have hij : i ≠ j := fun heq => hi ⟨Fin.last s', by simp [gj, heq]⟩
      rcases (hV_props _ hmemV).2.2.2 i j hiA hjA hij with h1 | h2
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij] at h1; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h2; omega
    let restrictExp : (Fin m →₀ ℕ) → (Fin (s' + 1) →₀ ℕ) := fun β =>
      Finsupp.equivFunOnFinite.symm (fun t => β (gj t))
    let Uj : MvPolynomial (Fin (s' + 1)) (ZMod p) :=
      ∑ β ∈ (pderiv j V).support, monomial (restrictExp β) ((pderiv j V).coeff β)
    have hmap_r : ∀ β ∈ (pderiv j V).support, Finsupp.mapDomain gj (restrictExp β) = β := by
      intro β hβ; ext x
      by_cases hx : x ∈ Set.range gj
      · rcases hx with ⟨t, rfl⟩; rw [Finsupp.mapDomain_apply_of_injective hgj_inj]; rfl
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hx, hgj_supp β hβ x hx]
    have hUj_coeff : ∀ γ, Uj.coeff γ = (pderiv j V).coeff (Finsupp.mapDomain gj γ) := by
      intro γ; dsimp [Uj]; rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V).support
      · rw [Finset.sum_eq_single (Finsupp.mapDomain gj γ)]
        · have heq : restrictExp (Finsupp.mapDomain gj γ) = γ := by
            ext t; simp [restrictExp, Finsupp.mapDomain_apply_of_injective hgj_inj]
          simp [heq]
        · intro β hβ hne
          have hneq : restrictExp β ≠ γ := fun heq => hne (by rw [← heq, hmap_r β hβ])
          simp [hneq]
        · intro h; exact False.elim (h hmem)
      · have hz : (pderiv j V).coeff (Finsupp.mapDomain gj γ) = 0 := by simpa [mem_support_iff] using hmem
        rw [hz]; apply Finset.sum_eq_zero; intro β hβ; split_ifs with heq
        · exfalso; exact hmem (by rw [← heq, hmap_r β hβ]; exact hβ)
        · rfl
    have hUj_ne : Uj ≠ 0 := by
      intro h0; apply hjne; ext β; rw [mcoeff_zero]
      by_cases hβ : β ∈ (pderiv j V).support
      · have := congrArg (fun f => f.coeff (restrictExp β)) h0
        rw [hUj_coeff, hmap_r β hβ, mcoeff_zero] at this; exact this
      · simpa [mem_support_iff] using hβ
    have hUj_trunc : trunc p Uj = Uj := trunc_eq_self_iff.mpr (fun γ hγ t => by
      have hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V).support := by
        rw [mem_support_iff, hUj_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hmemV : Finsupp.mapDomain gj γ + Finsupp.single j (1 : ℕ) ∈ V.support := by
        have hne := mem_support_iff.mp hmem; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hlt := (hV_props _ hmemV).2.2.1 (gj t)
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hgj_inj] at hlt; omega)
    have hUj_homog : IsHomog (s' + 1) Uj := by
      intro γ hγ
      have hmem : Finsupp.mapDomain gj γ ∈ (pderiv j V).support := by
        rw [mem_support_iff, hUj_coeff] at hγ; exact mem_support_iff.mpr hγ
      have hmemV : Finsupp.mapDomain gj γ + Finsupp.single j (1 : ℕ) ∈ V.support := by
        have hne := mem_support_iff.mp hmem; rw [coeff_pderiv_clean] at hne
        exact mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hdeg := (hV_props _ hmemV).2.1
      rw [mdeg_add, mdeg_single] at hdeg
      have hmd : mdeg (Finsupp.mapDomain gj γ) = mdeg γ := by
        unfold mdeg
        have h1 : (Finsupp.mapDomain gj γ).sum (fun _ n => n) = ∑ i : Fin m, (Finsupp.mapDomain gj γ) i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h2 : γ.sum (fun _ n => n) = ∑ t : Fin (s' + 1), γ t :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h3 : (Finsupp.mapDomain gj γ).sum (fun _ n => n) = γ.sum (fun _ n => n) :=
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      omega
    have hUj_dirVec : ∀ r : Fin m,
        dirVec (fun t => B (gj t) r) (dirVec (fun t => B (gj t) r) Uj) = 0 := by
      intro r
      have hpD2 : dirDeriv B r (dirDeriv B r (pderiv j V)) = 0 := by
        rw [← pderiv_dirDeriv, ← pderiv_dirDeriv, hV_D2 r, map_zero]
      exact restrict_dirVec_sq_eq_zero gj hgj_inj (pderiv j V) hgj_supp (fun i => B i r) hpD2
    obtain ⟨col, hWdet⟩ := exists_invertible_col_submatrix B hBdet gj hgj_inj
    let W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t a => B (gj t) (col a))
    let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := W⁻¹
    have hMdet : IsUnit M.det :=
      isUnit_iff_exists_inv.mpr ⟨W.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul W hWdet, Matrix.det_one]⟩
    have hMinv : M⁻¹ = W := Matrix.nonsing_inv_nonsing_inv W hWdet
    have hUj_D2 : ∀ a : Fin (s' + 1), dirDeriv M⁻¹ a (dirDeriv M⁻¹ a Uj) = 0 := by
      intro a; rw [hMinv]; exact hUj_dirVec (col a)
    obtain ⟨c, hUj_eq⟩ := eq_C_mul_trunc_rowProd_of_dirDeriv_sq_eq_zero M hMdet Uj hUj_trunc hUj_homog hUj_D2
    have hc_ne : c ≠ 0 := fun hc0 => hUj_ne (by rw [hUj_eq, hc0, map_zero, zero_mul])
    refine ⟨W, hWdet, ?_⟩
    intro r
    let v : Fin (s' + 1) → ZMod p := fun t => B (gj t) r
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · right
      have hmv_at_most := mulVec_at_most_one_nonzero_of_dirVec_sq_rowProd hp5 M hMdet c hc_ne v
        (by rw [← hUj_eq]; exact hUj_dirVec r)
      have hmv_ne : M.mulVec v ≠ 0 := by
        intro h0; apply hv0
        have h1 := congrArg (W.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have hex_a : ∃ a : Fin (s' + 1), M.mulVec v a ≠ 0 := by
        by_contra hall; push Not at hall; exact hmv_ne (funext hall)
      rcases hex_a with ⟨a, ha⟩
      refine ⟨a, M.mulVec v a, ha, ?_⟩
      have hmv_eq : M.mulVec v = M.mulVec v a • Pi.single a (1 : ZMod p) := by
        ext b
        by_cases hba : b = a
        · subst b; simp
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hba, mul_zero]
          exact (hmv_at_most b a hba).resolve_right ha
      have hback := congrArg (W.mulVec) hmv_eq
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWdet, Matrix.one_mulVec, Matrix.mulVec_smul] at hback
      ext t
      have ht := congrFun hback t
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using ht
  by_contra hno_vert
  push Not at hno_vert
  have hno_vert' : ∀ r : Fin m, (∀ h : Fin s', B (gA h) r = 0) → B i₀ r = 0 := by
    intro r h0
    by_contra hne
    rcases hno_vert r hne with ⟨t, ht_ne, ht_nz⟩
    have htA : g t ∈ A := hmemS_eq t ht_ne
    rcases (hmemA_iff (g t)).mp htA with ⟨h, hh⟩
    exact ht_nz (hh ▸ h0 h)
  let gi₀ : Fin (s' + 1) → Fin m := Fin.snoc gA i₀
  have hgi₀_inj : Function.Injective gi₀ := by
    intro t₁ t₂ heq
    revert heq
    refine Fin.lastCases ?_ ?_ t₁ <;> refine Fin.lastCases ?_ ?_ t₂
    · intro _; rfl
    · intro h₂ heq; simp only [gi₀, Fin.snoc_last, Fin.snoc_castSucc] at heq
      exact False.elim (hi₀_notA (heq ▸ hgA_mem h₂))
    · intro h₁ heq; simp only [gi₀, Fin.snoc_last, Fin.snoc_castSucc] at heq
      exact False.elim (hi₀_notA (heq.symm ▸ hgA_mem h₁))
    · intro h₁ h₂ heq; simp only [gi₀, Fin.snoc_castSucc] at heq
      exact congrArg Fin.castSucc (hgA heq)
  obtain ⟨W₀, hW₀det, hW₀lines⟩ := hactive_lines i₀ hi₀_notA hi₀_active
  have hW₀hit : ∀ a : Fin (s' + 1), ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧
      (fun t => B (gi₀ t) r) = μ • (fun t => W₀ t a) :=
    every_line_hit_of_spanning_cols B hBdet gi₀ hgi₀_inj W₀ hW₀det hW₀lines
  let proj : Fin (s' + 1) → (Fin s' → ZMod p) := fun a h => W₀ (Fin.castSucc h) a
  have hproj_ne : ∀ a : Fin (s' + 1), proj a ≠ 0 := by
    intro a h0
    rcases hW₀hit a with ⟨r, μ, hμ, hcol⟩
    have hA0 : ∀ h : Fin s', B (gA h) r = 0 := by
      intro h
      have ht := congrFun hcol (Fin.castSucc h)
      have hp0 := congrFun h0 h
      simp only [gi₀, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at ht
      change W₀ (Fin.castSucc h) a = 0 at hp0
      rw [hp0, mul_zero] at ht; exact ht
    have hi0 : B i₀ r = 0 := hno_vert' r hA0
    have hWcol0 : (fun t => W₀ t a) = 0 := by
      ext t
      have ht := congrFun hcol t
      simp only [Pi.smul_apply, smul_eq_mul] at ht
      have hBt0 : B (gi₀ t) r = 0 := by
        refine Fin.lastCases ?_ ?_ t
        · simpa [gi₀] using hi0
        · intro h; simpa [gi₀] using hA0 h
      rw [hBt0] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left hμ
    have hmul0 : W₀.mulVec (Pi.single a (1 : ZMod p)) = 0 := by
      ext t; simp [Matrix.mulVec, dotProduct, Pi.single_apply, congrFun hWcol0 t]
    have h1 := congrArg (W₀⁻¹.mulVec) hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W₀ hW₀det, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h10 := congrFun h1 a; simp at h10
  by_cases hprop : ∃ a₁ a₂ : Fin (s' + 1), a₁ ≠ a₂ ∧ ∃ lam : ZMod p, proj a₁ = lam • proj a₂
  · -- CASE 2: apply `no_split_lift_in_normalized_coords`!
    rcases hprop with ⟨a₁, a₂, ha12, lam_p, hproj_eq⟩
    have hlam_ne : lam_p ≠ 0 := by
      intro hz; rw [hz, zero_smul] at hproj_eq; exact hproj_ne a₁ hproj_eq
    have hcard_er : (Finset.univ.erase a₂).card = s' := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₂), Finset.card_univ, Fintype.card_fin]; omega
    let eBase : Fin s' ≃ (Finset.univ.erase a₂) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_er])).symm
    let baseIdx : Fin s' → Fin (s' + 1) := fun h => (eBase h).val
    let l₀ : Fin s' := eBase.symm ⟨a₁, Finset.mem_erase.mpr ⟨ha12, Finset.mem_univ a₁⟩⟩
    have hl₀_eq : baseIdx l₀ = a₁ := by simp [baseIdx, l₀]
    let T_mat : Matrix (Fin s') (Fin s') (ZMod p) := Matrix.of (fun r h => proj (baseIdx h) r)
    let R_mat : Matrix (Fin s') (Fin s') (ZMod p) := Matrix.of (fun h u =>
      W₀⁻¹ (baseIdx h) (Fin.castSucc u) +
        if h = l₀ then lam_p⁻¹ * W₀⁻¹ a₂ (Fin.castSucc u) else 0)
    have hTR : T_mat * R_mat = 1 := by
      ext r u
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hWW : (W₀ * W₀⁻¹) (Fin.castSucc r) (Fin.castSucc u) = if r = u then 1 else 0 := by
        rw [Matrix.mul_nonsing_inv W₀ hW₀det, Matrix.one_apply]
        by_cases hru : r = u
        · subst hru; simp
        · have hne : Fin.castSucc r ≠ Fin.castSucc u := fun heq => hru (Fin.castSucc_injective s' heq)
          simp [hru, hne]
      rw [← hWW, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₂)]
      have hsum_er : ∑ x ∈ Finset.univ.erase a₂, W₀ (Fin.castSucc r) x * W₀⁻¹ x (Fin.castSucc u) =
          ∑ h : Fin s', proj (baseIdx h) r * W₀⁻¹ (baseIdx h) (Fin.castSucc u) := by
        symm
        refine Finset.sum_bij (fun h _ => baseIdx h) (fun h _ => (eBase h).2)
          (fun h₁ _ h₂ _ heq => eBase.injective (Subtype.ext heq))
          (fun x hx => ⟨eBase.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [baseIdx]⟩) ?_
        intro h _; rfl
      rw [hsum_er]
      have hextra : W₀ (Fin.castSucc r) a₂ * W₀⁻¹ a₂ (Fin.castSucc u) =
          ∑ h : Fin s', proj (baseIdx h) r * (if h = l₀ then lam_p⁻¹ * W₀⁻¹ a₂ (Fin.castSucc u) else 0) := by
        rw [Finset.sum_eq_single l₀]
        · simp only [↓reduceIte, hl₀_eq]
          have hp := congrFun hproj_eq r
          simp only [Pi.smul_apply, smul_eq_mul] at hp
          rw [hp]; change proj a₂ r * W₀⁻¹ a₂ (Fin.castSucc u) = lam_p * proj a₂ r * (lam_p⁻¹ * W₀⁻¹ a₂ (Fin.castSucc u))
          rw [show lam_p * proj a₂ r * (lam_p⁻¹ * W₀⁻¹ a₂ (Fin.castSucc u)) =
            (lam_p * lam_p⁻¹) * (proj a₂ r * W₀⁻¹ a₂ (Fin.castSucc u)) by ring, mul_inv_cancel₀ hlam_ne, one_mul]
        · intro h _ hhl; simp [hhl]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hextra, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _; simp only [T_mat, R_mat, Matrix.of_apply]; ring
    have hTdet : IsUnit T_mat.det :=
      isUnit_iff_exists_inv.mpr ⟨R_mat.det, by rw [← Matrix.det_mul, hTR, Matrix.det_one]⟩
    let Φ : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.of (fun r c =>
      if hr : r ∈ A then
        if hc : c ∈ A then T_mat (eA.symm ⟨r, hr⟩) (eA.symm ⟨c, hc⟩) else 0
      else if r = c then 1 else 0)
    let Φ_inv : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.of (fun r c =>
      if hr : r ∈ A then
        if hc : c ∈ A then T_mat⁻¹ (eA.symm ⟨r, hr⟩) (eA.symm ⟨c, hc⟩) else 0
      else if r = c then 1 else 0)
    have hΦ_mul : Φ * Φ_inv = 1 := by
      ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hr : r ∈ A
      · by_cases hc : c ∈ A
        · rw [← Finset.sum_subset (Finset.subset_univ A)]
          · have hsumA : ∑ x ∈ A, Φ r x * Φ_inv x c =
                ∑ h : Fin s', T_mat (eA.symm ⟨r, hr⟩) h * T_mat⁻¹ h (eA.symm ⟨c, hc⟩) := by
              symm
              refine Finset.sum_bij (fun h _ => gA h) (fun h _ => hgA_mem h)
                (fun h₁ _ h₂ _ heq => hgA heq) (fun x hx => ⟨eA.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [gA]⟩) ?_
              intro h _
              have hmem : gA h ∈ A := hgA_mem h
              have heq : eA.symm ⟨gA h, hmem⟩ = h := by simp [gA]
              simp only [Φ, Φ_inv, Matrix.of_apply, hr, hc, hmem, ↓reduceDIte, heq]
            rw [hsumA, ← Matrix.mul_apply, Matrix.mul_nonsing_inv T_mat hTdet, Matrix.one_apply]
            by_cases hrc : r = c
            · subst c; simp
            · have hne : eA.symm ⟨r, hr⟩ ≠ eA.symm ⟨c, hc⟩ := fun heq =>
                hrc (congrArg Subtype.val (eA.symm.injective heq))
              simp [hrc, hne]
          · intro x _ hx; simp [Φ, hr, hx]
        · have hrc : r ≠ c := fun heq => hc (heq ▸ hr)
          simp only [hrc, ↓reduceIte]
          apply Finset.sum_eq_zero; intro x _
          by_cases hx : x ∈ A
          · simp [Φ_inv, hx, hc]
          · simp [Φ, hr, hx]
      · rw [Finset.sum_eq_single r]
        · by_cases hrc : r = c
          · subst c; simp [Φ, Φ_inv, hr]
          · simp [Φ, Φ_inv, hr, hrc]
        · intro x _ hxr; simp [Φ, hr, hxr.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    have hΦ_det : IsUnit Φ.det :=
      isUnit_iff_exists_inv.mpr ⟨Φ_inv.det, by rw [← Matrix.det_mul, hΦ_mul, Matrix.det_one]⟩
    have hΦ_inv_eq : Φ_inv = Φ⁻¹ := by
      calc Φ_inv = 1 * Φ_inv := (Matrix.one_mul Φ_inv).symm
        _ = (Φ⁻¹ * Φ) * Φ_inv := by rw [Matrix.nonsing_inv_mul Φ hΦ_det]
        _ = Φ⁻¹ * (Φ * Φ_inv) := Matrix.mul_assoc _ _ _
        _ = Φ⁻¹ := by rw [hΦ_mul, Matrix.mul_one]
    have hΦ_inv_mul : Φ_inv * Φ = 1 := by rw [hΦ_inv_eq, Matrix.nonsing_inv_mul Φ hΦ_det]
    have hΦ_inv_det : IsUnit Φ_inv.det :=
      isUnit_iff_exists_inv.mpr ⟨Φ.det, by rw [← Matrix.det_mul, hΦ_inv_mul, Matrix.det_one]⟩
    let B' : Matrix (Fin m) (Fin m) (ZMod p) := Φ_inv * B
    have hB'det : IsUnit B'.det := by rw [Matrix.det_mul]; exact hΦ_inv_det.mul hBdet
    let V' : MvPolynomial (Fin m) (ZMod p) := trunc p (linSubst Φ V)
    have hV'_trunc : trunc p V' = V' := trunc_idem _
    have hV'_homog : IsHomog (s' + 2) V' := isHomog_trunc (isHomog_linSubst Φ hV_homog)
    have hV'_D2 : ∀ r : Fin m, dirDeriv B' r (dirDeriv B' r V') = 0 := by
      intro r; dsimp [V']
      rw [dirDeriv_trunc, dirDeriv_trunc, dirDeriv_linSubst_general, dirDeriv_linSubst_general]
      have hmul : Φ * B' = B := by dsimp [B']; rw [← Matrix.mul_assoc, hΦ_mul, Matrix.one_mul]
      rw [hmul, hV_D2 r, map_zero, trunc_zero]
    have hpderiv_V' : ∀ j : Fin m, j ∉ A → pderiv j V' = trunc p (linSubst Φ (pderiv j V)) := by
      intro j hjA; dsimp [V']
      rw [pderiv_trunc, ← dirVec_single, dirVec_linSubst]
      have hΦej : Φ.mulVec (Pi.single j (1 : ZMod p)) = Pi.single j (1 : ZMod p) := by
        ext r; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · by_cases hr : r ∈ A
          · have hrj : r ≠ j := fun heq => hjA (heq ▸ hr); simp [Φ, hr, hjA, hrj]
          · simp [Φ, hr]
        · intro x _ hxj; simp [hxj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hΦej, dirVec_single]
    have hV'_no2 : ∀ j₁ j₂ : Fin m, j₁ ∉ A → j₂ ∉ A → j₁ ≠ j₂ → pderiv j₁ (pderiv j₂ V') = 0 := by
      intro j₁ j₂ hj₁ hj₂ hne
      rw [hpderiv_V' j₂ hj₂, pderiv_trunc, ← dirVec_single, dirVec_linSubst]
      have hΦej : Φ.mulVec (Pi.single j₁ (1 : ZMod p)) = Pi.single j₁ (1 : ZMod p) := by
        ext r; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single j₁]
        · by_cases hr : r ∈ A
          · have hrj : r ≠ j₁ := fun heq => hj₁ (heq ▸ hr); simp [Φ, hr, hj₁, hrj]
          · simp [Φ, hr]
        · intro x _ hxj; simp [hxj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hΦej, dirVec_single, hV_pderiv2_zero j₁ j₂ hj₁ hj₂ hne, map_zero, trunc_zero]
    have hi₀_act' : pderiv i₀ V' ≠ 0 := by
      intro h0
      rw [hpderiv_V' i₀ hi₀_notA] at h0
      have hback := congrArg (fun f => trunc p (linSubst Φ_inv f)) h0
      rw [map_zero, trunc_zero, trunc_linSubst_trunc] at hback
      have hcomp : linSubst Φ_inv (linSubst Φ (pderiv i₀ V)) = pderiv i₀ V := by
        have := congrArg (fun φ => φ (pderiv i₀ V)) (linSubst_comp Φ_inv Φ)
        simp only [AlgHom.comp_apply, hΦ_mul, linSubst_one, AlgHom.id_apply] at this; exact this
      rw [hcomp, ← pderiv_trunc, hV_trunc] at hback
      exact hi₀_active hback
    have hB'_out : ∀ j : Fin m, j ∉ A → ∀ r : Fin m, B' j r = B j r := by
      intro j hjA r; dsimp [B']; rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [Φ_inv, hjA]
      · intro x _ hxj; simp [Φ_inv, hjA, hxj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hB'_A : ∀ h : Fin s', ∀ r : Fin m, B' (gA h) r = (T_mat⁻¹.mulVec (fun h' => B (gA h') r)) h := by
      intro h r; dsimp [B']; rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · symm
        refine Finset.sum_bij (fun h' _ => gA h') (fun h' _ => hgA_mem h')
          (fun h₁ _ h₂ _ heq => hgA heq) (fun x hx => ⟨eA.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [gA]⟩) ?_
        intro h' _
        have hmem1 : gA h ∈ A := hgA_mem h
        have hmem2 : gA h' ∈ A := hgA_mem h'
        have heq1 : eA.symm ⟨gA h, hmem1⟩ = h := by simp [gA]
        have heq2 : eA.symm ⟨gA h', hmem2⟩ = h' := by simp [gA]
        simp only [Φ_inv, Matrix.of_apply, hmem1, hmem2, ↓reduceDIte, heq1, heq2]
      · intro x _ hx; simp [Φ_inv, hgA_mem h, hx]
    have hB'_A_class : ∀ r : Fin m,
        (∀ h : Fin s', B' (gA h) r = 0) ∨
        ∃ h₀ : Fin s', ∃ μ : ZMod p, μ ≠ 0 ∧ ∀ h : Fin s', B' (gA h) r = if h = h₀ then μ else 0 := by
      intro r
      rcases hW₀lines r with h0 | ⟨a, μ, hμ, hcol⟩
      · left; intro h; rw [hB'_A h r]
        have hBA0 : (fun h' => B (gA h') r) = 0 := by
          ext h'; have := congrFun h0 (Fin.castSucc h'); simpa [gi₀] using this
        rw [hBA0, Matrix.mulVec_zero]; rfl
      · right
        have hBA : (fun h' => B (gA h') r) = μ • proj a := by
          ext h'; have := congrFun hcol (Fin.castSucc h'); simpa [gi₀, proj] using this
        by_cases ha : a = a₂
        · subst a
          refine ⟨l₀, μ * lam_p⁻¹, mul_ne_zero hμ (inv_ne_zero hlam_ne), ?_⟩
          intro h; rw [hB'_A h r, hBA]
          have hp2 : proj a₂ = lam_p⁻¹ • T_mat.mulVec (Pi.single l₀ (1 : ZMod p)) := by
            ext u
            have hTcol : T_mat.mulVec (Pi.single l₀ (1 : ZMod p)) u = proj a₁ u := by
              simp [T_mat, Matrix.mulVec, dotProduct, Pi.single_apply, hl₀_eq]
            rw [Pi.smul_apply, smul_eq_mul, hTcol]
            have := congrFun hproj_eq u; simp only [Pi.smul_apply, smul_eq_mul] at this
            rw [this, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
          rw [hp2, smul_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul T_mat hTdet, Matrix.one_mulVec]
          simp [Pi.single_apply]
        · let h₀ : Fin s' := eBase.symm ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
          have hbh₀ : baseIdx h₀ = a := by simp [baseIdx, h₀]
          refine ⟨h₀, μ, hμ, ?_⟩
          intro h; rw [hB'_A h r, hBA]
          have hpa : proj a = T_mat.mulVec (Pi.single h₀ (1 : ZMod p)) := by
            ext u; simp [T_mat, Matrix.mulVec, dotProduct, Pi.single_apply, hbh₀]
          rw [hpa, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul T_mat hTdet, Matrix.one_mulVec]
          simp [Pi.single_apply]
    have hB'_A_hit : ∀ h₀ : Fin s', ∃ r : Fin m, ∃ μ : ZMod p, μ ≠ 0 ∧
        ∀ h : Fin s', B' (gA h) r = if h = h₀ then μ else 0 := by
      intro h₀
      rcases hW₀hit (baseIdx h₀) with ⟨r, μ, hμ, hcol⟩
      refine ⟨r, μ, hμ, ?_⟩
      intro h; rw [hB'_A h r]
      have hBA : (fun h' => B (gA h') r) = μ • T_mat.mulVec (Pi.single h₀ (1 : ZMod p)) := by
        ext h'; have := congrFun hcol (Fin.castSucc h')
        simp only [gi₀, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at this
        rw [this, Pi.smul_apply, smul_eq_mul]
        congr 1; simp [T_mat, Matrix.mulVec, dotProduct, Pi.single_apply, proj]
      rw [hBA, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul T_mat hTdet, Matrix.one_mulVec]
      simp [Pi.single_apply]
    have hi₀_two_slopes : ∃ r₁ r₂ : Fin m, ∃ μ₁ μ₂ : ZMod p, μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
        (∀ h : Fin s', B' (gA h) r₁ = if h = l₀ then μ₁ else 0) ∧
        (∀ h : Fin s', B' (gA h) r₂ = if h = l₀ then μ₂ else 0) ∧
        B' i₀ r₁ * μ₁⁻¹ ≠ B' i₀ r₂ * μ₂⁻¹ := by
      rcases hW₀hit a₁ with ⟨r₁, ν₁, hν₁, hcol₁⟩
      rcases hW₀hit a₂ with ⟨r₂, ν₂, hν₂, hcol₂⟩
      refine ⟨r₁, r₂, ν₁, ν₂ * lam_p⁻¹, hν₁, mul_ne_zero hν₂ (inv_ne_zero hlam_ne), ?_, ?_, ?_⟩
      · intro h; rw [hB'_A h r₁]
        have hBA : (fun h' => B (gA h') r₁) = ν₁ • T_mat.mulVec (Pi.single l₀ (1 : ZMod p)) := by
          ext h'; have := congrFun hcol₁ (Fin.castSucc h')
          simp only [gi₀, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at this
          rw [this, Pi.smul_apply, smul_eq_mul]
          congr 1; simp [T_mat, Matrix.mulVec, dotProduct, Pi.single_apply, proj, hl₀_eq]
        rw [hBA, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul T_mat hTdet, Matrix.one_mulVec]
        simp [Pi.single_apply]
      · intro h; rw [hB'_A h r₂]
        have hBA : (fun h' => B (gA h') r₂) = (ν₂ * lam_p⁻¹) • T_mat.mulVec (Pi.single l₀ (1 : ZMod p)) := by
          ext h'; have := congrFun hcol₂ (Fin.castSucc h')
          simp only [gi₀, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at this
          rw [this]
          have hT : T_mat.mulVec (Pi.single l₀ (1 : ZMod p)) h' = proj a₁ h' := by
            simp [T_mat, Matrix.mulVec, dotProduct, Pi.single_apply, hl₀_eq]
          rw [Pi.smul_apply, smul_eq_mul, hT]
          have hp := congrFun hproj_eq h'; simp only [Pi.smul_apply, smul_eq_mul] at hp
          rw [hp]; change ν₂ * proj a₂ h' = ν₂ * lam_p⁻¹ * (lam_p * proj a₂ h')
          rw [mul_assoc ν₂, ← mul_assoc lam_p⁻¹, inv_mul_cancel₀ hlam_ne, one_mul]
        rw [hBA, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul T_mat hTdet, Matrix.one_mulVec]
        simp [Pi.single_apply]
      · intro heq
        have h1 : B' i₀ r₁ = ν₁ * W₀ (Fin.last s') a₁ := by
          rw [hB'_out i₀ hi₀_notA r₁]; have := congrFun hcol₁ (Fin.last s'); simpa [gi₀] using this
        have h2 : B' i₀ r₂ = ν₂ * W₀ (Fin.last s') a₂ := by
          rw [hB'_out i₀ hi₀_notA r₂]; have := congrFun hcol₂ (Fin.last s'); simpa [gi₀] using this
        rw [h1, h2] at heq
        have hsimp1 : ν₁ * W₀ (Fin.last s') a₁ * ν₁⁻¹ = W₀ (Fin.last s') a₁ := by
          rw [mul_comm ν₁, mul_assoc, mul_inv_cancel₀ hν₁, mul_one]
        have hsimp2 : ν₂ * W₀ (Fin.last s') a₂ * (ν₂ * lam_p⁻¹)⁻¹ = lam_p * W₀ (Fin.last s') a₂ := by
          rw [mul_inv, inv_inv,
            show ν₂ * W₀ (Fin.last s') a₂ * (ν₂⁻¹ * lam_p) = (ν₂ * ν₂⁻¹) * (lam_p * W₀ (Fin.last s') a₂) by ring,
            mul_inv_cancel₀ hν₂, one_mul]
        rw [hsimp1, hsimp2] at heq
        have hcols_eq : (fun t => W₀ t a₁) = lam_p • (fun t => W₀ t a₂) := by
          ext t; refine Fin.lastCases ?_ ?_ t
          · simp [heq]
          · intro h; exact congrFun hproj_eq h
        let v : Fin (s' + 1) → ZMod p := Pi.single a₁ (1 : ZMod p) - lam_p • Pi.single a₂ (1 : ZMod p)
        have hWv : W₀.mulVec v = 0 := by
          ext t
          simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Pi.zero_apply]
          rw [Finset.sum_eq_add a₁ a₂ ha12]
          · simp only [↓reduceIte, ha12, ha12.symm, mul_one, mul_zero, sub_zero, zero_sub, mul_neg]
            have := congrFun hcols_eq t; simp only [Pi.smul_apply, smul_eq_mul] at this
            rw [this]; ring
          · intro x _ ⟨hx1, hx2⟩; simp [hx1, hx2]
          · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hv0 : v = 0 := by
          have hinv := congrArg (W₀⁻¹.mulVec) hWv
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W₀ hW₀det, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          exact hinv
        have := congrFun hv0 a₁; simp [v, ha12] at this
    exact no_split_lift_in_normalized_coords hp5 A gA hgA hgA_mem hmemA_iff B' hB'det V'
      hV'_trunc hV'_homog hV'_D2 hV'_no2 hB'_A_class hB'_A_hit l₀ i₀ hi₀_notA hi₀_act' hi₀_two_slopes
  · -- CASE 1: all `s' + 1` projected lines `proj a` are pairwise nonproportional!
    push Not at hprop
    rcases hex_j₀ with ⟨j₀, hj₀A, hj₀_ne, hj₀_act⟩
    let gj₀ : Fin (s' + 1) → Fin m := Fin.snoc gA j₀
    obtain ⟨W₁, hW₁det, hW₁lines⟩ := hactive_lines j₀ hj₀A hj₀_act
    have hmap_ex : ∀ a : Fin (s' + 1), ∃ b : Fin (s' + 1), ∃ ν : ZMod p, ν ≠ 0 ∧
        (fun h => W₁ (Fin.castSucc h) b) = ν • proj a := by
      intro a
      rcases hW₀hit a with ⟨r, μ, hμ, hcol⟩
      have hBA : (fun h => B (gA h) r) = μ • proj a := by
        ext h; have := congrFun hcol (Fin.castSucc h); simpa [gi₀, proj] using this
      rcases hW₁lines r with h0 | ⟨b, η, hη, hcol₁⟩
      · exfalso
        have hBA0 : (fun h => B (gA h) r) = 0 := by
          ext h; have := congrFun h0 (Fin.castSucc h); simpa [gj₀] using this
        rw [hBA0] at hBA
        have : proj a = 0 := by
          have := congrArg (μ⁻¹ • ·) hBA.symm; rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul, smul_zero] at this
        exact hproj_ne a this
      · refine ⟨b, η⁻¹ * μ, mul_ne_zero (inv_ne_zero hη) hμ, ?_⟩
        ext h
        have h1 := congrFun hcol₁ (Fin.castSucc h)
        have h2 := congrFun hBA h
        simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [h2] at h1
        have h3 := congrArg (η⁻¹ * ·) h1.symm
        rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul] at h3
        rw [h3]; ring
    let φ : Fin (s' + 1) → Fin (s' + 1) := fun a => Classical.choose (hmap_ex a)
    let νφ : Fin (s' + 1) → ZMod p := fun a => Classical.choose (Classical.choose_spec (hmap_ex a))
    have hνφ_ne : ∀ a, νφ a ≠ 0 := fun a => (Classical.choose_spec (Classical.choose_spec (hmap_ex a))).1
    have hφ_eq : ∀ a, (fun h => W₁ (Fin.castSucc h) (φ a)) = νφ a • proj a :=
      fun a => (Classical.choose_spec (Classical.choose_spec (hmap_ex a))).2
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ heq
      by_contra hne
      have h1 := hφ_eq a₁
      rw [heq, hφ_eq a₂] at h1
      have h2 : proj a₁ = ((νφ a₁)⁻¹ * νφ a₂) • proj a₂ := by
        have := congrArg ((νφ a₁)⁻¹ • ·) h1.symm
        simpa [smul_smul, inv_mul_cancel₀ (hνφ_ne a₁)] using this
      exact hprop a₁ a₂ hne ((νφ a₁)⁻¹ * νφ a₂) h2
    have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
    let σ : Fin (s' + 1) → ZMod p := fun a => (νφ a)⁻¹ * W₁ (Fin.last s') (φ a)
    let tag : Fin (s' + 1) → (Fin m → ZMod p) := fun a r =>
      if h : ∃ μ : ZMod p, μ ≠ 0 ∧ (fun t => B (gi₀ t) r) = μ • (fun t => W₀ t a)
      then Classical.choose h else 0
    have htag_uniq : ∀ r : Fin m, ∀ a₁ a₂ : Fin (s' + 1), a₁ ≠ a₂ →
        (∃ μ₁ : ZMod p, μ₁ ≠ 0 ∧ (fun t => B (gi₀ t) r) = μ₁ • (fun t => W₀ t a₁)) →
        ¬ (∃ μ₂ : ZMod p, μ₂ ≠ 0 ∧ (fun t => B (gi₀ t) r) = μ₂ • (fun t => W₀ t a₂)) := by
      rintro r a₁ a₂ hne ⟨μ₁, hμ₁, h1⟩ ⟨μ₂, hμ₂, h2⟩
      have hA : μ₁ • proj a₁ = μ₂ • proj a₂ := by
        ext h
        have e1 := congrFun h1 (Fin.castSucc h)
        have e2 := congrFun h2 (Fin.castSucc h)
        rw [e1] at e2; simpa [proj] using e2
      have h3 : proj a₁ = (μ₁⁻¹ * μ₂) • proj a₂ := by
        have := congrArg (μ₁⁻¹ • ·) hA
        simpa [smul_smul, inv_mul_cancel₀ hμ₁] using this
      exact hprop a₁ a₂ hne (μ₁⁻¹ * μ₂) h3
    have hrow_A : ∀ h : Fin s', ∀ r : Fin m, B (gA h) r = ∑ a : Fin (s' + 1), proj a h * tag a r := by
      intro h r
      rcases hW₀lines r with h0 | ⟨a, μ, hμ, hcol⟩
      · have hzero : ∀ b : Fin (s' + 1), tag b r = 0 := by
          intro b
          have hnot : ¬ ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t b) := by
            rintro ⟨ν, hν, heq⟩; rw [h0] at heq
            have hA : proj b = 0 := by
              ext u; have := congrFun heq (Fin.castSucc u)
              simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
              exact (mul_eq_zero.mp this.symm).resolve_left hν
            exact hproj_ne b hA
          simp [tag, hnot]
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        have := congrFun h0 (Fin.castSucc h); simpa [gi₀] using this
      · rw [Finset.sum_eq_single a]
        · have hex : ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t a) := ⟨μ, hμ, hcol⟩
          have hspec := Classical.choose_spec hex
          have h1 := congrFun hspec.2 (Fin.castSucc h)
          simp only [tag, hex, ↓reduceDIte, gi₀, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at h1 ⊢
          rw [h1]; dsimp [proj]; ring
        · intro b _ hba
          have hnot := htag_uniq r a b hba.symm ⟨μ, hμ, hcol⟩
          simp [tag, hnot]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hrow_i₀ : ∀ r : Fin m, B i₀ r = ∑ a : Fin (s' + 1), W₀ (Fin.last s') a * tag a r := by
      intro r
      rcases hW₀lines r with h0 | ⟨a, μ, hμ, hcol⟩
      · have hzero : ∀ b : Fin (s' + 1), tag b r = 0 := by
          intro b
          have hnot : ¬ ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t b) := by
            rintro ⟨ν, hν, heq⟩; rw [h0] at heq
            have hA : proj b = 0 := by
              ext u; have := congrFun heq (Fin.castSucc u)
              simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
              exact (mul_eq_zero.mp this.symm).resolve_left hν
            exact hproj_ne b hA
          simp [tag, hnot]
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        have := congrFun h0 (Fin.last s'); simpa [gi₀] using this
      · rw [Finset.sum_eq_single a]
        · have hex : ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t a) := ⟨μ, hμ, hcol⟩
          have hspec := Classical.choose_spec hex
          have h1 := congrFun hspec.2 (Fin.last s')
          simp only [tag, hex, ↓reduceDIte, gi₀, Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at h1 ⊢
          rw [h1]; ring
        · intro b _ hba
          have hnot := htag_uniq r a b hba.symm ⟨μ, hμ, hcol⟩
          simp [tag, hnot]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hrow_j₀ : ∀ r : Fin m, B j₀ r = ∑ a : Fin (s' + 1), σ a * tag a r := by
      intro r
      rcases hW₀lines r with h0 | ⟨a, μ, hμ, hcol⟩
      · have hzero : ∀ b : Fin (s' + 1), tag b r = 0 := by
          intro b
          have hnot : ¬ ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t b) := by
            rintro ⟨ν, hν, heq⟩; rw [h0] at heq
            have hA : proj b = 0 := by
              ext u; have := congrFun heq (Fin.castSucc u)
              simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
              exact (mul_eq_zero.mp this.symm).resolve_left hν
            exact hproj_ne b hA
          simp [tag, hnot]
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        rcases hW₁lines r with h1 | ⟨b, η, hη, hcol₁⟩
        · have := congrFun h1 (Fin.last s'); simpa [gj₀] using this
        · exfalso
          rcases hφ_bij.2 b with ⟨a, rfl⟩
          have hBA0 : (fun h => B (gA h) r) = 0 := by
            ext h; have := congrFun h0 (Fin.castSucc h); simpa [gi₀] using this
          have h1 : (fun h => B (gA h) r) = (η * νφ a) • proj a := by
            ext h; have e1 := congrFun hcol₁ (Fin.castSucc h)
            have e2 := congrFun (hφ_eq a) h
            simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
            rw [e1, e2]; ring
          rw [hBA0] at h1
          have hne : η * νφ a ≠ 0 := mul_ne_zero hη (hνφ_ne a)
          have : proj a = 0 := by
            have := congrArg ((η * νφ a)⁻¹ • ·) h1.symm
            rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
          exact hproj_ne a this
      · rw [Finset.sum_eq_single a]
        · have hex : ∃ ν : ZMod p, ν ≠ 0 ∧ (fun t => B (gi₀ t) r) = ν • (fun t => W₀ t a) := ⟨μ, hμ, hcol⟩
          let μ' := Classical.choose hex
          have hμ'_spec := Classical.choose_spec hex
          have htag_a : tag a r = μ' := by simp [tag, hex, μ']
          rw [htag_a]
          have hBA : (fun h => B (gA h) r) = μ' • proj a := by
            ext h; have := congrFun hμ'_spec.2 (Fin.castSucc h); simpa [gi₀, proj] using this
          rcases hW₁lines r with h1 | ⟨b, η, hη, hcol₁⟩
          · exfalso
            have hBA0 : (fun h => B (gA h) r) = 0 := by
              ext h; have := congrFun h1 (Fin.castSucc h); simpa [gj₀] using this
            rw [hBA0] at hBA
            have : proj a = 0 := by
              have := congrArg (μ'⁻¹ • ·) hBA.symm
              rwa [smul_smul, inv_mul_cancel₀ hμ'_spec.1, one_smul, smul_zero] at this
            exact hproj_ne a this
          · rcases hφ_bij.2 b with ⟨a', rfl⟩
            have hBA' : (fun h => B (gA h) r) = (η * νφ a') • proj a' := by
              ext h; have e1 := congrFun hcol₁ (Fin.castSucc h)
              have e2 := congrFun (hφ_eq a') h
              simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
              rw [e1, e2]; ring
            have ha'_eq : a' = a := by
              by_contra hne
              rw [hBA] at hBA'
              have : proj a = (μ'⁻¹ * (η * νφ a')) • proj a' := by
                have hsm := congrArg (μ'⁻¹ • ·) hBA'
                rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ'_spec.1, one_smul] at hsm
                exact hsm
              exact hprop a a' (Ne.symm hne) (μ'⁻¹ * (η * νφ a')) this
            subst a'
            have hη_eq : η * νφ a = μ' := by
              rw [hBA] at hBA'
              have hne_u : ∃ u : Fin s', proj a u ≠ 0 := by
                by_contra hall; push Not at hall; exact hproj_ne a (funext hall)
              rcases hne_u with ⟨u, hu⟩
              have eu := congrFun hBA' u
              simp only [Pi.smul_apply, smul_eq_mul] at eu
              exact mul_right_cancel₀ hu eu.symm
            have hj_val := congrFun hcol₁ (Fin.last s')
            simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at hj_val
            rw [hj_val]
            dsimp [σ]
            rw [← hη_eq]
            have : (νφ a)⁻¹ * W₁ (Fin.last s') (φ a) * (η * νφ a) = η * W₁ (Fin.last s') (φ a) * ((νφ a)⁻¹ * νφ a) := by ring
            rw [this, inv_mul_cancel₀ (hνφ_ne a), mul_one]
        · intro b _ hba
          have hnot := htag_uniq r a b hba.symm ⟨μ, hμ, hcol⟩
          simp [tag, hnot]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    let rowsIdx : Fin (s' + 2) → Fin m := Fin.snoc gi₀ j₀
    have hrows_inj : Function.Injective rowsIdx := by
      intro t₁ t₂ heq
      revert heq
      refine Fin.lastCases ?_ ?_ t₁ <;> refine Fin.lastCases ?_ ?_ t₂
      · intro _; rfl
      · intro k₂ heq
        simp only [rowsIdx, Fin.snoc_last, Fin.snoc_castSucc] at heq
        revert heq
        refine Fin.lastCases ?_ ?_ k₂
        · intro heq; simp only [gi₀, Fin.snoc_last] at heq; exact False.elim (hj₀_ne heq)
        · intro h₂ heq; simp only [gi₀, Fin.snoc_castSucc] at heq; exact False.elim (hj₀A (heq ▸ hgA_mem h₂))
      · intro k₁ heq
        simp only [rowsIdx, Fin.snoc_last, Fin.snoc_castSucc] at heq
        revert heq
        refine Fin.lastCases ?_ ?_ k₁
        · intro heq; simp only [gi₀, Fin.snoc_last] at heq; exact False.elim (hj₀_ne heq.symm)
        · intro h₁ heq; simp only [gi₀, Fin.snoc_castSucc] at heq; exact False.elim (hj₀A (heq.symm ▸ hgA_mem h₁))
      · intro k₁ k₂ heq; simp only [rowsIdx, Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hgi₀_inj heq)
    let coeffVec : Fin (s' + 2) → (Fin (s' + 1) → ZMod p) :=
      Fin.snoc (Fin.snoc (fun h a => proj a h) (fun a => W₀ (Fin.last s') a)) σ
    have hrow_repr : ∀ k : Fin (s' + 2), ∀ r : Fin m,
        B (rowsIdx k) r = ∑ a : Fin (s' + 1), coeffVec k a * tag a r := by
      intro k r
      refine Fin.lastCases ?_ ?_ k
      · simpa [rowsIdx, coeffVec] using hrow_j₀ r
      · intro t; refine Fin.lastCases ?_ ?_ t
        · simpa [rowsIdx, coeffVec, gi₀] using hrow_i₀ r
        · intro h; simpa [rowsIdx, coeffVec, gi₀] using hrow_A h r
    obtain ⟨c, ⟨k₀, hk₀⟩, hcsum⟩ := exists_nontrivial_linDep_succ coeffVec
    let v : Fin m → ZMod p := fun i =>
      if h : ∃ k : Fin (s' + 2), rowsIdx k = i then c (Classical.choose h) else 0
    have hv_idx : ∀ k : Fin (s' + 2), v (rowsIdx k) = c k := by
      intro k
      have hex : ∃ k' : Fin (s' + 2), rowsIdx k' = rowsIdx k := ⟨k, rfl⟩
      have hch : Classical.choose hex = k := hrows_inj (Classical.choose_spec hex)
      simp only [v, hex, ↓reduceDIte, hch]
    have hvB : Matrix.vecMul v B = 0 := by
      ext r
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
      let Rset : Finset (Fin m) := Finset.univ.image rowsIdx
      rw [← Finset.sum_subset (Finset.subset_univ Rset)]
      · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => hrows_inj heq)]
        simp_rw [hv_idx, hrow_repr _ r, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a _
        have hfactor : ∑ k : Fin (s' + 2), c k * (coeffVec k a * tag a r) =
            (∑ k : Fin (s' + 2), c k * coeffVec k a) * tag a r := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hfactor]
        have ha0 := congrFun hcsum a
        rw [Finset.sum_apply, Pi.zero_apply] at ha0
        simp only [Pi.smul_apply, smul_eq_mul] at ha0
        rw [ha0, zero_mul]
      · intro i _ hi
        have hnot : ¬ ∃ k : Fin (s' + 2), rowsIdx k = i := by
          rintro ⟨k, rfl⟩; exact hi (Finset.mem_image_of_mem rowsIdx (Finset.mem_univ k))
        simp [v, hnot]
    have hv0 : v = 0 := by
      have h1 := congrArg (fun w => Matrix.vecMul w B⁻¹) hvB
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hBdet, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
      exact h1
    have := congrFun hv0 (rowsIdx k₀)
    rw [hv_idx k₀, Pi.zero_apply] at this
    exact hk₀ this

/-- General Equality Rigidity (Oli Cycle 05 Section 2):
At equality `d = 2 * s`, every variable in `U` (the restriction of `iterPDeriv g Q` to `S`)
has exponent at most 1 — in fact `U = C c * stdProd p s` — contradicting any exponent `≥ 2`. -/
lemma no_equality_at_support_reduction {p m s : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hQt : trunc p Q = Q) (hQh : IsHomog (2 * s) Q)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hmax : ∀ α ∈ Q.support, α.support.card ≤ s)
    (S : Finset (Fin m)) (hScard : S.card = s)
    (g : Fin s → Fin m) (hg : Function.Injective g) (hg_mem : ∀ t, g t ∈ S)
    (U : MvPolynomial (Fin s) (ZMod p)) (hUne : U ≠ 0) (hUt : trunc p U = U) (hUh : IsHomog s U)
    (hU_full_ne : iterPDeriv g Q ≠ 0)
    (hU_dirVec : ∀ r : Fin m, dirVec (fun t => B (g t) r) (dirVec (fun t => B (g t) r) U) = 0)
    (hU_exp2 : ∀ γ ∈ U.support, ∃ t : Fin s, 2 ≤ γ t) :
    False := by
  cases hs : s with
  | zero =>
    subst hs
    have hsupp_ne : U.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hUne (MvPolynomial.support_eq_empty.mp he)
    rcases hsupp_ne with ⟨γ, hγ⟩
    rcases hU_exp2 γ hγ with ⟨t, _⟩
    exact Fin.elim0 t
  | succ s' =>
    subst hs
    obtain ⟨col, hWdet⟩ := exists_invertible_col_submatrix B hBdet g hg
    let W : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := Matrix.of (fun t a => B (g t) (col a))
    let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (ZMod p) := W⁻¹
    have hMdet : IsUnit M.det :=
      isUnit_iff_exists_inv.mpr ⟨W.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul W hWdet, Matrix.det_one]⟩
    have hMinv : M⁻¹ = W := Matrix.nonsing_inv_nonsing_inv W hWdet
    have hUD2 : ∀ a : Fin (s' + 1), dirDeriv M⁻¹ a (dirDeriv M⁻¹ a U) = 0 := by
      intro a; rw [hMinv]; exact hU_dirVec (col a)
    obtain ⟨c, hUeq⟩ := eq_C_mul_trunc_rowProd_of_dirDeriv_sq_eq_zero M hMdet U hUt hUh hUD2
    have hc_ne : c ≠ 0 := fun hc0 => hUne (by rw [hUeq, hc0, map_zero, zero_mul])
    -- Every column of `M` has at most one nonzero entry!
    have hM_monomial : ∀ idx : Fin (s' + 1), ∀ a b : Fin (s' + 1), a ≠ b → M a idx = 0 ∨ M b idx = 0 := by
      intro idx a b hab
      obtain ⟨r, hr_ne, hr_zero⟩ := exists_vertical_col_at_equality hp5 Q hQt hQh B hBdet hD2 hmax S hScard g hg hg_mem hU_full_ne idx
      have hvec : (fun t => B (g t) r) = B (g idx) r • Pi.single idx (1 : ZMod p) := by
        ext t; by_cases ht : t = idx
        · subst ht; simp
        · simp [hr_zero t ht, Pi.single_eq_of_ne ht]
      have hD2_e : dirVec (Pi.single idx (1 : ZMod p)) (dirVec (Pi.single idx (1 : ZMod p)) U) = 0 := by
        have h1 := hU_dirVec r
        rw [hvec, dirVec_smul, dirVec_smul, dirVec_C_mul] at h1
        have hmul := congrArg (fun f => C ((B (g idx) r)⁻¹ * (B (g idx) r)⁻¹) * f) h1
        simp only [mul_zero, map_mul] at hmul
        have hcancel : C (B (g idx) r)⁻¹ * C (B (g idx) r)⁻¹ * (C (B (g idx) r) * (C (B (g idx) r) *
            dirVec (Pi.single idx (1 : ZMod p)) (dirVec (Pi.single idx (1 : ZMod p)) U))) =
            dirVec (Pi.single idx (1 : ZMod p)) (dirVec (Pi.single idx (1 : ZMod p)) U) := by
          have hc1 : C (B (g idx) r)⁻¹ * C (B (g idx) r) = (1 : MvPolynomial (Fin (s' + 1)) (ZMod p)) := by
            rw [← map_mul, inv_mul_cancel₀ hr_ne, map_one]
          let D2U := dirVec (Pi.single idx (1 : ZMod p)) (dirVec (Pi.single idx (1 : ZMod p)) U)
          calc C (B (g idx) r)⁻¹ * C (B (g idx) r)⁻¹ * (C (B (g idx) r) * (C (B (g idx) r) * D2U))
              = (C (B (g idx) r)⁻¹ * C (B (g idx) r)) * ((C (B (g idx) r)⁻¹ * C (B (g idx) r)) * D2U) := by ring
            _ = D2U := by rw [hc1, one_mul, one_mul]
        rw [hcancel] at hmul; exact hmul
      have hmv := mulVec_at_most_one_nonzero_of_dirVec_sq_rowProd hp5 M hMdet c hc_ne
        (Pi.single idx (1 : ZMod p)) (by rw [← hUeq]; exact hD2_e) a b hab
      have hMa : M.mulVec (Pi.single idx (1 : ZMod p)) a = M a idx := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hMb : M.mulVec (Pi.single idx (1 : ZMod p)) b = M b idx := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rwa [hMa, hMb] at hmv
    obtain ⟨d_sc, hrow_eq⟩ := monomial_matrix_rowProd M hMdet hM_monomial
    have hU_std : U = C (c * d_sc) * stdProd p (s' + 1) := by
      rw [hUeq, hrow_eq, ← mul_assoc, ← map_mul]
    have hsupp_ne : U.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hUne (MvPolynomial.support_eq_empty.mp he)
    rcases hsupp_ne with ⟨γ, hγ⟩
    rcases hU_exp2 γ hγ with ⟨t, ht2⟩
    have hcoef_ne : U.coeff γ ≠ 0 := mem_support_iff.mp hγ
    rw [hU_std, coeff_C_mul, stdProd_eq_monomial, coeff_monomial] at hcoef_ne
    by_cases heq : (Finsupp.equivFunOnFinite.symm (fun _ : Fin (s' + 1) => (1 : ℕ))) = γ
    · rw [← heq] at ht2
      have h1 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin (s' + 1) => (1 : ℕ))) t = 1 := rfl
      omega
    · simp [heq] at hcoef_ne

/-- Upgraded Exponential Degree Lower Bound (Oli Cycle 05 Sections 2–3):
For every prime `p ≥ 5` and every `k` with `k + 3 ≤ p - 1`, any nonzero reduced homogeneous
degree-`d` squarefree polynomial `Q` whose monomials all have an exponent `≥ k + 3` satisfies
`6 * 2 ^ k - 1 ≤ d`. -/
lemma exp_degree_lower_bound_6 {p : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    ∀ k : ℕ, k + 3 ≤ p - 1 →
    ∀ {m d : ℕ} (Q : MvPolynomial (Fin m) (ZMod p)),
      Q ≠ 0 →
      trunc p Q = Q →
      IsHomog d Q →
      (∃ B : Matrix (Fin m) (Fin m) (ZMod p), IsUnit B.det ∧ ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0) →
      (∀ α ∈ Q.support, ∃ i : Fin m, k + 3 ≤ α i) →
      6 * 2 ^ k - 1 ≤ d := by
  intro k
  induction k with
  | zero =>
    intro _ m d Q hQne _ hQh hB hexp
    rcases hB with ⟨B, hBdet, hD2⟩
    simpa using base_case_a3 hp5 Q hQne hQh B hBdet hD2 hexp
  | succ k ih =>
    intro hk m d Q hQne hQt hQh hB hexp
    classical
    rcases hB with ⟨B, hBdet, hD2⟩
    have hsupp_ne : Q.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he; exact hQne (MvPolynomial.support_eq_empty.mp he)
    obtain ⟨α_max, hα_max_mem, hα_max_ge⟩ :=
      Finset.exists_max_image Q.support (fun α => α.support.card) hsupp_ne
    let S : Finset (Fin m) := α_max.support
    let s : ℕ := S.card
    let e : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let g : Fin s → Fin m := fun t => (e t).val
    have hg : Function.Injective g := fun t₁ t₂ h => e.injective (Subtype.ext h)
    have hg_mem : ∀ t : Fin s, g t ∈ S := fun t => (e t).property
    let oneS : Fin m →₀ ℕ := ∑ t : Fin s, Finsupp.single (g t) (1 : ℕ)
    have honeS_apply : ∀ i : Fin m, oneS i = if i ∈ S then 1 else 0 := by
      intro i
      have hsum_eval : ∀ (T : Finset (Fin s)),
          (∑ t ∈ T, Finsupp.single (g t) (1 : ℕ)) i = ∑ t ∈ T, (Finsupp.single (g t) (1 : ℕ)) i := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      dsimp [oneS]; rw [hsum_eval]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        let t₀ : Fin s := e.symm ⟨i, hi⟩
        have hgt₀ : g t₀ = i := by simp [g, t₀]
        rw [Finset.sum_eq_single t₀]
        · simp [hgt₀]
        · intro t _ htt₀
          have hne : g t ≠ i := fun h => htt₀ (hg (h.trans hgt₀.symm))
          simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro t _
        have hne : g t ≠ i := fun h => hi (h ▸ hg_mem t)
        simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    have hmdeg_oneS : mdeg oneS = s := by
      unfold mdeg; simp_rw [honeS_apply]; simp [s]
    let U_full : MvPolynomial (Fin m) (ZMod p) := iterPDeriv g Q
    have hU_full_coeff : ∀ β : Fin m →₀ ℕ,
        U_full.coeff β = (∏ t : Fin s, ((β (g t) + 1 : ℕ) : ZMod p)) * Q.coeff (β + oneS) :=
      fun β => coeff_iterPDeriv g hg Q β
    have hU_full_D2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r U_full) = 0 := by
      intro r; dsimp [U_full]; rw [dirDeriv_iterPDeriv, dirDeriv_iterPDeriv, hD2 r, iterPDeriv_zero]
    have hU_full_props : ∀ β ∈ U_full.support,
        (β + oneS) ∈ Q.support ∧
        (β + oneS).support = S ∧
        (∀ i : Fin m, i ∉ S → β i = 0) ∧
        mdeg β + s = d ∧
        (∀ i : Fin m, β i < p) ∧
        (∃ t : Fin s, k + 3 ≤ β (g t)) := by
      intro β hβ
      have hne := mem_support_iff.mp hβ; rw [hU_full_coeff] at hne
      have hQmem : (β + oneS) ∈ Q.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hSsub : S ⊆ (β + oneS).support := by
        intro i hi
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true hi)]
        omega
      have hcard_le : (β + oneS).support.card ≤ S.card := hα_max_ge (β + oneS) hQmem
      have hsupp_eq : (β + oneS).support = S := (Finset.eq_of_subset_of_card_le hSsub hcard_le).symm
      have hzero_out : ∀ i : Fin m, i ∉ S → β i = 0 := by
        intro i hi
        have hnot : i ∉ (β + oneS).support := by rwa [hsupp_eq]
        rw [Finsupp.mem_support_iff, not_not, Finsupp.add_apply] at hnot; omega
      have hdeg_add : mdeg β + s = d := by
        have := hQh (β + oneS) hQmem; rw [mdeg_add, hmdeg_oneS] at this; exact this
      have hltp : ∀ i : Fin m, β i < p := by
        intro i
        have hlt : (β + oneS) i < p := by rw [← hQt] at hQmem; exact trunc_support_lt hQmem i
        simp only [Finsupp.add_apply] at hlt; omega
      have hexp_sub : ∃ t : Fin s, k + 3 ≤ β (g t) := by
        rcases hexp (β + oneS) hQmem with ⟨i, hi⟩
        have hi_mem : i ∈ (β + oneS).support := by rw [Finsupp.mem_support_iff]; omega
        rw [hsupp_eq] at hi_mem
        let t : Fin s := e.symm ⟨i, hi_mem⟩
        have hgt : g t = i := by simp [g, t]
        refine ⟨t, ?_⟩; rw [hgt]
        simp only [Finsupp.add_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true hi_mem)] at hi; omega
      exact ⟨hQmem, hsupp_eq, hzero_out, hdeg_add, hltp, hexp_sub⟩
    let β_max : Fin m →₀ ℕ := α_max - oneS
    have hβ_max_add : β_max + oneS = α_max := by
      ext i
      by_cases hi : i ∈ S
      · have hpos : 0 < α_max i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        simp only [β_max, Finsupp.add_apply, Finsupp.tsub_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true hi)]; omega
      · have hz : α_max i = 0 := not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))
        simp [β_max, honeS_apply, ite_eq_right_of_eq_false _ _ (eq_false hi), hz]
    have hβmax_mem : β_max ∈ U_full.support := by
      rw [mem_support_iff, hU_full_coeff, hβ_max_add]
      have hQmax_ne : Q.coeff α_max ≠ 0 := mem_support_iff.mp hα_max_mem
      have hprod_ne : (∏ t : Fin s, ((β_max (g t) + 1 : ℕ) : ZMod p)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro t _
        have hgt_mem : g t ∈ S := hg_mem t
        have hval : β_max (g t) + 1 = α_max (g t) := by
          have := congrArg (fun f => f (g t)) hβ_max_add
          simpa [Finsupp.add_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true hgt_mem)] using this
        rw [hval]
        have hpos : 0 < α_max (g t) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hgt_mem)
        have hlt : α_max (g t) < p := by rw [← hQt] at hα_max_mem; exact trunc_support_lt hα_max_mem (g t)
        exact natCast_ne_zero_of_pos_of_lt hpos hlt
      exact mul_ne_zero hprod_ne hQmax_ne
    have hU_full_ne : U_full ≠ 0 := fun h0 => mem_support_iff.mp hβmax_mem (by rw [h0, mcoeff_zero])
    let restrictExp : (Fin m →₀ ℕ) → (Fin s →₀ ℕ) := fun β =>
      Finsupp.equivFunOnFinite.symm (fun t => β (g t))
    let U : MvPolynomial (Fin s) (ZMod p) :=
      ∑ β ∈ U_full.support, monomial (restrictExp β) (U_full.coeff β)
    have hmap_restrict : ∀ β ∈ U_full.support, Finsupp.mapDomain g (restrictExp β) = β := by
      intro β hβ; have hzero_out := (hU_full_props β hβ).2.2.1; ext i
      by_cases hi : i ∈ S
      · let t : Fin s := e.symm ⟨i, hi⟩; have hgt : g t = i := by simp [g, t]
        rw [← hgt, Finsupp.mapDomain_apply_of_injective hg]; simp [restrictExp]
      · have hnot : i ∉ Set.range g := by rintro ⟨t, rfl⟩; exact hi (hg_mem t)
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, hzero_out i hi]
    have hU_coeff : ∀ γ : Fin s →₀ ℕ, U.coeff γ = U_full.coeff (Finsupp.mapDomain g γ) := by
      intro γ; dsimp [U]; rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hmem : Finsupp.mapDomain g γ ∈ U_full.support
      · rw [Finset.sum_eq_single (Finsupp.mapDomain g γ)]
        · have heq : restrictExp (Finsupp.mapDomain g γ) = γ := by
            ext t; simp [restrictExp, Finsupp.mapDomain_apply_of_injective hg]
          simp [heq]
        · intro β hβ hne
          have hneq : restrictExp β ≠ γ := fun heq => hne (by rw [← heq, hmap_restrict β hβ])
          simp [hneq]
        · intro h; exact False.elim (h hmem)
      · have hz : U_full.coeff (Finsupp.mapDomain g γ) = 0 := by simpa [mem_support_iff] using hmem
        rw [hz]; apply Finset.sum_eq_zero; intro β hβ; split_ifs with heq
        · exfalso; exact hmem (by rw [← heq, hmap_restrict β hβ]; exact hβ)
        · rfl
    have hU_supp : ∀ γ ∈ U.support, Finsupp.mapDomain g γ ∈ U_full.support := by
      intro γ hγ; rw [mem_support_iff, hU_coeff] at hγ; exact mem_support_iff.mpr hγ
    have hU_ne : U ≠ 0 := by
      intro h0; apply hU_full_ne; ext β; rw [mcoeff_zero]
      by_cases hβ : β ∈ U_full.support
      · have := congrArg (fun f => f.coeff (restrictExp β)) h0
        rw [hU_coeff, hmap_restrict β hβ, mcoeff_zero] at this; exact this
      · simpa [mem_support_iff] using hβ
    have hU_trunc : trunc p U = U := trunc_eq_self_iff.mpr (fun γ hγ t => by
      have hlt := (hU_full_props _ (hU_supp γ hγ)).2.2.2.2.1 (g t)
      rwa [Finsupp.mapDomain_apply_of_injective hg] at hlt)
    have hs_le_d : s ≤ d := by have hdeg := (hU_full_props β_max hβmax_mem).2.2.2.1; omega
    have hU_homog : IsHomog (d - s) U := by
      intro γ hγ
      have hdeg_full := (hU_full_props _ (hU_supp γ hγ)).2.2.2.1
      have hmd : mdeg (Finsupp.mapDomain g γ) = mdeg γ := by
        unfold mdeg
        have h1 : (Finsupp.mapDomain g γ).sum (fun _ n => n) = ∑ i : Fin m, (Finsupp.mapDomain g γ) i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h2 : γ.sum (fun _ n => n) = ∑ t : Fin s, γ t :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        have h3 : (Finsupp.mapDomain g γ).sum (fun _ n => n) = γ.sum (fun _ n => n) :=
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      omega
    have hU_exp : ∀ γ ∈ U.support, ∃ t : Fin s, k + 3 ≤ γ t := by
      intro γ hγ
      rcases (hU_full_props _ (hU_supp γ hγ)).2.2.2.2.2 with ⟨t, ht⟩
      rw [Finsupp.mapDomain_apply_of_injective hg] at ht; exact ⟨t, ht⟩
    have hU_full_onlyS : ∀ β ∈ U_full.support, ∀ i : Fin m, i ∉ Set.range g → β i = 0 := by
      intro β hβ i hi
      have hiS : i ∉ S := fun hS => hi ⟨e.symm ⟨i, hS⟩, by simp [g]⟩
      exact (hU_full_props β hβ).2.2.1 i hiS
    have hU_dirVec : ∀ r : Fin m,
        dirVec (fun t => B (g t) r) (dirVec (fun t => B (g t) r) U) = 0 := fun r =>
      restrict_dirVec_sq_eq_zero g hg U_full hU_full_onlyS (fun i => B i r) (hU_full_D2 r)
    obtain ⟨col, hB'det⟩ := exists_invertible_col_submatrix B hBdet g hg
    let B' : Matrix (Fin s) (Fin s) (ZMod p) := Matrix.of (fun t j => B (g t) (col j))
    have hU_D2 : ∀ j : Fin s, dirDeriv B' j (dirDeriv B' j U) = 0 := fun j => hU_dirVec (col j)
    have hdeg_le_s : d - s ≤ s :=
      deg_le_dim_of_dirDeriv_sq_eq_zero U hU_ne hU_trunc hU_homog B' hB'det hU_D2
    -- Exclude equality `d - s = s` via `no_equality_at_support_reduction`!
    have hdeg_lt_s : d - s < s := by
      by_contra hnot
      have heq_ds : d - s = s := by omega
      have hd_eq : d = 2 * s := by omega
      have hUh_s : IsHomog s U := by rwa [heq_ds] at hU_homog
      have hQh_2s : IsHomog (2 * s) Q := by rwa [hd_eq] at hQh
      have hU_exp2 : ∀ γ ∈ U.support, ∃ t : Fin s, 2 ≤ γ t := fun γ hγ => by
        rcases hU_exp γ hγ with ⟨t, ht⟩; exact ⟨t, by omega⟩
      exact no_equality_at_support_reduction hp5 Q hQt hQh_2s B hBdet hD2 hα_max_ge
        S rfl g hg hg_mem U hU_ne hU_trunc hUh_s hU_full_ne hU_dirVec hU_exp2
    have hih := ih (by omega) U hU_ne hU_trunc hU_homog ⟨B', hB'det, hU_D2⟩ hU_exp
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow_succ : 6 * 2 ^ (k + 1) = 2 * (6 * 2 ^ k) := by ring
    omega

/-- Main Cycle 05 Theorem (core algebraic statement): For every prime `p ≥ 5`, every
`n < 6 * 2 ^ (p - 4) - 1`, and every invertible matrix `M ∈ GL_n(ZMod p)`,
`trunc p (stdProd p n * rowProd M) ≠ 0`. -/
theorem trunc_leading_ne_zero_6exp [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) (hn : n < 6 * 2 ^ (p - 4) - 1)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : IsUnit M.det) :
    trunc p (stdProd p n * rowProd M) ≠ 0 := by
  intro hzero
  let B : Matrix (Fin n) (Fin n) (ZMod p) := M⁻¹
  have hMB : M * B = 1 := Matrix.mul_nonsing_inv M hM
  have hBdet : IsUnit B.det := by
    have h1 : M.det * B.det = 1 := by rw [← Matrix.det_mul, hMB, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨M.det, by rw [mul_comm]; exact h1⟩
  let Q : MvPolynomial (Fin n) (ZMod p) := trunc p (rowProd M)
  have hQt : trunc p Q = Q := trunc_idem _
  have hQh : IsHomog n Q := isHomog_trunc (isHomog_rowProd M)
  have hQne : Q ≠ 0 := trunc_rowProd_ne_zero M hM
  have hD2 : ∀ r : Fin n, dirDeriv B r (dirDeriv B r Q) = 0 := by
    intro r; dsimp [Q]
    rw [dirDeriv_trunc, dirDeriv_trunc, rowProd_eq_linSubst_stdProd,
      dirDeriv_linSubst B M hMB, dirDeriv_linSubst B M hMB, pderiv_sq_stdProd, map_zero, trunc_zero]
  have hsat : ∀ α ∈ Q.support, ∃ i : Fin n, p - 1 ≤ α i := by
    intro α hα
    by_contra hall; push Not at hall
    have hltp : ∀ i : Fin n, α i + 1 < p := fun i => by have := hall i; omega
    let ones : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))
    have hcoef : (trunc p (stdProd p n * rowProd M)).coeff (ones + α) = Q.coeff α := by
      rw [← trunc_mul_right, coeff_trunc]
      have hall_lt : ∀ i : Fin n, (ones + α) i < p := fun i => by
        have h1 : ones i = 1 := rfl; rw [Finsupp.add_apply, h1]; have := hltp i; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall_lt), stdProd_eq_monomial]
      change (monomial ones (1 : ZMod p) * Q).coeff (ones + α) = Q.coeff α
      rw [coeff_monomial_mul']; simp
    rw [hzero, mcoeff_zero] at hcoef
    exact mem_support_iff.mp hα hcoef.symm
  have hbound := exp_degree_lower_bound_6 hp5 (p - 4) (by omega) Q hQne hQt hQh ⟨B, hBdet, hD2⟩
    (fun α hα => by rcases hsat α hα with ⟨i, hi⟩; exact ⟨i, by omega⟩)
  omega

end LeadingTheoremA

/-! ## Section 4: Consequences — Group-ring nonvanishing and Inhomogeneous AJT -/

section Consequences

variable {p n : ℕ}

lemma coeff_zero_eq_eval_zero_mv (f : MvPolynomial (Fin n) (ZMod p)) :
    (f).coeff 0 = eval 0 f := by
  rw [f.as_sum, coeff_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [coeff_monomial, eval_monomial]
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [hα, ↓reduceIte]
    have hex : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hα; ext i; exact hall i
    obtain ⟨i, hi⟩ := hex
    symm
    have hprod0 : (α.prod fun x e => (0 : Fin n → ZMod p) x ^ e) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [zero_pow hi]
    rw [hprod0, mul_zero]

/-- Auxiliary lemma: `1 - ∏ j, (1 - X j)^(c j).val` has minimum degree `≥ 1` and
degree-1 homogeneous part equal to `linForm c`. -/
lemma prod_one_sub_X_pow_deg1 [NeZero p] (c : Fin n → ZMod p) :
    MinDegGe 1 (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (c j).val) ∧
    homogPart 1 (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (c j).val) =
      linForm c := by
  have hcoeff0 : ((∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (c j).val)).coeff (0 : Fin n →₀ ℕ) = 1 := by
    rw [coeff_zero_eq_eval_zero_mv, map_prod]
    apply Finset.prod_eq_one
    intro j _
    simp
  have hmin : MinDegGe 1
      (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (c j).val) := by
    intro α hα
    by_contra hlt
    have hdeg0 : mdeg α = 0 := by omega
    have hα0 : α = 0 := by
      ext j
      have hle : α j ≤ ∑ m : Fin n, α m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change ∑ m : Fin n, α m = 0 at hdeg0
      simp; omega
    subst hα0
    rw [mem_support_iff, coeff_sub, coeff_zero_eq_eval_zero_mv, map_one, hcoeff0, sub_self] at hα
    exact hα rfl
  refine ⟨hmin, ?_⟩
  ext α
  rw [coeff_homogPart]
  by_cases hα1 : mdeg α = 1
  · simp only [hα1, ↓reduceIte]
    have hex : ∃ j : Fin n, α = Finsupp.single j (1 : ℕ) := by
      have hne0 : ∃ j : Fin n, α j ≠ 0 := by
        by_contra hall; push Not at hall
        have : mdeg α = 0 := by simp [mdeg, hall]
        omega
      obtain ⟨j, hj⟩ := hne0
      refine ⟨j, ?_⟩
      ext k
      have hle : α j ≤ mdeg α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hj1 : α j = 1 := by omega
      by_cases hkj : k = j
      · subst hkj; simp [hj1]
      · simp only [Finsupp.single_eq_of_ne hkj]
        have hpair : α j + α k ≤ mdeg α := by
          have := Finset.sum_le_sum_of_subset (f := fun m => α m)
            (s := {j, k}) (t := Finset.univ) (Finset.subset_univ _)
          rw [Finset.sum_pair (Ne.symm hkj)] at this
          exact this
        omega
    obtain ⟨j, rfl⟩ := hex
    have hcoeff_single : ∀ f : MvPolynomial (Fin n) (ZMod p),
        (f).coeff (Finsupp.single j (1 : ℕ)) = eval 0 (pderiv j f) := by
      intro f
      rw [← coeff_zero_eq_eval_zero_mv, coeff_pderiv_clean]
      simp
    rw [hcoeff_single, map_sub, Derivation.map_one_eq_zero, zero_sub]
    have hderiv_prod : pderiv j (∏ k : Fin n, (1 - (X k : MvPolynomial (Fin n) (ZMod p))) ^ (c k).val) =
        ∑ k : Fin n, (∏ m ∈ Finset.univ.erase k, (1 - (X m : MvPolynomial (Fin n) (ZMod p))) ^ (c m).val) *
          pderiv j ((1 - (X k : MvPolynomial (Fin n) (ZMod p))) ^ (c k).val) := by
      have hprod_leib : ∀ (s : Finset (Fin n)) (g : Fin n → MvPolynomial (Fin n) (ZMod p)),
          pderiv j (∏ k ∈ s, g k) =
            ∑ k ∈ s, (∏ m ∈ s.erase k, g m) * pderiv j (g k) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
            Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
          ring
      exact hprod_leib Finset.univ _
    rw [hderiv_prod, map_neg, map_sum, Finset.sum_eq_single j]
    · rw [map_mul, map_prod]
      have hprod1 : (∏ m ∈ Finset.univ.erase j,
          eval 0 ((1 - (X m : MvPolynomial (Fin n) (ZMod p))) ^ (c m).val)) = 1 := by
        apply Finset.prod_eq_one; intro m _; simp
      rw [hprod1, one_mul]
      have hpow_d : eval 0 (pderiv j ((1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (c j).val)) =
          -(c j) := by
        have hgen : ∀ k : ℕ,
            eval 0 (pderiv j ((1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ k)) = -(k : ZMod p) := by
          intro k
          induction k with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
              ih, map_sub, Derivation.map_one_eq_zero, pderiv_X, Pi.single_eq_same]
            simp only [map_pow, map_sub, map_one, eval_X, Pi.zero_apply, sub_zero, one_pow, one_mul,
              zero_sub, map_neg, mul_neg, mul_one, Nat.cast_add, Nat.cast_one]
            ring
        rw [hgen, ZMod.natCast_zmod_val]
      rw [hpow_d, neg_neg]
      rw [linForm, coeff_sum, Finset.sum_eq_single j]
      · rw [coeff_C_mul, coeff_X]; simp only [↓reduceIte, mul_one]
      · intro k _ hkj
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j (1 : ℕ) := by
          intro heq
          have := congrArg (fun g => g k) heq
          simp [Finsupp.single_eq_of_ne hkj] at this
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    · intro k _ hkj
      have h0 : pderiv j ((1 - (X k : MvPolynomial (Fin n) (ZMod p))) ^ (c k).val) = 0 := by
        have hgen : ∀ m : ℕ,
            pderiv j ((1 - (X k : MvPolynomial (Fin n) (ZMod p))) ^ m) = 0 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
              map_sub, Derivation.map_one_eq_zero, pderiv_X, Pi.single_eq_of_ne hkj]
            simp
        exact hgen _
      rw [h0, mul_zero, map_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  · simp only [hα1, ↓reduceIte]
    symm
    by_contra hne
    exact hα1 (isHomog_linForm c α (mem_support_iff.mpr hne))

/-- Consequence 1: `trunc p (stdProd p n * rowProd M) ≠ 0` implies `twoBasisProd M ≠ 0`
in `AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)`. -/
theorem twoBasisProd_ne_zero_of_trunc_leading_ne_zero [Fact (Nat.Prime p)]
    (M : Matrix (Fin n) (Fin n) (ZMod p))
    (hlead : trunc p (stdProd p n * rowProd M) ≠ 0) :
    twoBasisProd M ≠ 0 := by
  let R := MvPolynomial (Fin n) (ZMod p) ⧸ truncIdeal p n
  let mk : MvPolynomial (Fin n) (ZMod p) →+* R := Ideal.Quotient.mk (truncIdeal p n)
  have : CharP (MvPolynomial (Fin n) (ZMod p)) p := mvCharP
  have hmk_one_sub_pow_p : ∀ j : Fin n, (1 - mk (X j)) ^ p = 1 := by
    intro j
    rw [← map_one mk, ← map_sub, ← map_pow, sub_pow_char, one_pow, map_sub, map_one]
    have h0 : mk ((X j : MvPolynomial (Fin n) (ZMod p)) ^ p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [h0, sub_zero]
  have hpow_zmod : ∀ (j : Fin n) (a b : ZMod p),
      (1 - mk (X j)) ^ (a + b).val = (1 - mk (X j)) ^ a.val * (1 - mk (X j)) ^ b.val := by
    intro j a b
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) p
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hmk_one_sub_pow_p j, one_pow, one_mul]
  let gHom : Multiplicative (Fin n → ZMod p) →* R :=
    { toFun := fun v => ∏ j : Fin n, (1 - mk (X j)) ^ (Multiplicative.toAdd v j).val
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one]
      map_mul' := fun u v => by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        exact hpow_zmod j _ _ }
  let ψ : AddMonoidAlgebra (ZMod p) (Fin n → ZMod p) →ₐ[ZMod p] R :=
    AddMonoidAlgebra.lift (ZMod p) R (Fin n → ZMod p) gHom
  let P : MvPolynomial (Fin n) (ZMod p) :=
    stdProd p n * ∏ r : Fin n, (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (M r j).val)
  have hψ_single : ∀ v : Fin n → ZMod p,
      ψ (AddMonoidAlgebra.single v 1) = mk (∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (v j).val) := by
    intro v
    simp only [ψ, AddMonoidAlgebra.lift_single, one_smul, gHom, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, map_prod, map_pow, map_sub, map_one]
  have hψ_std : ∀ i : Fin n,
      ψ (1 - AddMonoidAlgebra.single (Pi.single i (1 : ZMod p)) 1) = mk (X i) := by
    intro i
    rw [map_sub, map_one, hψ_single, ← map_one mk, ← map_sub]
    have hprod : (∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ ((Pi.single i (1 : ZMod p) : Fin n → ZMod p) j).val) =
        1 - X i := by
      rw [Finset.prod_eq_single i]
      · have hp1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        simp [Pi.single_eq_same, hp1]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hprod]
    simp
  have hψ_prod : ψ (twoBasisProd M) = mk P := by
    rw [twoBasisProd, map_mul, map_prod, map_prod]
    dsimp [P]
    rw [map_mul, stdProd, map_prod, map_prod]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact hψ_std i
    · apply Finset.prod_congr rfl
      intro r _
      rw [map_sub, map_one, hψ_single, ← map_one mk, ← map_sub]
  have hrow_min_hom : ∀ s : Finset (Fin n),
      MinDegGe s.card (∏ r ∈ s, (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (M r j).val)) ∧
      homogPart s.card (∏ r ∈ s, (1 - ∏ j : Fin n, (1 - (X j : MvPolynomial (Fin n) (ZMod p))) ^ (M r j).val)) =
        ∏ r ∈ s, linForm (M r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      constructor
      · intro α _; exact Nat.zero_le _
      · ext α
        rw [Finset.prod_empty, Finset.card_empty, Finset.prod_empty, coeff_homogPart]
        by_cases h0 : α = 0
        · subst h0; simp [mdeg_zero]
        · have hne : ((1 : MvPolynomial (Fin n) (ZMod p))).coeff α = 0 := by
            rw [← C_1, coeff_C]; simp [Ne.symm h0]
          split_ifs <;> simp [hne]
    | insert a s ha ih =>
      obtain ⟨hmin_a, hhom_a⟩ := prod_one_sub_X_pow_deg1 (M a)
      obtain ⟨hmin_s, hhom_s⟩ := ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact ⟨minDegGe_mul hmin_a hmin_s, by rw [homogPart_mul_of_minDegGe hmin_a hmin_s, hhom_a, hhom_s]⟩
  obtain ⟨hmin_row, hhom_row⟩ := hrow_min_hom Finset.univ
  have hmin_std : MinDegGe n (stdProd p n) := fun α hα => (isHomog_stdProd α hα).ge
  have hhom_std : homogPart n (stdProd p n) = stdProd p n := by
    ext α
    rw [coeff_homogPart]
    split_ifs with h
    · rfl
    · symm
      by_contra hc
      exact h (isHomog_stdProd α (mem_support_iff.mpr hc))
  have hhom_P : homogPart (n + n) P = stdProd p n * rowProd M := by
    dsimp [P]
    rw [homogPart_mul_of_minDegGe hmin_std (by simpa using hmin_row), hhom_std]
    simpa [rowProd] using congrArg (stdProd p n * ·) hhom_row
  intro hzero
  have hmk0 : mk P = 0 := by rw [← hψ_prod, hzero, map_zero]
  have htruncP : trunc p P = 0 := mem_truncIdeal_iff_trunc_eq_zero.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  have hlead0 : trunc p (stdProd p n * rowProd M) = 0 := by
    rw [← hhom_P, trunc_homogPart, htruncP]
    ext α; rw [coeff_homogPart, mcoeff_zero]; split_ifs <;> rfl
  exact hlead hlead0

/-- Reduced exponent modulo `X^p - X`: maps `0 ↦ 0` and `k ≥ 1 ↦ ((k - 1) % (p - 1)) + 1`. -/
def redNat (p k : ℕ) : ℕ :=
  if k = 0 then 0 else ((k - 1) % (p - 1)) + 1

lemma redNat_le (p k : ℕ) : redNat p k ≤ k := by
  unfold redNat
  split_ifs with h0
  · omega
  · have := Nat.mod_le (k - 1) (p - 1)
    omega

lemma redNat_lt (p k : ℕ) (hp2 : 2 ≤ p) : redNat p k < p := by
  unfold redNat
  split_ifs with h0
  · omega
  · have hpos : 0 < p - 1 := by omega
    have := Nat.mod_lt (k - 1) hpos
    omega

lemma redNat_eq_self {p k : ℕ} (hk : k < p) : redNat p k = k := by
  unfold redNat
  split_ifs with h0
  · exact h0.symm
  · have hlt : k - 1 < p - 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma pow_redNat_eq [Fact (Nat.Prime p)] (x : ZMod p) (k : ℕ) :
    x ^ (redNat p k) = x ^ k := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  unfold redNat
  split_ifs with h0
  · subst h0; rfl
  · by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega), zero_pow h0]
    · have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      have hdiv := Nat.div_add_mod (k - 1) (p - 1)
      have hk1 : k = (p - 1) * ((k - 1) / (p - 1)) + (((k - 1) % (p - 1)) + 1) := by omega
      conv_rhs => rw [hk1, pow_add, pow_mul, hfermat, one_pow, one_mul]

/-- Exponent-wise reduction on monomials. -/
noncomputable def redExp (p : ℕ) (α : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => redNat p (α i))

/-- Polynomial reduction modulo `(Xᵢᵖ - Xᵢ)` preserving evaluation on `Fin n → ZMod p`. -/
noncomputable def redPoly (p : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ α ∈ f.support, monomial (redExp p α) ((f).coeff α)

lemma eval_redPoly [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    eval x (redPoly p f) = eval x f := by
  rw [redPoly, map_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [eval_monomial, eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  apply Finset.prod_congr rfl
  intro i _
  simpa [redExp] using pow_redNat_eq (p := p) (x i) (α i)

lemma redPoly_support_lt [Fact (Nat.Prime p)] (f : MvPolynomial (Fin n) (ZMod p))
    {β : Fin n →₀ ℕ} (hβ : β ∈ (redPoly p f).support) (i : Fin n) : β i < p := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rw [redPoly, mem_support_iff, coeff_sum] at hβ
  obtain ⟨α, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [coeff_monomial] at hne
  split_ifs at hne with heq
  · rw [← heq]
    simpa [redExp] using redNat_lt p (α i) hp2
  · exact False.elim (hne rfl)

/-- Standard finite-field polynomial vanishing lemma: if every individual degree of `G` is `< p`
and `G` vanishes on all of `Fin n → ZMod p`, then `G = 0`. -/
lemma eq_zero_of_eval_eq_zero_of_lt [Fact (Nat.Prime p)] :
    ∀ {m : ℕ} (G : MvPolynomial (Fin m) (ZMod p)),
      (∀ α ∈ G.support, ∀ i : Fin m, α i < p) →
      (∀ x : Fin m → ZMod p, eval x G = 0) →
      G = 0
  | 0, G, _, heval => by
    have h0 := heval Fin.elim0
    ext α
    have hα0 : α = 0 := by ext i; exact Fin.elim0 i
    subst hα0
    rw [mcoeff_zero, coeff_zero_eq_eval_zero_mv]
    have hfun : (0 : Fin 0 → ZMod p) = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [hfun]
    exact h0
  | m + 1, G, hlt, heval => by
    let P : Polynomial (MvPolynomial (Fin m) (ZMod p)) := finSuccEquiv (ZMod p) m G
    have hP_lt : ∀ k : ℕ, p ≤ k → P.coeff k = 0 := by
      intro k hk
      ext β
      rw [mcoeff_zero]
      by_contra hc
      have hcoeff : ((P.coeff k)).coeff β = (G).coeff (β.cons k) :=
        finSuccEquiv_coeff_coeff β G k
      rw [hcoeff] at hc
      have hlt0 := hlt (β.cons k) (mem_support_iff.mpr hc) 0
      simp at hlt0
      omega
    have hP_coeff_lt : ∀ k : ℕ, ∀ β ∈ (P.coeff k).support, ∀ i : Fin m, β i < p := by
      intro k β hβ i
      rw [mem_support_iff] at hβ
      have hcoeff : ((P.coeff k)).coeff β = (G).coeff (β.cons k) :=
        finSuccEquiv_coeff_coeff β G k
      rw [hcoeff] at hβ
      have hlti := hlt (β.cons k) (mem_support_iff.mpr hβ) i.succ
      simpa using hlti
    have hP_eval : ∀ y : Fin m → ZMod p, ∀ k : ℕ, eval y (P.coeff k) = 0 := by
      intro y
      let q : Polynomial (ZMod p) := P.map (eval y)
      have hq_root : ∀ a : ZMod p, q.eval a = 0 := by
        intro a
        have heq : q.eval a = eval (Fin.cons a y) G := by
          dsimp [q, P]
          exact (eval_eq_eval_mv_eval' y a G).symm
        rw [heq]
        exact heval (Fin.cons a y)
      have hq0 : q = 0 := by
        by_contra hqne
        have hdeg : q.natDegree < p := by
          by_contra hge
          push Not at hge
          have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
          have h0 : q.coeff q.natDegree = 0 := by
            change (P.map (eval y)).coeff q.natDegree = 0
            rw [Polynomial.coeff_map, hP_lt q.natDegree hge, map_zero]
          exact hlc h0
        have hcards : (Finset.univ : Finset (ZMod p)).card ≤ q.roots.card := by
          have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ q.roots := by
            intro a _
            rw [Polynomial.mem_roots hqne, Polynomial.IsRoot.def]
            exact hq_root a
          exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset (ZMod p)).nodup).mpr hsub)
        have hroots_le : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
        rw [Finset.card_univ, ZMod.card] at hcards
        omega
      intro k
      have hk := congrArg (fun r => r.coeff k) hq0
      simpa [q] using hk
    have hP0 : P = 0 := by
      ext k β
      rw [Polynomial.coeff_zero, mcoeff_zero]
      have hk0 := eq_zero_of_eval_eq_zero_of_lt (P.coeff k) (hP_coeff_lt k) (fun y => hP_eval y k)
      rw [hk0, mcoeff_zero]
    exact (finSuccEquiv (ZMod p) m).injective (by simpa [P] using hP0)

/-- Consequence 2: `trunc p (stdProd p n * rowProd M) ≠ 0` implies `SatisfiesInhomAJT M`. -/
theorem satisfiesInhomAJT_of_trunc_leading_ne_zero [Fact (Nat.Prime p)]
    (M : Matrix (Fin n) (Fin n) (ZMod p))
    (hlead : trunc p (stdProd p n * rowProd M) ≠ 0) :
    SatisfiesInhomAJT M := by
  intro c d
  let F : MvPolynomial (Fin n) (ZMod p) :=
    (∏ i : Fin n, (X i - C (c i))) * (∏ r : Fin n, (linForm (M r) - C (d r)))
  have hmax_X : ∀ i : Fin n, MaxDegLe 1 (X i - C (c i) : MvPolynomial (Fin n) (ZMod p)) := by
    intro i α hα
    rw [sub_eq_add_neg] at hα
    rcases Finset.mem_union.mp (support_add hα) with h | h
    · exact (isHomog_X i α h).le
    · rw [mem_support_iff, coeff_neg, neg_ne_zero, ← mem_support_iff] at h
      have := isHomog_C (c i) α h; omega
  have hhom_X : ∀ i : Fin n, homogPart 1 (X i - C (c i) : MvPolynomial (Fin n) (ZMod p)) = X i := by
    intro i
    ext α
    rw [coeff_homogPart, coeff_sub]
    by_cases h1 : mdeg α = 1
    · simp only [h1, ↓reduceIte]
      have h0 : ((C (c i) : MvPolynomial (Fin n) (ZMod p))).coeff α = 0 := by
        by_contra hc
        have := isHomog_C (c i) α (mem_support_iff.mpr hc); omega
      rw [h0, sub_zero]
    · simp only [h1, ↓reduceIte]
      symm
      by_contra hc
      exact h1 (isHomog_X i α (mem_support_iff.mpr hc))
  have hmax_Y : ∀ r : Fin n, MaxDegLe 1 (linForm (M r) - C (d r) : MvPolynomial (Fin n) (ZMod p)) := by
    intro r α hα
    rw [sub_eq_add_neg] at hα
    rcases Finset.mem_union.mp (support_add hα) with h | h
    · exact (isHomog_linForm (M r) α h).le
    · rw [mem_support_iff, coeff_neg, neg_ne_zero, ← mem_support_iff] at h
      have := isHomog_C (d r) α h; omega
  have hhom_Y : ∀ r : Fin n,
      homogPart 1 (linForm (M r) - C (d r) : MvPolynomial (Fin n) (ZMod p)) = linForm (M r) := by
    intro r
    ext α
    rw [coeff_homogPart, coeff_sub]
    by_cases h1 : mdeg α = 1
    · simp only [h1, ↓reduceIte]
      have h0 : ((C (d r) : MvPolynomial (Fin n) (ZMod p))).coeff α = 0 := by
        by_contra hc
        have := isHomog_C (d r) α (mem_support_iff.mpr hc); omega
      rw [h0, sub_zero]
    · simp only [h1, ↓reduceIte]
      symm
      by_contra hc
      exact h1 (isHomog_linForm (M r) α (mem_support_iff.mpr hc))
  have hprod_max_hom : ∀ (f g : Fin n → MvPolynomial (Fin n) (ZMod p)),
      (∀ i, MaxDegLe 1 (f i)) → (∀ i, homogPart 1 (f i) = g i) →
      ∀ s : Finset (Fin n),
        MaxDegLe s.card (∏ i ∈ s, f i) ∧ homogPart s.card (∏ i ∈ s, f i) = ∏ i ∈ s, g i := by
    intro f g hf hg s
    classical
    induction s using Finset.induction_on with
    | empty =>
      constructor
      · intro α hα
        rw [Finset.prod_empty] at hα
        rw [Finset.card_empty]
        have := isHomog_C (1 : ZMod p) α (by simpa using hα)
        omega
      · ext α
        rw [Finset.prod_empty, Finset.card_empty, Finset.prod_empty, coeff_homogPart]
        by_cases h0 : α = 0
        · subst h0; simp [mdeg_zero]
        · have hne : ((1 : MvPolynomial (Fin n) (ZMod p))).coeff α = 0 := by
            rw [← C_1, coeff_C]; simp [Ne.symm h0]
          split_ifs <;> simp [hne]
    | insert a s ha ih =>
      obtain ⟨hmax_s, hhom_s⟩ := ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact ⟨maxDegLe_mul (hf a) hmax_s,
        by rw [homogPart_mul_of_maxDegLe (hf a) hmax_s, hg a, hhom_s]⟩
  obtain ⟨hmax1, hhom1⟩ := hprod_max_hom (fun i => X i - C (c i)) (fun i => X i) hmax_X hhom_X Finset.univ
  obtain ⟨hmax2, hhom2⟩ := hprod_max_hom (fun r => linForm (M r) - C (d r)) (fun r => linForm (M r))
    hmax_Y hhom_Y Finset.univ
  have hmaxF : MaxDegLe (n + n) F := maxDegLe_mul (by simpa using hmax1) (by simpa using hmax2)
  have hhomF : homogPart (n + n) F = stdProd p n * rowProd M := by
    dsimp [F]
    rw [homogPart_mul_of_maxDegLe (by simpa using hmax1) (by simpa using hmax2)]
    simpa [stdProd, rowProd] using congrArg₂ (· * ·) hhom1 hhom2
  have hne_supp : (trunc p (stdProd p n * rowProd M)).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hlead
    ext α
    rw [mcoeff_zero]
    by_contra hc
    have hmem := mem_support_iff.mpr hc
    rw [hemp] at hmem
    exact Finset.notMem_empty α hmem
  obtain ⟨β, hβ⟩ := hne_supp
  have hβlt : ∀ i : Fin n, β i < p := trunc_support_lt hβ
  have hβdeg : mdeg β = n + n := isHomog_trunc (isHomog_mul isHomog_stdProd (isHomog_rowProd M)) β hβ
  have hβcoeffF : (F).coeff β ≠ 0 := by
    have hc := mem_support_iff.mp hβ
    rw [coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hβlt), ← hhomF, coeff_homogPart,
      ite_eq_left_of_eq_true _ _ (eq_true hβdeg)] at hc
    exact hc
  have hred_ne : redPoly p F ≠ 0 := by
    intro h0
    have hc := congrArg (fun g => g.coeff (β)) h0
    rw [redPoly, coeff_sum, mcoeff_zero] at hc
    rw [Finset.sum_eq_single β] at hc
    · have hredβ : redExp p β = β := by
        ext i
        simpa [redExp] using redNat_eq_self (hβlt i)
      rw [hredβ, coeff_monomial] at hc; simp only [↓reduceIte] at hc
      exact hβcoeffF hc
    · intro α hα hαβ
      rw [coeff_monomial]
      split_ifs with heq
      · exfalso
        have hαdeg : ∑ i : Fin n, α i ≤ n + n := hmaxF α hα
        have hle_each : ∀ i : Fin n, redExp p α i ≤ α i := fun i => by
          simpa [redExp] using redNat_le p (α i)
        have hsum_eq : ∑ i : Fin n, redExp p α i = ∑ i : Fin n, α i := by
          have h1 : ∑ i : Fin n, redExp p α i = n + n := by
            rw [heq]; exact hβdeg
          have h2 : ∑ i : Fin n, redExp p α i ≤ ∑ i : Fin n, α i :=
            Finset.sum_le_sum (fun i _ => hle_each i)
          omega
        have heq_each : ∀ i : Fin n, redExp p α i = α i := by
          intro i
          by_contra hne
          have hlti : redExp p α i < α i := by have := hle_each i; omega
          have := Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, Finset.mem_univ i, hlti⟩
          omega
        apply hαβ
        ext i
        rw [← heq_each i, heq]
      · rfl
    · intro hnot
      exact False.elim (hnot (mem_support_iff.mpr hβcoeffF))
  by_contra hno
  push Not at hno
  have heval0 : ∀ x : Fin n → ZMod p, eval x (redPoly p F) = 0 := by
    intro x
    rw [eval_redPoly]
    dsimp [F]
    rw [map_mul, map_prod, map_prod]
    by_cases hx : ∀ i : Fin n, x i ≠ c i
    · obtain ⟨r, hr⟩ := hno x hx
      have hfac : eval x (linForm (M r) - C (d r)) = 0 := by
        rw [map_sub, eval_C, linForm, map_sum]
        have hlin : (∑ j : Fin n, eval x (C (M r j) * X j)) = (M.mulVec x) r := by
          simp [Matrix.mulVec, dotProduct]
        rw [hlin, hr, sub_self]
      have hprod2 : (∏ s : Fin n, eval x (linForm (M s) - C (d s))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) hfac
      rw [hprod2, mul_zero]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hfac : eval x (X i - C (c i)) = 0 := by
        simp [hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac, zero_mul]
  exact hred_ne (eq_zero_of_eval_eq_zero_of_lt (redPoly p F)
    (fun β hβ i => redPoly_support_lt F hβ i) heval0)


end Consequences


end AlonJaegerTarsiUniform
