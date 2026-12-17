import Publication.AlonJaegerTarsiUniform.Spec
import Publication.AlonJaegerTarsiUniform.GeneralRigidity

/-!
# Capped Degree-5 Exclusion (`g_3 ≥ 6`) and Uniform Bound `n ≤ 7 * 2^(p - 4) - 2`

Formalizes Oli's Cycle 05 Section 4 (capped degree-5 lemma) on top of `GeneralRigidity.lean`,
proving that for every prime `p ≥ 5`, every dimension `n < 7 * 2 ^ (p - 4) - 1`
(i.e. `0 ≤ n ≤ 7 * 2 ^ (p - 4) - 2`), and every invertible `M ∈ GL_n(ZMod p)`:
1. `trunc p (stdProd p n * rowProd M) ≠ 0`
2. `twoBasisProd M ≠ 0`
3. `SatisfiesInhomAJT M` (and hence ordinary homogeneous AJT)
-/

namespace AlonJaegerTarsiUniform

open scoped BigOperators
open MvPolynomial

section CappedDeg5Core

variable {p m : ℕ}

/-- Helper: `(pderiv i (pderiv j f)) = pderiv j (pderiv i f)`. -/
private lemma pderiv_comm_local (i j : Fin m) (f : MvPolynomial (Fin m) (ZMod p)) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext α
  rw [coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_of_ne hij, add_zero, add_zero,
      add_right_comm]
    ring

/-- The symmetric 5-tensor of 5th partial derivatives of `Q` evaluated at `0`. -/
noncomputable def T5 (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) : ZMod p :=
  (pderiv a (pderiv b (pderiv c (pderiv d (pderiv e Q))))).coeff 0

lemma T5_swap12 (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) :
    T5 Q a b c d e = T5 Q b a c d e := by
  unfold T5; rw [pderiv_comm_local a b]

lemma T5_swap23 (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) :
    T5 Q a b c d e = T5 Q a c b d e := by
  unfold T5; rw [pderiv_comm_local b c]

lemma T5_swap34 (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) :
    T5 Q a b c d e = T5 Q a b d c e := by
  unfold T5; rw [pderiv_comm_local c d]

lemma T5_swap45 (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) :
    T5 Q a b c d e = T5 Q a b c e d := by
  unfold T5; rw [pderiv_comm_local d e]

/-- Explicit formula relating `T5 Q a b c d e` to `Q.coeff (e_a + e_b + e_c + e_d + e_e)`. -/
lemma T5_eq_mul_coeff (Q : MvPolynomial (Fin m) (ZMod p)) (a b c d e : Fin m) :
    ∃ mult : ZMod p,
      T5 Q a b c d e = mult *
        Q.coeff (Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) + Finsupp.single c (1 : ℕ) +
          Finsupp.single d (1 : ℕ) + Finsupp.single e (1 : ℕ)) := by
  unfold T5
  rw [coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean,
    coeff_pderiv_clean, zero_add]
  refine ⟨(((0 : Fin m →₀ ℕ) a + 1 : ℕ) : ZMod p) *
    (((Finsupp.single a (1 : ℕ)) b + 1 : ℕ) : ZMod p) *
    ((((Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) c + 1 : ℕ) : ZMod p) *
    ((((Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) + Finsupp.single c (1 : ℕ)) d + 1 : ℕ) : ZMod p) *
    (((Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) + Finsupp.single c (1 : ℕ) +
      Finsupp.single d (1 : ℕ)) e + 1 : ℕ) : ZMod p))), ?_⟩
  ring

/-- Exact formula for `T5 Q i i i j j` (`i ≠ j`): `12 * Q.coeff (3 e_i + 2 e_j)`. -/
lemma T5_32 (Q : MvPolynomial (Fin m) (ZMod p)) {i j : Fin m} (hij : i ≠ j) :
    T5 Q i i i j j = (12 : ZMod p) * Q.coeff (Finsupp.single i (3 : ℕ) + Finsupp.single j (2 : ℕ)) := by
  unfold T5
  rw [coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean,
    coeff_pderiv_clean]
  have hexp : (0 : Fin m →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) +
      Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single j (1 : ℕ) =
      Finsupp.single i (3 : ℕ) + Finsupp.single j (2 : ℕ) := by
    ext x
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply]
    split_ifs <;> omega
  rw [hexp]
  simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm hij)]
  norm_num; ring

/-- Exact formula for `T5 Q i i i j k` (pairwise distinct `i, j, k`): `6 * Q.coeff (3 e_i + e_j + e_k)`. -/
lemma T5_311 (Q : MvPolynomial (Fin m) (ZMod p)) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T5 Q i i i j k = (6 : ZMod p) *
      Q.coeff (Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single k (1 : ℕ)) := by
  unfold T5
  rw [coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean, coeff_pderiv_clean,
    coeff_pderiv_clean]
  have hexp : (0 : Fin m →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) +
      Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single k (1 : ℕ) =
      Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single k (1 : ℕ) := by
    ext x
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply]
    split_ifs <;> omega
  rw [hexp]
  simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_of_ne (Ne.symm hik),
    Finsupp.single_eq_of_ne (Ne.symm hjk)]
  norm_num; ring

/-- Under `CappedMinExp 3`, `T5 Q a b c d e = 0` unless some index appears at least 3 times
AND no index appears 4 or more times. -/
lemma T5_eq_zero_of_not_capped3 (Q : MvPolynomial (Fin m) (ZMod p))
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    (a b c d e : Fin m)
    (hbad : ¬ ((∃ i : Fin m, 3 ≤ (Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) +
      Finsupp.single c (1 : ℕ) + Finsupp.single d (1 : ℕ) + Finsupp.single e (1 : ℕ)) i) ∧
      (∀ i : Fin m, (Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) +
      Finsupp.single c (1 : ℕ) + Finsupp.single d (1 : ℕ) + Finsupp.single e (1 : ℕ)) i ≤ 3))) :
    T5 Q a b c d e = 0 := by
  rcases T5_eq_mul_coeff Q a b c d e with ⟨mult, hmul⟩
  rw [hmul]
  let α := Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) + Finsupp.single c (1 : ℕ) +
    Finsupp.single d (1 : ℕ) + Finsupp.single e (1 : ℕ)
  have hQ0 : Q.coeff α = 0 := by
    by_contra hne
    exact hbad (hcap α (mem_support_iff.mpr hne))
  rw [hQ0, mul_zero]

/-- Any `T5` entry with a 4-fold repetition vanishes under `CappedMinExp 3`. -/
lemma T5_four_same_eq_zero (Q : MvPolynomial (Fin m) (ZMod p))
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    (i x : Fin m) : T5 Q i i i i x = 0 := by
  apply T5_eq_zero_of_not_capped3 Q hcap
  intro ⟨_, hle⟩
  have h4 := hle i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h4
  omega

/-- Fundamental contraction identity from `dirDeriv B r (dirDeriv B r Q) = 0`:
for any `c d e : Fin m` and `r : Fin m`, `∑ a, ∑ b, B a r * B b r * T5 Q a b c d e = 0`. -/
lemma dirDeriv_sq_T5_eq_zero (B : Matrix (Fin m) (Fin m) (ZMod p))
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (r c d e : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, B a r * B b r * T5 Q a b c d e = 0 := by
  have h0 : pderiv c (pderiv d (pderiv e (dirDeriv B r (dirDeriv B r Q)))) = 0 := by
    rw [hD2 r, map_zero, map_zero, map_zero]
  have hcomm : pderiv c (pderiv d (pderiv e (dirDeriv B r (dirDeriv B r Q)))) =
      dirDeriv B r (dirDeriv B r (pderiv c (pderiv d (pderiv e Q)))) := by
    rw [pderiv_dirDeriv, pderiv_dirDeriv, pderiv_dirDeriv, pderiv_dirDeriv,
      pderiv_dirDeriv, pderiv_dirDeriv]
  rw [hcomm] at h0
  have hc0 := congrArg (fun f => f.coeff 0) h0
  rw [mcoeff_zero] at hc0
  have hdir : dirDeriv B r (dirDeriv B r (pderiv c (pderiv d (pderiv e Q)))) =
      ∑ a : Fin m, ∑ b : Fin m,
        C (B a r * B b r) * pderiv a (pderiv b (pderiv c (pderiv d (pderiv e Q)))) := by
    unfold dirDeriv
    simp only [map_sum, pderiv_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [map_mul]; ring
  rw [hdir, coeff_sum] at hc0
  simp only [coeff_sum, coeff_C_mul] at hc0
  exact hc0

/-- Equation (1): for pairwise distinct `i, j, k` and any `r`,
`T5 Q i i i j k * B i r ^ 2 + T5 Q j j j i k * B j r ^ 2 + T5 Q k k k i j * B k r ^ 2 = 0`. -/
lemma eq1_triple (B : Matrix (Fin m) (Fin m) (ZMod p))
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : Fin m) :
    T5 Q i i i j k * (B i r) ^ 2 + T5 Q j j j i k * (B j r) ^ 2 + T5 Q k k k i j * (B k r) ^ 2 = 0 := by
  have hsum := dirDeriv_sq_T5_eq_zero B Q hD2 r i j k
  -- Only `(a, b) ∈ {(i,i), (j,j), (k,k)}` can produce an index of multiplicity ≥ 3!
  have hzero : ∀ a b : Fin m, ¬ ((a = i ∧ b = i) ∨ (a = j ∧ b = j) ∨ (a = k ∧ b = k)) →
      T5 Q a b i j k = 0 := by
    intro a b hnot
    apply T5_eq_zero_of_not_capped3 Q hcap
    intro ⟨⟨x, hx3⟩, _⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hx3
    split_ifs at hx3 <;> omega
  have hinner : ∀ a : Fin m,
      (∑ b : Fin m, B a r * B b r * T5 Q a b i j k) =
      if a = i then T5 Q i i i j k * (B i r) ^ 2
      else if a = j then T5 Q j j j i k * (B j r) ^ 2
      else if a = k then T5 Q k k k i j * (B k r) ^ 2
      else 0 := by
    intro a
    by_cases hai : a = i
    · subst a; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · ring
      · intro b _ hbi; rw [hzero i b (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · by_cases haj : a = j
      · subst a; simp only [hai, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · rw [T5_swap34]; ring
        · intro b _ hbj; rw [hzero j b (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · by_cases hak : a = k
        · subst a; simp only [hai, haj, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · rw [T5_swap45, T5_swap34]; ring
          · intro b _ hbk; rw [hzero k b (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hai, haj, hak, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b _
          rw [hzero a b (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction), mul_zero]
  simp_rw [hinner] at hsum
  have hS : ({i, j, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hS] at hsum
  · rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at hsum
    simp only [↓reduceIte, hij.symm, hik.symm, hjk.symm] at hsum
    linear_combination hsum
  · intro a _ ha
    have ha1 : a ≠ i := fun h => ha (by simp [h])
    have ha2 : a ≠ j := fun h => ha (by simp [h])
    have ha3 : a ≠ k := fun h => ha (by simp [h])
    simp [ha1, ha2, ha3]

/-- Equation (2) (simplified under `CappedMinExp 3`, where `a_ij = T5 i i i i j = 0`):
for `i ≠ j` and any `r`,
`T5 Q j j j i i * (B j r)^2 + 2 * B i r * (∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r) = 0`. -/
lemma eq2_pair (B : Matrix (Fin m) (Fin m) (ZMod p))
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j : Fin m} (hij : i ≠ j) (r : Fin m) :
    T5 Q j j j i i * (B j r) ^ 2 +
      (2 : ZMod p) * B i r * (∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r) = 0 := by
  have hsum := dirDeriv_sq_T5_eq_zero B Q hD2 r i i j
  have hzero : ∀ a b : Fin m, ¬ ((a = j ∧ b = j) ∨ (a = i ∧ b ≠ i) ∨ (a ≠ i ∧ b = i)) →
      T5 Q a b i i j = 0 := by
    intro a b hnot
    by_cases hab : a = i ∧ b = i
    · rcases hab with ⟨ha, hb⟩; subst a; subst b
      exact T5_four_same_eq_zero Q hcap i j
    · apply T5_eq_zero_of_not_capped3 Q hcap
      intro ⟨⟨x, hx3⟩, _⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hx3
      split_ifs at hx3 <;> omega
  have hsplit_a : (∑ a : Fin m, ∑ b : Fin m, B a r * B b r * T5 Q a b i i j) =
      (∑ b : Fin m, B i r * B b r * T5 Q i b i i j) +
      (∑ a ∈ Finset.univ.erase i, ∑ b : Fin m, B a r * B b r * T5 Q a b i i j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hsplit_a] at hsum
  have hpart1 : (∑ b : Fin m, B i r * B b r * T5 Q i b i i j) =
      B i r * ∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), T5_four_same_eq_zero Q hcap i j, mul_zero,
      zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [T5_swap23, T5_swap34, T5_swap45]; ring
  have hpart2 : (∑ a ∈ Finset.univ.erase i, ∑ b : Fin m, B a r * B b r * T5 Q a b i i j) =
      T5 Q j j j i i * (B j r) ^ 2 +
      B i r * ∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r := by
    have hinner : ∀ a ∈ Finset.univ.erase i,
        (∑ b : Fin m, B a r * B b r * T5 Q a b i i j) =
        B i r * (T5 Q i i i j a * B a r) +
        if a = j then T5 Q j j j i i * (B j r) ^ 2 else 0 := by
      intro a ha
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      by_cases haj : a = j
      · subst a; simp only [↓reduceIte]
        rw [Finset.sum_eq_add i j hij]
        · have h1 : T5 Q j i i i j = T5 Q i i i j j := by
            rw [T5_swap12, T5_swap23, T5_swap34]
          have h2 : T5 Q j j i i j = T5 Q j j j i i := by
            rw [T5_swap45, T5_swap34]
          rw [h1, h2]; ring
        · intro b _ ⟨hbi, hbj⟩
          rw [hzero j b (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [haj, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single i]
        · have h1 : T5 Q a i i i j = T5 Q i i i j a := by
            rw [T5_swap12, T5_swap23, T5_swap34, T5_swap45]
          rw [h1]; ring
        · intro b _ hbi
          rw [hzero a b (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hjsum : (∑ a ∈ Finset.univ.erase i, if a = j then T5 Q j j j i i * (B j r) ^ 2 else 0) =
        T5 Q j j j i i * (B j r) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj]
      · intro h; exact False.elim (h (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    rw [hjsum, add_comm]
  rw [hpart1, hpart2] at hsum
  linear_combination hsum

/-- Equation (3) (`H_i(B_r, B_r) = 0` under `CappedMinExp 3`):
for every `i, r`, `∑ j ∈ Finset.univ.erase i, B j r * (∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r) = 0`. -/
lemma eq3_triple_same (B : Matrix (Fin m) (Fin m) (ZMod p))
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    (i r : Fin m) :
    ∑ j ∈ Finset.univ.erase i, B j r * (∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r) = 0 := by
  have hsum := dirDeriv_sq_T5_eq_zero B Q hD2 r i i i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have h0a : (∑ b : Fin m, B i r * B b r * T5 Q i b i i i) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    have h4 : T5 Q i b i i i = 0 := by
      rw [T5_swap23, T5_swap34, T5_swap45]; exact T5_four_same_eq_zero Q hcap i b
    rw [h4, mul_zero]
  rw [h0a, zero_add] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0b : B j r * B i r * T5 Q j i i i i = 0 := by
    have h4 : T5 Q j i i i i = 0 := by
      rw [T5_swap12, T5_swap23, T5_swap34, T5_swap45]; exact T5_four_same_eq_zero Q hcap i j
    rw [h4, mul_zero]
  rw [h0b, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have hsym : T5 Q j k i i i = T5 Q i i i j k := by
    rw [T5_swap23, T5_swap34, T5_swap45, T5_swap12, T5_swap23, T5_swap34]
  rw [hsym]; ring

/-! ### Linear algebra helpers on rows of invertible `B` and their entrywise squares `L_i` -/

/-- Row independence of invertible `B`: if `∑ i, c i * B i r = 0` for all `r`, then `c = 0`. -/
lemma coeff_eq_zero_of_row_comb_eq_zero [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (c : Fin m → ZMod p) (hc : ∀ r : Fin m, ∑ i : Fin m, c i * B i r = 0) :
    ∀ i : Fin m, c i = 0 := by
  have hvm : Matrix.vecMul c B = 0 := by ext r; exact hc r
  have h1 := congrArg (fun v => Matrix.vecMul v B⁻¹) hvm
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hBdet, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
  intro i; exact congrFun h1 i

/-- Every row of invertible `B` is nonzero. -/
lemma exists_entry_ne_zero_of_isUnit_det [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det) (i : Fin m) :
    ∃ r : Fin m, B i r ≠ 0 := by
  by_contra hall; push Not at hall
  have hc := coeff_eq_zero_of_row_comb_eq_zero B hBdet (Pi.single i (1 : ZMod p)) (fun r => by
    rw [Finset.sum_eq_single i]
    · simp [hall r]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro h; exact False.elim (h (Finset.mem_univ _))) i
  rw [Pi.single_eq_same] at hc
  exact one_ne_zero hc

/-- Entrywise square of row `i` of `B`. -/
def sqRow (B : Matrix (Fin m) (Fin m) (ZMod p)) (i : Fin m) : Fin m → ZMod p :=
  fun r => (B i r) ^ 2

/-- Two rows `i, j` have proportional squares. -/
def PropSq (B : Matrix (Fin m) (Fin m) (ZMod p)) (i j : Fin m) : Prop :=
  ∃ c : ZMod p, c ≠ 0 ∧ ∀ r : Fin m, sqRow B j r = c * sqRow B i r

lemma propSq_refl [Fact (Nat.Prime p)] (B : Matrix (Fin m) (Fin m) (ZMod p)) (i : Fin m) : PropSq B i i :=
  ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

lemma propSq_symm [Fact (Nat.Prime p)] (B : Matrix (Fin m) (Fin m) (ZMod p)) {i j : Fin m}
    (h : PropSq B i j) : PropSq B j i := by
  rcases h with ⟨c, hc, hEq⟩
  refine ⟨c⁻¹, inv_ne_zero hc, fun r => ?_⟩
  rw [hEq r, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma propSq_trans [Fact (Nat.Prime p)] (B : Matrix (Fin m) (Fin m) (ZMod p)) {i j k : Fin m}
    (h1 : PropSq B i j) (h2 : PropSq B j k) : PropSq B i k := by
  rcases h1 with ⟨c1, hc1, hE1⟩
  rcases h2 with ⟨c2, hc2, hE2⟩
  refine ⟨c2 * c1, mul_ne_zero hc2 hc1, fun r => ?_⟩
  rw [hE2 r, hE1 r, mul_assoc]

lemma support_eq_of_propSq [Fact (Nat.Prime p)] (B : Matrix (Fin m) (Fin m) (ZMod p)) {i j : Fin m}
    (h : PropSq B i j) (r : Fin m) : B j r = 0 ↔ B i r = 0 := by
  rcases h with ⟨c, hc, hEq⟩
  have hr := hEq r
  dsimp [sqRow] at hr
  constructor
  · intro hj; rw [hj, zero_pow (by omega)] at hr
    have hsq0 : (B i r) ^ 2 = 0 := (mul_eq_zero.mp hr.symm).resolve_left hc
    exact eq_zero_of_pow_eq_zero hsq0
  · intro hi; rw [hi, zero_pow (by omega), mul_zero] at hr
    exact eq_zero_of_pow_eq_zero hr

/-- `sqRow B i` and `sqRow B j` are linearly independent iff `¬ PropSq B i j` (for invertible `B`). -/
lemma sqRow_linIndep_of_not_propSq [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det) {i j : Fin m}
    (hnot : ¬ PropSq B i j) (α β : ZMod p)
    (hcomb : ∀ r : Fin m, α * sqRow B i r + β * sqRow B j r = 0) :
    α = 0 ∧ β = 0 := by
  by_cases hβ : β = 0
  · subst hβ
    rcases exists_entry_ne_zero_of_isUnit_det B hBdet i with ⟨r₀, hr₀⟩
    have h0 := hcomb r₀; simp only [zero_mul, add_zero] at h0
    have hsq_ne : sqRow B i r₀ ≠ 0 := pow_ne_zero 2 hr₀
    exact ⟨(mul_eq_zero.mp h0).resolve_right hsq_ne, rfl⟩
  · exfalso; apply hnot
    have hα : α ≠ 0 := by
      intro hα0; subst hα0
      rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
      have h0 := hcomb r₀; simp only [zero_mul, zero_add] at h0
      exact hβ ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hr₀))
    refine ⟨-(α * β⁻¹), neg_ne_zero.mpr (mul_ne_zero hα (inv_ne_zero hβ)), fun r => ?_⟩
    have hr := hcomb r
    have h1 : β * sqRow B j r = -(α * sqRow B i r) := eq_neg_of_add_eq_zero_right hr
    have h2 := congrArg (β⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul] at h2
    rw [h2]; ring

/-- `sqRow B k` lies in the 2D span of `sqRow B i` and `sqRow B j`. -/
def InSqSpan (B : Matrix (Fin m) (Fin m) (ZMod p)) (i j k : Fin m) : Prop :=
  ∃ α β : ZMod p, ∀ r : Fin m, sqRow B k r = α * sqRow B i r + β * sqRow B j r

lemma eq1_inSqSpan_or_zero [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnot_ij : ¬ PropSq B i j) (hnot_span : ¬ InSqSpan B i j k) :
    T5 Q i i i j k = 0 ∧ T5 Q j j j i k = 0 ∧ T5 Q k k k i j = 0 := by
  have hk0 : T5 Q k k k i j = 0 := by
    by_contra hne
    apply hnot_span
    refine ⟨-(T5 Q i i i j k * (T5 Q k k k i j)⁻¹), -(T5 Q j j j i k * (T5 Q k k k i j)⁻¹), fun r => ?_⟩
    have h1 := eq1_triple B Q hD2 hcap hij hik hjk r
    have h2 : T5 Q k k k i j * sqRow B k r = -(T5 Q i i i j k * sqRow B i r + T5 Q j j j i k * sqRow B j r) :=
      eq_neg_of_add_eq_zero_right h1
    have h3 := congrArg ((T5 Q k k k i j)⁻¹ * ·) h2
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at h3
    rw [h3]; ring
  have h12 : ∀ r : Fin m, T5 Q i i i j k * sqRow B i r + T5 Q j j j i k * sqRow B j r = 0 := by
    intro r; have h1 := eq1_triple B Q hD2 hcap hij hik hjk r
    rw [hk0, zero_mul, add_zero] at h1; exact h1
  rcases sqRow_linIndep_of_not_propSq B hBdet hnot_ij _ _ h12 with ⟨hi0, hj0⟩
  exact ⟨hi0, hj0, hk0⟩

/-- If `i, j` have independent squares and `k` is proportional to `j` (`k ≠ j`), then `T5 Q i i i j k = 0`. -/
lemma T5_eq_zero_of_propSq_second [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k)
    (hnot_ij : ¬ PropSq B i j) (hjk_prop : PropSq B j k) :
    T5 Q i i i j k = 0 := by
  have hik : i ≠ k := fun heq => hnot_ij (heq ▸ propSq_symm B hjk_prop)
  rcases hjk_prop with ⟨c, _, hEq⟩
  have hcomb : ∀ r : Fin m,
      T5 Q i i i j k * sqRow B i r + (T5 Q j j j i k + c * T5 Q k k k i j) * sqRow B j r = 0 := by
    intro r
    have h1 := eq1_triple B Q hD2 hcap hij hik hjk r
    dsimp [sqRow] at hEq ⊢
    rw [hEq r] at h1
    linear_combination h1
  exact (sqRow_linIndep_of_not_propSq B hBdet hnot_ij _ _ hcomb).1

/-- If `i, k` have proportional squares (`L_k = c L_i`, `k ≠ i`) and `L_i, L_j` are independent,
then `T5 Q j j j i k = 0` and `T5 Q i i i j k + c * T5 Q k k k i j = 0`. -/
lemma eq1_propSq_first [Fact (Nat.Prime p)]
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (hnot_ij : ¬ PropSq B i j) {c : ZMod p} (hc_eq : ∀ r : Fin m, sqRow B k r = c * sqRow B i r)
    (hc_ne : c ≠ 0) :
    T5 Q j j j i k = 0 ∧ T5 Q i i i j k + c * T5 Q k k k i j = 0 := by
  have hjk : j ≠ k := fun heq => hnot_ij ⟨c, hc_ne, fun r => by rw [heq]; exact hc_eq r⟩
  have hcomb : ∀ r : Fin m,
      (T5 Q i i i j k + c * T5 Q k k k i j) * sqRow B i r + T5 Q j j j i k * sqRow B j r = 0 := by
    intro r
    have h1 := eq1_triple B Q hD2 hcap hij hik hjk r
    dsimp [sqRow] at hc_eq ⊢
    rw [hc_eq r] at h1
    linear_combination h1
  rcases sqRow_linIndep_of_not_propSq B hBdet hnot_ij _ _ hcomb with ⟨h1, h2⟩
  exact ⟨h2, h1⟩

/-! ### Section 4.1 (Capped `a_ij = 0` case): No `b_ji ≠ 0` between independent squares -/

/-- Lemma 4.1a: If `b_ji ≠ 0` and `L_i, L_j` are independent, then `supp(u_j) ⊆ supp(u_i)`,
every `h ∈ InSqSpan i j` has `supp(u_h) ⊆ supp(u_i)`, and `T5 Q i i i j k = 0` for every
`k` outside the class of `i`. -/
lemma capped_41_step1 [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j : Fin m} (hnot_ij : ¬ PropSq B i j) (hbji : T5 Q j j j i i ≠ 0) :
    (∀ r : Fin m, B i r = 0 → B j r = 0) ∧
    (∀ h : Fin m, InSqSpan B i j h → ∀ r : Fin m, B i r = 0 → B h r = 0) ∧
    (∀ k : Fin m, k ≠ i → ¬ PropSq B i k → k ≠ j → T5 Q i i i j k = 0) := by
  have hij : i ≠ j := fun heq => hnot_ij (heq ▸ propSq_refl B i)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  have hsupp_j : ∀ r : Fin m, B i r = 0 → B j r = 0 := by
    intro r hi0
    have h2 := eq2_pair B Q hD2 hcap hij r
    rw [hi0, mul_zero, zero_mul, add_zero] at h2
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left hbji)
  have hsupp_span : ∀ h : Fin m, InSqSpan B i j h → ∀ r : Fin m, B i r = 0 → B h r = 0 := by
    intro h ⟨α, β, hEq⟩ r hi0
    have hr := hEq r
    dsimp [sqRow] at hr
    rw [hi0, hsupp_j r hi0, zero_pow (by omega), mul_zero, mul_zero, add_zero] at hr
    exact eq_zero_of_pow_eq_zero hr
  -- Express `sqRow B j r` as `B i r * (...)` using ONLY rows in `InSqSpan B i j`!
  have hLj_eq : ∀ r : Fin m,
      sqRow B j r = B i r * (-(2 * (T5 Q j j j i i)⁻¹) *
        ∑ h ∈ Finset.univ.erase i, T5 Q i i i j h * B h r) := by
    intro r
    have h2 := eq2_pair B Q hD2 hcap hij r
    have h1 : T5 Q j j j i i * sqRow B j r =
        -(2 * B i r * ∑ h ∈ Finset.univ.erase i, T5 Q i i i j h * B h r) :=
      eq_neg_of_add_eq_zero_left h2
    have h3 := congrArg ((T5 Q j j j i i)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ hbji, one_mul] at h3
    rw [h3]; ring
  refine ⟨hsupp_j, hsupp_span, ?_⟩
  intro k hki hnot_ik hkj
  by_cases hspan : InSqSpan B i j k
  · by_cases hjk_prop : PropSq B j k
    · exact T5_eq_zero_of_propSq_second B hBdet Q hD2 hcap hij hkj.symm hnot_ij hjk_prop
    · -- `L_k = α L_i + β L_j` with `α ≠ 0` and `β ≠ 0`!
      rcases hspan with ⟨α, β, hEq⟩
      have hα : α ≠ 0 := fun hα0 => hjk_prop ⟨β, by
        intro hβ0; rcases exists_entry_ne_zero_of_isUnit_det B hBdet k with ⟨r₀, hr₀⟩
        have := hEq r₀; rw [hα0, hβ0, zero_mul, zero_mul, add_zero] at this
        exact pow_ne_zero 2 hr₀ this, fun r => by rw [hEq r, hα0, zero_mul, zero_add]⟩
      have hβ : β ≠ 0 := fun hβ0 => hnot_ik ⟨α, by
        intro hα0; rcases exists_entry_ne_zero_of_isUnit_det B hBdet k with ⟨r₀, hr₀⟩
        have := hEq r₀; rw [hα0, hβ0, zero_mul, zero_mul, add_zero] at this
        exact pow_ne_zero 2 hr₀ this, fun r => by rw [hEq r, hβ0, zero_mul, add_zero]⟩
      -- Note `InSqSpan B i k h ↔ InSqSpan B i j h`!
      have hspan_iff : ∀ h : Fin m, InSqSpan B i k h → InSqSpan B i j h := by
        intro h ⟨a, b, hab⟩
        exact ⟨a + b * α, b * β, fun r => by rw [hab r, hEq r]; ring⟩
      -- Substitute `L_k = α L_i + β L_j` into Eq. (2) for `(i, k)`!
      let coeffVec : Fin m → ZMod p := fun h =>
        if h = i then T5 Q k k k i i * α
        else T5 Q k k k i i * β * (-(2 * (T5 Q j j j i i)⁻¹)) * T5 Q i i i j h +
          (2 : ZMod p) * T5 Q i i i k h
      have hcomb0 : ∀ r : Fin m, ∑ h : Fin m, coeffVec h * B h r = 0 := by
        intro r
        by_cases hir : B i r = 0
        · apply Finset.sum_eq_zero; intro h _
          by_cases hhi : h = i
          · subst h; rw [hir, mul_zero]
          · by_cases hsp : InSqSpan B i j h
            · rw [hsupp_span h hsp r hir, mul_zero]
            · -- Both `T5 Q i i i j h = 0` and `T5 Q i i i k h = 0`!
              have h1 : T5 Q i i i j h = 0 := by
                by_cases hhj : h = j
                · subst h; exact False.elim (hsp ⟨0, 1, fun t => by simp⟩)
                · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij (Ne.symm hhi) (Ne.symm hhj) hnot_ij hsp).1
              have h2 : T5 Q i i i k h = 0 := by
                by_cases hhk : h = k
                · subst h; exact False.elim (hsp ⟨α, β, hEq⟩)
                · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hki.symm (Ne.symm hhi) (Ne.symm hhk) hnot_ik
                    (fun hsp' => hsp (hspan_iff h hsp'))).1
              simp [coeffVec, hhi, h1, h2]
        · have heq2 := eq2_pair B Q hD2 hcap hki.symm r
          have hmul : B i r * (∑ h : Fin m, coeffVec h * B h r) = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [coeffVec, ↓reduceIte]
            have hsum_er : ∑ h ∈ Finset.univ.erase i,
                (if h = i then T5 Q k k k i i * α
                  else T5 Q k k k i i * β * (-(2 * (T5 Q j j j i i)⁻¹)) * T5 Q i i i j h +
                    (2 : ZMod p) * T5 Q i i i k h) * B h r =
                T5 Q k k k i i * β * (-(2 * (T5 Q j j j i i)⁻¹)) *
                  (∑ h ∈ Finset.univ.erase i, T5 Q i i i j h * B h r) +
                (2 : ZMod p) * (∑ h ∈ Finset.univ.erase i, T5 Q i i i k h * B h r) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro h hh
              have hhi : h ≠ i := (Finset.mem_erase.mp hh).1
              simp only [hhi, ↓reduceIte]; ring
            rw [hsum_er]
            have hLk := hEq r
            rw [hLj_eq r] at hLk
            dsimp [sqRow] at hLk heq2 ⊢
            rw [hLk] at heq2
            linear_combination heq2
          exact (mul_eq_zero.mp hmul).resolve_left hir
      have hall0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet coeffVec hcomb0
      have hci := hall0 i; simp only [coeffVec, ↓reduceIte] at hci
      have hbki0 : T5 Q k k k i i = 0 := (mul_eq_zero.mp hci).resolve_right hα
      have hcj := hall0 j; simp only [coeffVec, hij.symm, ↓reduceIte, hbki0, zero_mul, zero_add] at hcj
      have hAikj0 : T5 Q i i i k j = 0 := (mul_eq_zero.mp hcj).resolve_left h2ne
      rw [T5_swap45]; exact hAikj0
  · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij hki.symm hkj.symm hnot_ij hspan).1

/-- Lemma 4.1b: Under `CappedMinExp 3`, no reciprocal pair `b_ji ≠ 0 ∧ b_ij ≠ 0` can exist
between independent squares `L_i, L_j`. -/
lemma capped_41_no_reciprocal [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j : Fin m} (hnot_ij : ¬ PropSq B i j)
    (hbji : T5 Q j j j i i ≠ 0) (hbij : T5 Q i i i j j ≠ 0) :
    False := by
  have hij : i ≠ j := fun heq => hnot_ij (heq ▸ propSq_refl B i)
  have hnot_ji : ¬ PropSq B j i := fun h => hnot_ij (propSq_symm B h)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  rcases capped_41_step1 hp5 B hBdet Q hD2 hcap hnot_ij hbji with ⟨hsupp_j, hsupp_span_i, hA_i⟩
  rcases capped_41_step1 hp5 B hBdet Q hD2 hcap hnot_ji hbij with ⟨hsupp_i, _, hA_j⟩
  -- Prove `T5 Q i i i j k = 0` for EVERY `k ∈ class(i) \ {i}` too!
  have hA_i_class : ∀ k : Fin m, k ≠ i → PropSq B i k → T5 Q i i i j k = 0 := by
    intro k hki hprop_ik
    have hkj : k ≠ j := fun heq => hnot_ij (heq ▸ hprop_ik)
    have hnot_jk : ¬ PropSq B j k := fun h => hnot_ij (propSq_trans B hprop_ik (propSq_symm B h))
    have hnot_kj : ¬ PropSq B k j := fun h => hnot_jk (propSq_symm B h)
    rcases hprop_ik with ⟨c, hc_ne, hc_eq⟩
    rcases eq1_propSq_first B hBdet Q hD2 hcap hij hki.symm hnot_ij hc_eq hc_ne with ⟨hAjik0, hArel⟩
    -- Express `sqRow B i r` from Eq. (2) for `(j, i)`!
    have hLi_eq : ∀ r : Fin m,
        sqRow B i r = B j r * (-(2 * (T5 Q i i i j j)⁻¹) *
          ∑ h ∈ Finset.univ.erase j, T5 Q j j j i h * B h r) := by
      intro r
      have h2 := eq2_pair B Q hD2 hcap hij.symm r
      have h1 : T5 Q i i i j j * sqRow B i r =
          -(2 * B j r * ∑ h ∈ Finset.univ.erase j, T5 Q j j j i h * B h r) :=
        eq_neg_of_add_eq_zero_left h2
      have h3 := congrArg ((T5 Q i i i j j)⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel₀ hbij, one_mul] at h3
      rw [h3]; ring
    -- Note `InSqSpan B j k h → InSqSpan B i j h`!
    have hspan_jk : ∀ h : Fin m, InSqSpan B j k h → InSqSpan B i j h := by
      intro h ⟨a, b, hab⟩; exact ⟨b * c, a, fun r => by rw [hab r, hc_eq r]; ring⟩
    -- Substitute `L_k = c L_i` into Eq. (2) for `(j, k)` to get `b_kj = 0` and `b_jk = 0`!
    let cv : Fin m → ZMod p := fun h =>
      if h = j then 0
      else T5 Q k k k j j * c * (-(2 * (T5 Q i i i j j)⁻¹)) * T5 Q j j j i h +
        (2 : ZMod p) * T5 Q j j j k h
    have hcv0 : ∀ r : Fin m, ∑ h : Fin m, cv h * B h r = 0 := by
      intro r
      by_cases hjr : B j r = 0
      · apply Finset.sum_eq_zero; intro h _
        by_cases hhj : h = j
        · subst h; simp [cv]
        · by_cases hsp : InSqSpan B i j h
          · rw [hsupp_span_i h hsp r (hsupp_i r hjr), mul_zero]
          · have h1 : T5 Q j j j i h = 0 := by
              by_cases hhi : h = i
              · subst h; exact False.elim (hsp ⟨1, 0, fun t => by simp⟩)
              · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij.symm (Ne.symm hhj) (Ne.symm hhi) hnot_ji
                  (fun ⟨a, b, hab⟩ => hsp ⟨b, a, fun t => by rw [hab t]; ring⟩)).1
            have h2 : T5 Q j j j k h = 0 := by
              by_cases hhk : h = k
              · subst h; exact False.elim (hsp ⟨c, 0, fun t => by simp [hc_eq t]⟩)
              · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hkj.symm (Ne.symm hhj) (Ne.symm hhk) hnot_jk
                  (fun hsp' => hsp (hspan_jk h hsp'))).1
            simp [cv, hhj, h1, h2]
      · have heq2 := eq2_pair B Q hD2 hcap hkj.symm r
        have hmul : B j r * (∑ h : Fin m, cv h * B h r) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [cv, ↓reduceIte, zero_mul, zero_add]
          have hsum_er : ∑ h ∈ Finset.univ.erase j,
              (if h = j then 0
                else T5 Q k k k j j * c * (-(2 * (T5 Q i i i j j)⁻¹)) * T5 Q j j j i h +
                  (2 : ZMod p) * T5 Q j j j k h) * B h r =
              T5 Q k k k j j * c * (-(2 * (T5 Q i i i j j)⁻¹)) *
                (∑ h ∈ Finset.univ.erase j, T5 Q j j j i h * B h r) +
              (2 : ZMod p) * (∑ h ∈ Finset.univ.erase j, T5 Q j j j k h * B h r) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro h hh
            have hhj : h ≠ j := (Finset.mem_erase.mp hh).1
            simp only [hhj, ↓reduceIte]; ring
          rw [hsum_er]
          have hLk := hc_eq r
          rw [hLi_eq r] at hLk
          dsimp [sqRow] at hLk heq2 ⊢
          rw [hLk] at heq2
          linear_combination heq2
        exact (mul_eq_zero.mp hmul).resolve_left hjr
    have hall0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet cv hcv0
    have hci := hall0 i
    have hAjki0 : T5 Q j j j k i = 0 := by rw [T5_swap45]; exact hAjik0
    simp only [cv, hij, ↓reduceIte, hAjki0, mul_zero, add_zero] at hci
    have hbkj0 : T5 Q k k k j j = 0 := by
      have hfac : -(2 * (T5 Q i i i j j)⁻¹) * T5 Q j j j i i ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2ne (inv_ne_zero hbij))) hbji
      have hEq0 : T5 Q k k k j j * (c * (-(2 * (T5 Q i i i j j)⁻¹) * T5 Q j j j i i)) = 0 := by
        linear_combination hci
      exact (mul_eq_zero.mp hEq0).resolve_right (mul_ne_zero hc_ne hfac)
    have hck := hall0 k
    simp only [cv, hkj, ↓reduceIte, hbkj0, zero_mul, zero_add] at hck
    have hbjk0 : T5 Q j j j k k = 0 := (mul_eq_zero.mp hck).resolve_left h2ne
    -- Now Eq. (2) for `(k, j)` with `b_jk = 0` gives `T5 Q k k k j i = 0`!
    let cv2 : Fin m → ZMod p := fun h => if h = k then 0 else T5 Q k k k j h
    have hcv20 : ∀ r : Fin m, ∑ h : Fin m, cv2 h * B h r = 0 := by
      intro r
      by_cases hkr : B k r = 0
      · apply Finset.sum_eq_zero; intro h _
        by_cases hhk : h = k
        · subst h; simp [cv2]
        · by_cases hsp : InSqSpan B k j h
          · have hsp' : InSqSpan B i j h := by
              rcases hsp with ⟨a, b, hab⟩; exact ⟨a * c, b, fun t => by rw [hab t, hc_eq t]; ring⟩
            have hir : B i r = 0 := (support_eq_of_propSq B ⟨c, hc_ne, hc_eq⟩ r).mp hkr
            rw [hsupp_span_i h hsp' r hir, mul_zero]
          · have hA0 : T5 Q k k k j h = 0 := by
              by_cases hhj : h = j
              · subst h; exact False.elim (hsp ⟨0, 1, fun t => by simp⟩)
              · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hkj (Ne.symm hhk) (Ne.symm hhj) hnot_kj hsp).1
            simp [cv2, hhk, hA0]
      · have heq2 := eq2_pair B Q hD2 hcap hkj r
        rw [hbjk0, zero_mul, zero_add] at heq2
        have hsum_eq : ∑ h : Fin m, cv2 h * B h r = ∑ h ∈ Finset.univ.erase k, T5 Q k k k j h * B h r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [cv2, ↓reduceIte, zero_mul, zero_add]
          apply Finset.sum_congr rfl; intro h hh
          have hhk : h ≠ k := (Finset.mem_erase.mp hh).1
          simp [hhk]
        rw [hsum_eq]
        exact (mul_eq_zero.mp heq2).resolve_left (mul_ne_zero h2ne hkr)
    have hAkji0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet cv2 hcv20 i
    simp only [cv2, hki.symm, ↓reduceIte] at hAkji0
    have hAkij0 : T5 Q k k k i j = 0 := by rw [T5_swap45]; exact hAkji0
    rw [hAkij0, mul_zero, add_zero] at hArel
    exact hArel
  -- Now ALL `A_{ijk} = 0` for `k ≠ i, j`! So Eq. (2) for `(i, j)` gives `b_ji u_j + 2 b_ij u_i = 0`!
  let cvFinal : Fin m → ZMod p := fun h =>
    if h = j then T5 Q j j j i i else if h = i then (2 : ZMod p) * T5 Q i i i j j else 0
  have hfinal0 : ∀ r : Fin m, ∑ h : Fin m, cvFinal h * B h r = 0 := by
    intro r
    rw [Finset.sum_eq_add j i hij.symm]
    · simp only [cvFinal, ↓reduceIte, hij]
      by_cases hjr : B j r = 0
      · rw [hjr, hsupp_i r hjr]; ring
      · have heq2 := eq2_pair B Q hD2 hcap hij r
        have hsum_single : ∑ k ∈ Finset.univ.erase i, T5 Q i i i j k * B k r = T5 Q i i i j j * B j r := by
          rw [Finset.sum_eq_single j]
          · intro k hk hkj
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            by_cases hpr : PropSq B i k
            · rw [hA_i_class k hki hpr, zero_mul]
            · rw [hA_i k hki hpr hkj, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
        rw [hsum_single] at heq2
        have hfac : B j r * (T5 Q j j j i i * B j r + 2 * T5 Q i i i j j * B i r) = 0 := by
          linear_combination heq2
        exact (mul_eq_zero.mp hfac).resolve_left hjr
    · intro h _ ⟨h1, h2⟩; simp [cvFinal, h1, h2]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hb0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet cvFinal hfinal0 j
  simp only [cvFinal, ↓reduceIte] at hb0
  exact hbji hb0

/-- Section 4.1 complete (for `CappedMinExp 3`): `b_ji = 0` whenever `L_i, L_j` are independent! -/
lemma capped_41_no_b_between_indep [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j : Fin m} (hnot_ij : ¬ PropSq B i j) :
    T5 Q j j j i i = 0 := by
  classical
  by_contra hbji
  have hij : i ≠ j := fun heq => hnot_ij (heq ▸ propSq_refl B i)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  rcases capped_41_step1 hp5 B hBdet Q hD2 hcap hnot_ij hbji with ⟨hsupp_j, hsupp_span_i, hA_i⟩
  have hbij0 : T5 Q i i i j j = 0 := by
    by_contra hbij; exact capped_41_no_reciprocal hp5 B hBdet Q hD2 hcap hnot_ij hbji hbij
  -- Define the subset `I` of `class(i)` consisting of `l` with `b_jl ≠ 0`!
  let I : Finset (Fin m) := Finset.univ.filter (fun l => PropSq B i l ∧ T5 Q j j j l l ≠ 0)
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, propSq_refl B i, hbji⟩
  -- Multiplier `lam r := if B i r ≠ 0 then sqRow B j r * (sqRow B i r)⁻¹ else 0`
  let lam : Fin m → ZMod p := fun r => if B i r ≠ 0 then sqRow B j r * (sqRow B i r)⁻¹ else 0
  -- Subspace `W := span {row l of B | l ∈ I}` is closed under pointwise multiplication by `lam`!
  have hI_stable : ∀ l ∈ I, ∃ coeff : Fin m → ZMod p,
      (∀ k, k ∉ I → coeff k = 0) ∧
      ∀ r : Fin m, lam r * B l r = ∑ k ∈ I, coeff k * B k r := by
    intro l hl
    rcases (Finset.mem_filter.mp hl).2 with ⟨hprop_il, hbjl⟩
    have hnot_lj : ¬ PropSq B l j := fun h => hnot_ij (propSq_trans B hprop_il h)
    have hlj : l ≠ j := fun heq => hnot_lj (heq ▸ propSq_refl B l)
    have hblj0 : T5 Q l l l j j = 0 := by
      by_contra hblj; exact capped_41_no_reciprocal hp5 B hBdet Q hD2 hcap hnot_lj hbjl hblj
    rcases capped_41_step1 hp5 B hBdet Q hD2 hcap hnot_lj hbjl with ⟨_, _, hA_l⟩
    rcases hprop_il with ⟨c_l, hc_l_ne, hc_l_eq⟩
    -- Any `k ≠ l` with `T5 Q l l l j k ≠ 0` must lie in `I`!
    have hA_in_I : ∀ k : Fin m, k ≠ l → T5 Q l l l j k ≠ 0 → k ∈ I := by
      intro k hkl hAlk_ne
      have hkj : k ≠ j := fun heq => hAlk_ne (heq ▸ hblj0)
      have hprop_lk : PropSq B l k := by
        by_contra hnot_lk; exact hAlk_ne (hA_l k hkl hnot_lk hkj)
      have hprop_ik : PropSq B i k := propSq_trans B ⟨c_l, hc_l_ne, hc_l_eq⟩ hprop_lk
      have hnot_kj : ¬ PropSq B k j := fun h => hnot_ij (propSq_trans B hprop_ik h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, hprop_ik, ?_⟩
      intro hbjk0
      -- If `b_jk = 0`, Eq. (2) for `(k, j)` forces `T5 Q k k k j l = 0`, contradicting Eq. (1)!
      rcases hprop_lk with ⟨c_lk, hc_lk_ne, hc_lk_eq⟩
      rcases eq1_propSq_first B hBdet Q hD2 hcap hlj hkl.symm hnot_lj hc_lk_eq hc_lk_ne with ⟨_, hrel⟩
      have hAklj_ne : T5 Q k k k l j ≠ 0 := by
        intro hz; rw [hz, mul_zero, add_zero] at hrel; exact hAlk_ne hrel
      have hAkjl_ne : T5 Q k k k j l ≠ 0 := by rw [T5_swap45]; exact hAklj_ne
      let cv : Fin m → ZMod p := fun h => if h = k then 0 else T5 Q k k k j h
      have hcv0 : ∀ r : Fin m, ∑ h : Fin m, cv h * B h r = 0 := by
        intro r
        by_cases hkr : B k r = 0
        · apply Finset.sum_eq_zero; intro h _
          by_cases hhk : h = k
          · subst h; simp [cv]
          · by_cases hsp : InSqSpan B k j h
            · have hir : B i r = 0 := (support_eq_of_propSq B hprop_ik r).mp hkr
              have hsp_ij : InSqSpan B i j h := by
                rcases hprop_ik with ⟨c_ik, _, hc_ik_eq⟩
                rcases hsp with ⟨a, b, hab⟩
                exact ⟨a * c_ik, b, fun t => by rw [hab t, hc_ik_eq t]; ring⟩
              rw [hsupp_span_i h hsp_ij r hir, mul_zero]
            · have hA0 : T5 Q k k k j h = 0 := by
                by_cases hhj : h = j
                · subst h; exact False.elim (hsp ⟨0, 1, fun t => by simp⟩)
                · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hkj (Ne.symm hhk) (Ne.symm hhj) hnot_kj hsp).1
              simp [cv, hhk, hA0]
        · have heq2 := eq2_pair B Q hD2 hcap hkj r
          rw [hbjk0, zero_mul, zero_add] at heq2
          have hsum_eq : ∑ h : Fin m, cv h * B h r = ∑ h ∈ Finset.univ.erase k, T5 Q k k k j h * B h r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
            simp only [cv, ↓reduceIte, zero_mul, zero_add]
            apply Finset.sum_congr rfl; intro h hh
            have hhk : h ≠ k := (Finset.mem_erase.mp hh).1
            simp [hhk]
          rw [hsum_eq]
          exact (mul_eq_zero.mp heq2).resolve_left (mul_ne_zero h2ne hkr)
      have hl0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet cv hcv0 l
      simp only [cv, hkl.symm, ↓reduceIte] at hl0
      exact hAkjl_ne hl0
    let coeff : Fin m → ZMod p := fun k =>
      if k ∈ I ∧ k ≠ l then -(2 * c_l * (T5 Q j j j l l)⁻¹) * T5 Q l l l j k else 0
    refine ⟨coeff, fun k hk => by simp [coeff, hk], fun r => ?_⟩
    by_cases hir : B i r = 0
    · have hlam0 : lam r = 0 := by simp [lam, hir]
      rw [hlam0, zero_mul]
      symm; apply Finset.sum_eq_zero; intro k hk
      have hkr : B k r = 0 := (support_eq_of_propSq B (Finset.mem_filter.mp hk).2.1 r).mpr hir
      rw [hkr, mul_zero]
    · have hlr : B l r ≠ 0 := mt (support_eq_of_propSq B ⟨c_l, hc_l_ne, hc_l_eq⟩ r).mp hir
      have heq2 := eq2_pair B Q hD2 hcap hlj r
      have hsum_I : ∑ k ∈ Finset.univ.erase l, T5 Q l l l j k * B k r =
          ∑ k ∈ I.erase l, T5 Q l l l j k * B k r := by
        symm; apply Finset.sum_subset (fun k hk => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩)
        intro k hk hnotI
        have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
        have hnotI' : k ∉ I := fun hI => hnotI (Finset.mem_erase.mpr ⟨hkl, hI⟩)
        have hA0 : T5 Q l l l j k = 0 := by
          by_contra hne; exact hnotI' (hA_in_I k hkl hne)
        rw [hA0, zero_mul]
      rw [hsum_I] at heq2
      have hsum_coeff : ∑ k ∈ I, coeff k * B k r =
          -(2 * c_l * (T5 Q j j j l l)⁻¹) * ∑ k ∈ I.erase l, T5 Q l l l j k * B k r := by
        rw [← Finset.add_sum_erase _ _ hl, Finset.mul_sum]
        have hzero_l : coeff l * B l r = 0 := by simp [coeff]
        rw [hzero_l, zero_add]
        apply Finset.sum_congr rfl; intro k hk
        have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
        have hkI : k ∈ I := Finset.mem_of_mem_erase hk
        dsimp only [coeff]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkI, hkl⟩)]; ring
      rw [hsum_coeff]
      have hlam_r : lam r = sqRow B j r * (sqRow B i r)⁻¹ := by
        dsimp [lam]; exact ite_eq_left_of_eq_true _ _ (eq_true hir)
      rw [hlam_r]
      have hsq_l : sqRow B l r = c_l * sqRow B i r := hc_l_eq r
      have hsq_i_ne : sqRow B i r ≠ 0 := pow_ne_zero 2 hir
      have hEq_step : T5 Q j j j l l * sqRow B j r =
          -(2 * B l r * ∑ k ∈ I.erase l, T5 Q l l l j k * B k r) := eq_neg_of_add_eq_zero_left heq2
      have hEq_div := congrArg (fun z => (T5 Q j j j l l)⁻¹ * z) hEq_step
      rw [← mul_assoc, inv_mul_cancel₀ hbjl, one_mul] at hEq_div
      rw [hEq_div]
      -- Now both sides equal `-(2 * (T5 Q j j j l l)⁻¹ * B l r * (∑ ...) * (sqRow B i r)⁻¹ * B l r)`!
      have hBsq : B l r * B l r = c_l * sqRow B i r := by
        dsimp [sqRow] at hsq_l ⊢; linear_combination hsq_l
      calc (T5 Q j j j l l)⁻¹ * -(2 * B l r * ∑ k ∈ I.erase l, T5 Q l l l j k * B k r) *
              (sqRow B i r)⁻¹ * B l r
          = -(2 * (T5 Q j j j l l)⁻¹ * (B l r * B l r) * (sqRow B i r)⁻¹) *
              ∑ k ∈ I.erase l, T5 Q l l l j k * B k r := by ring
        _ = -(2 * (T5 Q j j j l l)⁻¹ * (c_l * sqRow B i r) * (sqRow B i r)⁻¹) *
              ∑ k ∈ I.erase l, T5 Q l l l j k * B k r := by rw [hBsq]
        _ = -(2 * c_l * (T5 Q j j j l l)⁻¹) *
              ∑ k ∈ I.erase l, T5 Q l l l j k * B k r := by
            rw [show 2 * (T5 Q j j j l l)⁻¹ * (c_l * sqRow B i r) * (sqRow B i r)⁻¹ =
              2 * c_l * (T5 Q j j j l l)⁻¹ * (sqRow B i r * (sqRow B i r)⁻¹) by ring,
              mul_inv_cancel₀ hsq_i_ne, mul_one]
  -- By induction on `t : ℕ`, `fun r => (lam r)^t * B i r` lies in `span {row k | k ∈ I}`!
  have hpow_in_span : ∀ t : ℕ, ∃ α : Fin m → ZMod p,
      ∀ r : Fin m, (lam r) ^ t * B i r = ∑ k ∈ I, α k * B k r := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun k => if k = i then 1 else 0, fun r => ?_⟩
      rw [pow_zero, one_mul, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hm; exact False.elim (hm hiI)
    | succ t ih =>
      rcases ih with ⟨α, hα⟩
      choose c_step _ hc_step using hI_stable
      refine ⟨fun k => ∑ l ∈ I, α l * (if hl : l ∈ I then c_step l hl k else 0), fun r => ?_⟩
      rw [pow_succ, mul_comm ((lam r) ^ t), mul_assoc, hα r, Finset.mul_sum]
      calc ∑ l ∈ I, lam r * (α l * B l r)
          = ∑ l ∈ I, α l * (lam r * B l r) := by apply Finset.sum_congr rfl; intro l _; ring
        _ = ∑ l ∈ I, α l * (∑ k ∈ I, (if hl : l ∈ I then c_step l hl k else 0) * B k r) := by
            apply Finset.sum_congr rfl; intro l hl
            congr 1; rw [hc_step l hl r]
            apply Finset.sum_congr rfl; intro k _; simp [hl]
        _ = ∑ l ∈ I, ∑ k ∈ I, (α l * (if hl : l ∈ I then c_step l hl k else 0)) * B k r := by
            apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
        _ = ∑ k ∈ I, (∑ l ∈ I, α l * (if hl : l ∈ I then c_step l hl k else 0)) * B k r := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
  -- At `t = p - 1`, `(lam r)^(p - 1) = if B j r ≠ 0 then 1 else 0` by Fermat's Little Theorem!
  rcases hpow_in_span (p - 1) with ⟨α, hα⟩
  have hproj_eq : ∀ r : Fin m, (if B j r ≠ 0 then B i r else 0) = ∑ k ∈ I, α k * B k r := by
    intro r
    rw [← hα r]
    by_cases hjr : B j r = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hjr))]
      have hlam0 : lam r = 0 := by
        dsimp [lam, sqRow]; split_ifs <;> simp [hjr]
      rw [hlam0, zero_pow (by omega), zero_mul]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjr)]
      have hir : B i r ≠ 0 := mt (hsupp_j r) hjr
      have hlam_ne : lam r ≠ 0 := by
        have hlam_r : lam r = sqRow B j r * (sqRow B i r)⁻¹ := by
          dsimp [lam]; exact ite_eq_left_of_eq_true _ _ (eq_true hir)
        rw [hlam_r]
        exact mul_ne_zero (pow_ne_zero 2 hjr) (inv_ne_zero (pow_ne_zero 2 hir))
      have hfermat : (lam r) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hlam_ne
      rw [hfermat, one_mul]
  -- Some `α l₀ ≠ 0` (`l₀ ∈ I`), since `B j` has a nonzero entry `r₀` where `B i r₀ ≠ 0`!
  have hα_ne : ∃ l₀ ∈ I, α l₀ ≠ 0 := by
    rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
    have hir₀ : B i r₀ ≠ 0 := mt (hsupp_j r₀) hr₀
    by_contra hall; push Not at hall
    have h0 := hproj_eq r₀
    rw [ite_eq_left_of_eq_true _ _ (eq_true hr₀)] at h0
    have hsum0 : ∑ k ∈ I, α k * B k r₀ = 0 := Finset.sum_eq_zero (fun k hk => by rw [hall k hk, zero_mul])
    exact hir₀ (h0.trans hsum0)
  -- Now look at Eq. (2) for `(j, i)` (with `b_ij = 0`): only `k ∈ class(j) \ {j}` survive!
  have hAjik_zero : ∀ k : Fin m, k ≠ j → k ≠ i → ¬ PropSq B j k → T5 Q j j j i k = 0 := by
    intro k hkj hki hnot_jk
    by_cases hsp : InSqSpan B i j k
    · by_cases hik_prop : PropSq B i k
      · rcases hik_prop with ⟨c, hc_ne, hc_eq⟩
        exact (eq1_propSq_first B hBdet Q hD2 hcap hij hki.symm hnot_ij hc_eq hc_ne).1
      · have hAijk0 : T5 Q i i i j k = 0 := hA_i k hki hik_prop hkj
        have hcomb : ∀ r : Fin m, T5 Q j j j i k * sqRow B j r + T5 Q k k k i j * sqRow B k r = 0 := by
          intro r
          have h1 := eq1_triple B Q hD2 hcap hij hki.symm hkj.symm r
          rw [hAijk0, zero_mul, zero_add] at h1; exact h1
        exact (sqRow_linIndep_of_not_propSq B hBdet hnot_jk _ _ hcomb).1
    · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij hki.symm hkj.symm hnot_ij hsp).2.1
  -- Build the nontrivial linear dependence on rows of `B`!
  let dep : Fin m → ZMod p := fun k =>
    if k ∈ I then T5 Q j j j i i * α k
    else if PropSq B j k ∧ k ≠ j then T5 Q j j j i k
    else 0
  have hdep0 : ∀ r : Fin m, ∑ k : Fin m, dep k * B k r = 0 := by
    intro r
    let Cj : Finset (Fin m) := Finset.univ.filter (fun k => PropSq B j k ∧ k ≠ j)
    have hdisj : Disjoint I Cj := Finset.disjoint_left.mpr (fun k hkI hkC =>
      hnot_ij (propSq_trans B (Finset.mem_filter.mp hkI).2.1 (propSq_symm B (Finset.mem_filter.mp hkC).2.1)))
    rw [← Finset.sum_subset (Finset.subset_univ (I ∪ Cj))]
    swap
    · intro k _ hk
      have h1 : k ∉ I := fun h => hk (Finset.mem_union_left Cj h)
      have h2 : ¬ (PropSq B j k ∧ k ≠ j) := fun h => hk (Finset.mem_union_right I (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
      simp [dep, h1, h2]
    rw [Finset.sum_union hdisj]
    have hsum1 : ∑ k ∈ I, dep k * B k r = T5 Q j j j i i * (if B j r ≠ 0 then B i r else 0) := by
      rw [hproj_eq r, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      simp only [dep, hk, ↓reduceIte]; ring
    have hsum2 : ∑ k ∈ Cj, dep k * B k r = ∑ k ∈ Cj, T5 Q j j j i k * B k r := by
      apply Finset.sum_congr rfl; intro k hk
      have hnotI : k ∉ I := Finset.disjoint_right.mp hdisj hk
      have hC : PropSq B j k ∧ k ≠ j := (Finset.mem_filter.mp hk).2
      simp [dep, hnotI, hC]
    rw [hsum1, hsum2]
    by_cases hjr : B j r = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hjr)), mul_zero, zero_add]
      apply Finset.sum_eq_zero; intro k hk
      have hkr : B k r = 0 := (support_eq_of_propSq B (Finset.mem_filter.mp hk).2.1 r).mpr hjr
      rw [hkr, mul_zero]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjr)]
      have heq2 := eq2_pair B Q hD2 hcap hij.symm r
      rw [hbij0, zero_mul, zero_add] at heq2
      have hinner0 := (mul_eq_zero.mp heq2).resolve_left (mul_ne_zero h2ne hjr)
      have hsplit_er : ∑ k ∈ Finset.univ.erase j, T5 Q j j j i k * B k r =
          T5 Q j j j i i * B i r + ∑ k ∈ Cj, T5 Q j j j i k * B k r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        congr 1; symm
        apply Finset.sum_subset (fun k hk => by
          have hC := (Finset.mem_filter.mp hk).2
          have hki : k ≠ i := fun heq => hnot_ij (heq ▸ propSq_symm B hC.1)
          exact Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hC.2, Finset.mem_univ k⟩⟩)
        intro k hk hnotC
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hnot_jk : ¬ PropSq B j k := fun hp => hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp, hkj⟩)
        rw [hAjik_zero k hkj hki hnot_jk, zero_mul]
      rw [← hsplit_er]; exact hinner0
  rcases hα_ne with ⟨l₀, hl₀I, hαl₀⟩
  have h0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet dep hdep0 l₀
  simp only [dep, hl₀I, ↓reduceIte] at h0
  exact mul_ne_zero hbji hαl₀ h0

/-! ### Section 4.2 (10-line proof under `CappedMinExp 3`): `b_ji = 0` for ALL `j ≠ i` -/

lemma capped_42_b_eq_zero [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    (i j : Fin m) (hij : i ≠ j) :
    T5 Q j j j i i = 0 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  -- For every `k ≠ i`: either `b_ki = 0` or `PropSq B i k` (by Section 4.1)!
  have hex_c : ∀ k : Fin m, ∃ c : ZMod p,
      (T5 Q k k k i i ≠ 0 → c ≠ 0) ∧
      ∀ r : Fin m, T5 Q k k k i i * sqRow B k r = (c * T5 Q k k k i i) * sqRow B i r := by
    intro k
    by_cases hki : k = i
    · subst k
      refine ⟨0, fun h => False.elim (h (T5_four_same_eq_zero Q hcap i i)), fun r => ?_⟩
      rw [T5_four_same_eq_zero Q hcap i i]; ring
    · by_cases hbk : T5 Q k k k i i = 0
      · exact ⟨0, fun h => False.elim (h hbk), fun r => by rw [hbk]; ring⟩
      · have hprop : PropSq B i k := by
          by_contra hnot; exact hbk (capped_41_no_b_between_indep hp5 B hBdet Q hD2 hcap hnot)
        rcases hprop with ⟨c, hc_ne, hc_eq⟩
        exact ⟨c, fun _ => hc_ne, fun r => by rw [hc_eq r]; ring⟩
  choose c hc_ne hc_eq using hex_c
  let dep : Fin m → ZMod p := fun k => if k = i then 0 else c k * T5 Q k k k i i
  have hdep0 : ∀ r : Fin m, ∑ k : Fin m, dep k * B k r = 0 := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [dep, ↓reduceIte, zero_mul, zero_add]
    have hsum_er : ∑ k ∈ Finset.univ.erase i, (if k = i then 0 else c k * T5 Q k k k i i) * B k r =
        ∑ k ∈ Finset.univ.erase i, c k * T5 Q k k k i i * B k r := by
      apply Finset.sum_congr rfl; intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki]
    rw [hsum_er]
    by_cases hir : B i r = 0
    · apply Finset.sum_eq_zero; intro k _
      by_cases hbk : T5 Q k k k i i = 0
      · rw [hbk, mul_zero, zero_mul]
      · have hsq0 := hc_eq k r
        dsimp [sqRow] at hsq0
        rw [hir, zero_pow (by omega), mul_zero] at hsq0
        have hkr : B k r = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq0).resolve_left hbk)
        rw [hkr, mul_zero]
    · have h3 := eq3_triple_same B Q hD2 hcap i r
      have h2sum : ∀ k ∈ Finset.univ.erase i,
          (2 : ZMod p) * (∑ l ∈ Finset.univ.erase i, T5 Q i i i k l * B l r) =
          -(c k * T5 Q k k k i i) * B i r := by
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have heq2 := eq2_pair B Q hD2 hcap hki.symm r
        have hsq := hc_eq k r
        dsimp [sqRow] at hsq
        rw [hsq] at heq2
        have hfac : B i r * (c k * T5 Q k k k i i * B i r +
            2 * ∑ l ∈ Finset.univ.erase i, T5 Q i i i k l * B l r) = 0 := by
          linear_combination heq2
        have hinner := (mul_eq_zero.mp hfac).resolve_left hir
        linear_combination hinner
      have hmul : -B i r * (∑ k ∈ Finset.univ.erase i, c k * T5 Q k k k i i * B k r) = 0 := by
        have h2h3 : (2 : ZMod p) * (∑ k ∈ Finset.univ.erase i,
            B k r * ∑ l ∈ Finset.univ.erase i, T5 Q i i i k l * B l r) = 0 := by rw [h3, mul_zero]
        rw [Finset.mul_sum] at h2h3
        have hrewrite : ∑ k ∈ Finset.univ.erase i,
            (2 : ZMod p) * (B k r * ∑ l ∈ Finset.univ.erase i, T5 Q i i i k l * B l r) =
            -B i r * (∑ k ∈ Finset.univ.erase i, c k * T5 Q k k k i i * B k r) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k hk
          have hstep := h2sum k hk
          linear_combination B k r * hstep
        rw [← hrewrite]; exact h2h3
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hir)
  have hj0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet dep hdep0 j
  simp only [dep, hij.symm, ↓reduceIte] at hj0
  by_contra hbj
  exact mul_ne_zero (hc_ne j hbj) hbj hj0

/-! ### Section 4.3: Eliminate all `T5 Q i i i j k` (311 terms) and conclude `capped_deg5_impossible` -/

/-- Under `CappedMinExp 3`, `T5 Q i i i j k = 0` unless `i, j, k` are pairwise distinct. -/
lemma T5_eq_zero_of_not_distinct [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    (i j k : Fin m) (hnot : i = j ∨ i = k ∨ j = k) :
    T5 Q i i i j k = 0 := by
  rcases hnot with rfl | rfl | rfl
  · exact T5_four_same_eq_zero Q hcap i k
  · rw [T5_swap45]; exact T5_four_same_eq_zero Q hcap i j
  · by_cases hij : i = j
    · subst hij; exact T5_four_same_eq_zero Q hcap i i
    · exact capped_42_b_eq_zero hp5 B hBdet Q hD2 hcap j i (Ne.symm hij)

/-- Key Property 1 of Section 4.3: for every `i, r, j`, if `B i r ≠ 0` then `∑ k, T5 Q i i i j k * B k r = 0`. -/
lemma sum_T5_eq_zero_of_entry_ne_zero [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i r : Fin m} (hir : B i r ≠ 0) (j : Fin m) :
    ∑ k : Fin m, T5 Q i i i j k * B k r = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  by_cases hij : i = j
  · subst hij
    apply Finset.sum_eq_zero; intro k _
    rw [T5_four_same_eq_zero Q hcap i k, zero_mul]
  · have heq2 := eq2_pair B Q hD2 hcap hij r
    rw [capped_42_b_eq_zero hp5 B hBdet Q hD2 hcap i j hij, zero_mul, zero_add] at heq2
    have hinner := (mul_eq_zero.mp heq2).resolve_left (mul_ne_zero h2ne hir)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), T5_swap45,
      T5_four_same_eq_zero Q hcap i j, zero_mul, zero_add]
    exact hinner

/-- Key Property 2 of Section 4.3: for proportional squares `sqRow B j = c • sqRow B i` (`c ≠ 0`),
`T5 Q i i i j k + c * T5 Q j j j i k = 0` for EVERY `k : Fin m`! -/
lemma antisymm_in_propSq_class [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j : Fin m} {c : ZMod p} (hc_ne : c ≠ 0) (hc_eq : ∀ r : Fin m, sqRow B j r = c * sqRow B i r)
    (k : Fin m) :
    T5 Q i i i j k + c * T5 Q j j j i k = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [T5_four_same_eq_zero Q hcap i k, mul_zero, add_zero]
  · let w : Fin m → ZMod p := fun l => T5 Q i i i j l + c * T5 Q j j j i l
    have hw0 : ∀ r : Fin m, ∑ l : Fin m, w l * B l r = 0 := by
      intro r
      by_cases hir : B i r = 0
      · apply Finset.sum_eq_zero; intro l _
        by_cases hpr : PropSq B i l
        · rw [(support_eq_of_propSq B hpr r).mpr hir, mul_zero]
        · have hli : l ≠ i := fun heq => hpr (heq ▸ propSq_refl B i)
          rcases eq1_propSq_first B hBdet Q hD2 hcap hli.symm hij hpr hc_eq hc_ne with ⟨_, hrel⟩
          have hrel' : T5 Q i i i j l + c * T5 Q j j j i l = 0 := by
            rw [T5_swap45 Q i i i j l]; exact hrel
          dsimp [w]; rw [hrel', zero_mul]
      · have hjr : B j r ≠ 0 := mt (support_eq_of_propSq B ⟨c, hc_ne, hc_eq⟩ r).mp hir
        have h1 := sum_T5_eq_zero_of_entry_ne_zero hp5 B hBdet Q hD2 hcap hir j
        have h2 := sum_T5_eq_zero_of_entry_ne_zero hp5 B hBdet Q hD2 hcap hjr i
        have hsplit : ∑ l : Fin m, w l * B l r =
            (∑ l : Fin m, T5 Q i i i j l * B l r) + c * (∑ l : Fin m, T5 Q j j j i l * B l r) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro l _; dsimp [w]; ring
        rw [hsplit, h1, h2, mul_zero, add_zero]
    exact coeff_eq_zero_of_row_comb_eq_zero B hBdet w hw0 k

/-- Consequence of Key Property 2: `T5 Q i i i j k = 0` whenever `i, j, k` are in the same class! -/
lemma T5_eq_zero_within_class [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {i j k : Fin m} (hij : PropSq B i j) (hik : PropSq B i k) :
    T5 Q i i i j k = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  rcases hij with ⟨cj, hcj_ne, hcj_eq⟩
  rcases hik with ⟨ck, hck_ne, hck_eq⟩
  have hjk_eq : ∀ r : Fin m, sqRow B k r = (ck * cj⁻¹) * sqRow B j r := by
    intro r; rw [hck_eq r, hcj_eq r, mul_assoc, ← mul_assoc cj⁻¹, inv_mul_cancel₀ hcj_ne, one_mul]
  have h1 := antisymm_in_propSq_class hp5 B hBdet Q hD2 hcap hcj_ne hcj_eq k
  have h2 := antisymm_in_propSq_class hp5 B hBdet Q hD2 hcap hck_ne hck_eq j
  have h3 := antisymm_in_propSq_class hp5 B hBdet Q hD2 hcap (mul_ne_zero hck_ne (inv_ne_zero hcj_ne)) hjk_eq i
  -- `h1`: `T_ijk + cj * T_jik = 0`
  -- `h2`: `T_ikj + ck * T_kij = 0` (note `T_ikj = T_ijk` and `T_kij = T_kji`!)
  -- `h3`: `T_jki + (ck * cj⁻¹) * T_kji = 0` (note `T_jki = T_jik`!)
  rw [T5_swap45 Q i i i k j] at h2
  rw [T5_swap45 Q j j j k i, T5_swap45 Q k k k j i] at h3
  have h2T : (2 : ZMod p) * T5 Q i i i j k = 0 := by
    have h3' := congrArg (cj * ·) h3
    rw [mul_zero, mul_add, ← mul_assoc,
      show cj * (ck * cj⁻¹) = ck * (cj * cj⁻¹) by ring, mul_inv_cancel₀ hcj_ne, mul_one] at h3'
    linear_combination h1 + h2 - h3'
  exact (mul_eq_zero.mp h2T).resolve_left h2ne

/-- Key Property 3 of Section 4.3: On any 2D square-line `L = span {L_u, L_v}` (`¬ PropSq B u v`),
`T5 Q i i i j k = 0` for all `i, j, k ∈ S_L`! -/
lemma T5_eq_zero_on_sqLine [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (Q : MvPolynomial (Fin m) (ZMod p))
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3))
    {u v : Fin m} (_hnot_uv : ¬ PropSq B u v) :
    ∀ i j k : Fin m, InSqSpan B u v i → InSqSpan B u v j → InSqSpan B u v k →
      T5 Q i i i j k = 0 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
  let SL : Finset (Fin m) := Finset.univ.filter (fun x => InSqSpan B u v x)
  have hSL_mem : ∀ x : Fin m, x ∈ SL ↔ InSqSpan B u v x := fun x => by simp [SL]
  -- If `i, j ∈ SL` are NOT in the same class and `k ∉ SL`, then `T5 Q i i i j k = 0`!
  have hT5_out_SL : ∀ i j k : Fin m, i ∈ SL → j ∈ SL → ¬ PropSq B i j → k ∉ SL →
      T5 Q i i i j k = 0 := by
    intro i j k hiSL hjSL hnot_ij hkNot
    have hij : i ≠ j := fun heq => hnot_ij (heq ▸ propSq_refl B i)
    have hik : i ≠ k := fun heq => hkNot (heq ▸ hiSL)
    have hjk : j ≠ k := fun heq => hkNot (heq ▸ hjSL)
    have hnot_sp : ¬ InSqSpan B i j k := by
      rintro ⟨a, b, hab⟩
      apply hkNot; rw [hSL_mem]
      rcases (hSL_mem i).mp hiSL with ⟨ai, bi, hi_eq⟩
      rcases (hSL_mem j).mp hjSL with ⟨aj, bj, hj_eq⟩
      exact ⟨a * ai + b * aj, a * bi + b * bj, fun r => by rw [hab r, hi_eq r, hj_eq r]; ring⟩
    exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij hik hjk hnot_ij hnot_sp).1
  -- Define restricted bilinear form `HL i r t := ∑ j ∈ SL, ∑ k ∈ SL, B j r * B k t * T5 Q i i i j k`
  let HL : Fin m → Fin m → Fin m → ZMod p := fun i r t =>
    ∑ j ∈ SL, ∑ k ∈ SL, B j r * B k t * T5 Q i i i j k
  have hHL_symm : ∀ i r t : Fin m, HL i r t = HL i t r := by
    intro i r t; dsimp [HL]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    rw [T5_swap45]; ring
  -- Inner sum for `j ∈ SL` outside class of `i` equals full sum `= 0` when `B i t ≠ 0`!
  have hinner_diff : ∀ i j t : Fin m, i ∈ SL → j ∈ SL → ¬ PropSq B i j → B i t ≠ 0 →
      ∑ k ∈ SL, T5 Q i i i j k * B k t = 0 := by
    intro i j t hiSL hjSL hnot_ij hit
    have heq : ∑ k ∈ SL, T5 Q i i i j k * B k t = ∑ k : Fin m, T5 Q i i i j k * B k t := by
      apply Finset.sum_subset (Finset.subset_univ SL)
      intro k _ hkNot; rw [hT5_out_SL i j k hiSL hjSL hnot_ij hkNot, zero_mul]
    rw [heq]; exact sum_T5_eq_zero_of_entry_ne_zero hp5 B hBdet Q hD2 hcap hit j
  -- Step A: `HL i r t = 0` whenever `B i r ≠ 0` AND `B i t = 0` (or vice versa)!
  have hHL_mixed : ∀ i r t : Fin m, i ∈ SL → B i r ≠ 0 → B i t = 0 → HL i r t = 0 := by
    intro i r t hiSL hir hit
    rw [hHL_symm]; dsimp [HL]
    apply Finset.sum_eq_zero; intro j hjSL
    by_cases hpr : PropSq B i j
    · have hjt : B j t = 0 := (support_eq_of_propSq B hpr t).mpr hit
      apply Finset.sum_eq_zero; intro k _; rw [hjt, zero_mul, zero_mul]
    · have h0 := hinner_diff i j r hiSL hjSL hpr hir
      have hfac : ∑ k ∈ SL, B j t * B k r * T5 Q i i i j k =
          B j t * ∑ k ∈ SL, T5 Q i i i j k * B k r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hfac, h0, mul_zero]
  -- Step B: `HL i r t = 0` whenever BOTH `B i r ≠ 0` AND `B i t ≠ 0` (via `M = B⁻¹` matrix `C`)!
  have hHL_both : ∀ i r t : Fin m, i ∈ SL → B i r ≠ 0 → B i t ≠ 0 → HL i r t = 0 := by
    intro i₀ r₀ t₀ hi₀SL hir₀ hit₀
    let M : Matrix (Fin m) (Fin m) (ZMod p) := B⁻¹
    have hBM : B * M = 1 := Matrix.mul_nonsing_inv B hBdet
    have hMB : M * B = 1 := Matrix.nonsing_inv_mul B hBdet
    let SP : Finset (Fin m) := Finset.univ.filter (fun r => B i₀ r ≠ 0)
    -- Define `C i a b := ∑ r ∈ SP, ∑ t ∈ SP, M r a * M t b * HL i r t` for `i` in class of `i₀`!
    let C : Fin m → Fin m → Fin m → ZMod p := fun i a b =>
      ∑ r ∈ SP, ∑ t ∈ SP, M r a * M t b * HL i r t
    have hC_symm : ∀ i a b : Fin m, C i a b = C i b a := by
      intro i a b; dsimp [C]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro r _
      rw [hHL_symm]; ring
    -- Key contraction of `r ∈ SP` inside `C i a b`: extends to all `r` by `hHL_mixed`!
    have hC_eval : ∀ i a b : Fin m, i ∈ SL → PropSq B i₀ i →
        C i a b = if a ∈ SL then ∑ t ∈ SP, M t b * (∑ k ∈ SL, B k t * T5 Q i i i a k) else 0 := by
      intro i a b hiSL hpr_i
      dsimp [C]
      have hswap : (∑ r ∈ SP, ∑ t ∈ SP, M r a * M t b * HL i r t) =
          ∑ t ∈ SP, M t b * (∑ r ∈ SP, M r a * HL i r t) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      rw [hswap]
      have hinner_r : ∀ t ∈ SP, ∑ r ∈ SP, M r a * HL i r t =
          if a ∈ SL then ∑ k ∈ SL, B k t * T5 Q i i i a k else 0 := by
        intro t htSP
        have hit_ne : B i t ≠ 0 := mt (support_eq_of_propSq B hpr_i t).mp (Finset.mem_filter.mp htSP).2
        have hext : ∑ r ∈ SP, M r a * HL i r t = ∑ r : Fin m, M r a * HL i r t := by
          apply Finset.sum_subset (Finset.subset_univ SP)
          intro r _ hrNot
          have hir0 : B i r = 0 := by
            have h0 : B i₀ r = 0 := by simpa [SP] using hrNot
            exact (support_eq_of_propSq B hpr_i r).mpr h0
          rw [hHL_symm, hHL_mixed i t r hiSL hit_ne hir0, mul_zero]
        rw [hext]
        dsimp [HL]
        calc ∑ r : Fin m, M r a * ∑ j ∈ SL, ∑ k ∈ SL, B j r * B k t * T5 Q i i i j k
            = ∑ r : Fin m, ∑ j ∈ SL, ∑ k ∈ SL, (B j r * M r a) * (B k t * T5 Q i i i j k) := by
                apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ j ∈ SL, ∑ k ∈ SL, (∑ r : Fin m, B j r * M r a) * (B k t * T5 Q i i i j k) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
          _ = ∑ j ∈ SL, ∑ k ∈ SL, (if j = a then (1 : ZMod p) else 0) * (B k t * T5 Q i i i j k) := by
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                have hBM_ja : ∑ r : Fin m, B j r * M r a = if j = a then 1 else 0 := by
                  rw [← Matrix.mul_apply, hBM, Matrix.one_apply]
                rw [hBM_ja]
          _ = if a ∈ SL then ∑ k ∈ SL, B k t * T5 Q i i i a k else 0 := by
                by_cases ha : a ∈ SL
                · simp only [ha, ↓reduceIte]
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro j _ hja; simp [hja]
                  · intro hm; exact False.elim (hm ha)
                · simp only [ha, ↓reduceIte]
                  apply Finset.sum_eq_zero; intro j hj
                  have hja : j ≠ a := fun heq => ha (heq ▸ hj)
                  simp [hja]
      by_cases ha : a ∈ SL
      · simp only [ha, ↓reduceIte]
        apply Finset.sum_congr rfl; intro t ht; rw [hinner_r t ht]; simp [ha]
      · simp only [ha, ↓reduceIte]
        apply Finset.sum_eq_zero; intro t ht; rw [hinner_r t ht]; simp [ha]
    -- Every `C i a b = 0` for `i` in class of `i₀` and ALL `a, b`!
    have hC_zero_out : ∀ i a b : Fin m, i ∈ SL → PropSq B i₀ i → ¬ PropSq B i₀ a → C i a b = 0 := by
      intro i a b hiSL hpr_i hnot_a
      rw [hC_eval i a b hiSL hpr_i]
      split_ifs with haSL
      · apply Finset.sum_eq_zero; intro t htSP
        have hit_ne : B i t ≠ 0 := mt (support_eq_of_propSq B hpr_i t).mp (Finset.mem_filter.mp htSP).2
        have hnot_ia : ¬ PropSq B i a := fun h => hnot_a (propSq_trans B hpr_i h)
        have h0 := hinner_diff i a t hiSL haSL hnot_ia hit_ne
        have hcomm : ∑ k ∈ SL, B k t * T5 Q i i i a k = ∑ k ∈ SL, T5 Q i i i a k * B k t := by
          apply Finset.sum_congr rfl; intro k _; ring
        rw [hcomm, h0, mul_zero]
      · rfl
    have hC_antisymm : ∀ i a b : Fin m, i ∈ SL → PropSq B i₀ i → PropSq B i₀ a →
        ∀ c : ZMod p, c ≠ 0 → (∀ r, sqRow B a r = c * sqRow B i r) →
        C i a b + c * C a i b = 0 := by
      intro i a b hiSL hpr_i hpr_a c hc_ne hc_eq
      have haSL : a ∈ SL := by
        rw [hSL_mem]; rcases (hSL_mem i).mp hiSL with ⟨α, β, hab⟩
        exact ⟨c * α, c * β, fun r => by rw [hc_eq r, hab r]; ring⟩
      rw [hC_eval i a b hiSL hpr_i, hC_eval a i b haSL hpr_a]
      simp only [haSL, hiSL, ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro t _
      have hinner : M t b * (∑ k ∈ SL, B k t * T5 Q i i i a k) +
          c * (M t b * (∑ k ∈ SL, B k t * T5 Q a a a i k)) =
          M t b * ∑ k ∈ SL, B k t * (T5 Q i i i a k + c * T5 Q a a a i k) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hinner]
      have h0 : ∑ k ∈ SL, B k t * (T5 Q i i i a k + c * T5 Q a a a i k) = 0 :=
        Finset.sum_eq_zero (fun k _ => by
          rw [antisymm_in_propSq_class hp5 B hBdet Q hD2 hcap hc_ne hc_eq k, mul_zero])
      rw [h0, mul_zero]
    have hC_all_zero : ∀ a b : Fin m, C i₀ a b = 0 := by
      intro a b
      by_cases ha : PropSq B i₀ a
      · by_cases hb : PropSq B i₀ b
        · -- 6-step swap inside class of `i₀`!
          rcases ha with ⟨ca, hca_ne, hca_eq⟩
          rcases hb with ⟨cb, hcb_ne, hcb_eq⟩
          have haSL : a ∈ SL := by
            rw [hSL_mem]; rcases (hSL_mem i₀).mp hi₀SL with ⟨α, β, hab⟩
            exact ⟨ca * α, ca * β, fun r => by rw [hca_eq r, hab r]; ring⟩
          have hbSL : b ∈ SL := by
            rw [hSL_mem]; rcases (hSL_mem i₀).mp hi₀SL with ⟨α, β, hab⟩
            exact ⟨cb * α, cb * β, fun r => by rw [hcb_eq r, hab r]; ring⟩
          have hab_eq : ∀ r, sqRow B b r = (cb * ca⁻¹) * sqRow B a r := by
            intro r; rw [hcb_eq r, hca_eq r, mul_assoc, ← mul_assoc ca⁻¹, inv_mul_cancel₀ hca_ne, one_mul]
          have h1 := hC_antisymm i₀ a b hi₀SL (propSq_refl B i₀) ⟨ca, hca_ne, hca_eq⟩ ca hca_ne hca_eq
          have h2 := hC_antisymm i₀ b a hi₀SL (propSq_refl B i₀) ⟨cb, hcb_ne, hcb_eq⟩ cb hcb_ne hcb_eq
          have h3 := hC_antisymm a b i₀ haSL ⟨ca, hca_ne, hca_eq⟩ ⟨cb, hcb_ne, hcb_eq⟩
            (cb * ca⁻¹) (mul_ne_zero hcb_ne (inv_ne_zero hca_ne)) hab_eq
          rw [hC_symm i₀ b a] at h2
          rw [hC_symm a b i₀, hC_symm b a i₀] at h3
          have h3' := congrArg (ca * ·) h3
          rw [mul_zero, mul_add, ← mul_assoc,
            show ca * (cb * ca⁻¹) = cb * (ca * ca⁻¹) by ring, mul_inv_cancel₀ hca_ne, mul_one] at h3'
          have h2C : (2 : ZMod p) * C i₀ a b = 0 := by linear_combination h1 + h2 - h3'
          exact (mul_eq_zero.mp h2C).resolve_left h2ne
        · rw [hC_symm]; exact hC_zero_out i₀ b a hi₀SL (propSq_refl B i₀) hb
      · exact hC_zero_out i₀ a b hi₀SL (propSq_refl B i₀) ha
    -- Recover `HL i₀ r₀ t₀ = ∑ a, ∑ b, B a r₀ * B b t₀ * C i₀ a b = 0`!
    have hrec : HL i₀ r₀ t₀ = ∑ a : Fin m, ∑ b : Fin m, B a r₀ * B b t₀ * C i₀ a b := by
      symm
      calc ∑ a : Fin m, ∑ b : Fin m, B a r₀ * B b t₀ * C i₀ a b
          = ∑ a : Fin m, ∑ b : Fin m, ∑ r ∈ SP, ∑ t ∈ SP,
              (M r a * B a r₀) * (M t b * B b t₀) * HL i₀ r t := by
                apply Finset.sum_congr rfl; intro a _
                apply Finset.sum_congr rfl; intro b _
                dsimp [C]; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro t _; ring
        _ = ∑ a : Fin m, ∑ r ∈ SP, ∑ b : Fin m, ∑ t ∈ SP,
              (M r a * B a r₀) * (M t b * B b t₀) * HL i₀ r t := by
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ r ∈ SP, ∑ a : Fin m, ∑ t ∈ SP, ∑ b : Fin m,
              (M r a * B a r₀) * (M t b * B b t₀) * HL i₀ r t := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ r ∈ SP, ∑ t ∈ SP, ∑ a : Fin m, ∑ b : Fin m,
              (M r a * B a r₀) * (M t b * B b t₀) * HL i₀ r t := by
                apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
        _ = ∑ r ∈ SP, ∑ t ∈ SP, (if r = r₀ then (1 : ZMod p) else 0) *
              (if t = t₀ then (1 : ZMod p) else 0) * HL i₀ r t := by
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro t _
                have hr : ∑ a : Fin m, M r a * B a r₀ = if r = r₀ then 1 else 0 := by
                  rw [← Matrix.mul_apply, hMB, Matrix.one_apply]
                have ht : ∑ b : Fin m, M t b * B b t₀ = if t = t₀ then 1 else 0 := by
                  rw [← Matrix.mul_apply, hMB, Matrix.one_apply]
                rw [← hr, ← ht]
                have hfac : ∀ z : ZMod p,
                    ∑ a : Fin m, ∑ b : Fin m, M r a * B a r₀ * (M t b * B b t₀) * z =
                    (∑ a : Fin m, M r a * B a r₀) * (∑ b : Fin m, M t b * B b t₀) * z := by
                  intro z
                  rw [Finset.sum_mul, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro a _
                  rw [Finset.mul_sum, Finset.sum_mul]
                exact hfac (HL i₀ r t)
        _ = HL i₀ r₀ t₀ := by
                rw [Finset.sum_eq_single r₀]
                · rw [Finset.sum_eq_single t₀]
                  · simp
                  · intro t _ htt₀; simp [htt₀]
                  · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hit₀⟩))
                · intro r _ hrr₀; apply Finset.sum_eq_zero; intro t _; simp [hrr₀]
                · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hir₀⟩))
    -- Wait: let's just double-check the `sum_comm` order cleanly without risking swap!
    rw [hrec]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    rw [hC_all_zero a b, mul_zero]
  -- Combine Steps A and B: `HL i r t = 0` whenever `B i r ≠ 0` OR `B i t ≠ 0`!
  have hHL_active : ∀ i r t : Fin m, i ∈ SL → (B i r ≠ 0 ∨ B i t ≠ 0) → HL i r t = 0 := by
    intro i r t hiSL hact
    rcases hact with hir | hit
    · by_cases hit : B i t = 0
      · exact hHL_mixed i r t hiSL hir hit
      · exact hHL_both i r t hiSL hir hit
    · by_cases hir : B i r = 0
      · rw [hHL_symm]; exact hHL_mixed i t r hiSL hit hir
      · exact hHL_both i r t hiSL hir hit
  -- Step C: Polarized cubic identity `∑ i ∈ SL, sqRow B i w * (B i r * HL i t h + B i t * HL i r h + B i h * HL i r t) = 0`!
  have hpolar : ∀ w r t h : Fin m,
      ∑ i ∈ SL, sqRow B i w * (B i r * HL i t h + B i t * HL i r h + B i h * HL i r t) = 0 := by
    intro w r t h
    have hexpand : ∑ i ∈ SL, sqRow B i w * (B i r * HL i t h + B i t * HL i r h + B i h * HL i r t) =
        ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL,
          B i r * B j t * B k h *
            (sqRow B i w * T5 Q i i i j k + sqRow B j w * T5 Q j j j i k + sqRow B k w * T5 Q k k k i j) := by
      have h1 : ∑ i ∈ SL, sqRow B i w * (B i r * HL i t h) =
          ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B i w * T5 Q i i i j k) := by
        apply Finset.sum_congr rfl; intro i _; dsimp [HL]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      have h2 : ∑ i ∈ SL, sqRow B i w * (B i t * HL i r h) =
          ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B j w * T5 Q j j j i k) := by
        calc ∑ j ∈ SL, sqRow B j w * (B j t * HL j r h)
            = ∑ j ∈ SL, ∑ i ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B j w * T5 Q j j j i k) := by
                apply Finset.sum_congr rfl; intro j _; dsimp [HL]
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B j w * T5 Q j j j i k) :=
                Finset.sum_comm
      have h3 : ∑ i ∈ SL, sqRow B i w * (B i h * HL i r t) =
          ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B k w * T5 Q k k k i j) := by
        calc ∑ k ∈ SL, sqRow B k w * (B k h * HL k r t)
            = ∑ k ∈ SL, ∑ i ∈ SL, ∑ j ∈ SL, B i r * B j t * B k h * (sqRow B k w * T5 Q k k k i j) := by
                apply Finset.sum_congr rfl; intro k _; dsimp [HL]
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ i ∈ SL, ∑ k ∈ SL, ∑ j ∈ SL, B i r * B j t * B k h * (sqRow B k w * T5 Q k k k i j) :=
                Finset.sum_comm
          _ = ∑ i ∈ SL, ∑ j ∈ SL, ∑ k ∈ SL, B i r * B j t * B k h * (sqRow B k w * T5 Q k k k i j) := by
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      have hsplit : ∑ i ∈ SL, sqRow B i w * (B i r * HL i t h + B i t * HL i r h + B i h * HL i r t) =
          (∑ i ∈ SL, sqRow B i w * (B i r * HL i t h)) +
          (∑ i ∈ SL, sqRow B i w * (B i t * HL i r h)) +
          (∑ i ∈ SL, sqRow B i w * (B i h * HL i r t)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hexpand]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro k _
    by_cases hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · rcases hdist with ⟨hij, hik, hjk⟩
      have heq1 := eq1_triple B Q hD2 hcap hij hik hjk w
      dsimp [sqRow]
      have h0 : (B i w) ^ 2 * T5 Q i i i j k + (B j w) ^ 2 * T5 Q j j j i k +
          (B k w) ^ 2 * T5 Q k k k i j = 0 := by linear_combination heq1
      rw [h0, mul_zero]
    · have hnot : i = j ∨ i = k ∨ j = k := by
        by_contra h; push Not at h; exact hdist h
      have h1 : T5 Q i i i j k = 0 := T5_eq_zero_of_not_distinct hp5 B hBdet Q hD2 hcap i j k hnot
      have h2 : T5 Q j j j i k = 0 := T5_eq_zero_of_not_distinct hp5 B hBdet Q hD2 hcap j i k (by
        rcases hnot with rfl | rfl | rfl <;> simp)
      have h3 : T5 Q k k k i j = 0 := T5_eq_zero_of_not_distinct hp5 B hBdet Q hD2 hcap k i j (by
        rcases hnot with rfl | rfl | rfl <;> simp)
      rw [h1, h2, h3]; ring
  -- Step D: Conclude `HL i r t = 0` for ALL `i ∈ SL` and ALL `r, t`!
  have hHL_all_zero : ∀ i r t : Fin m, i ∈ SL → HL i r t = 0 := by
    intro i r t hiSL
    by_cases hact : B i r ≠ 0 ∨ B i t ≠ 0
    · exact hHL_active i r t hiSL hact
    · push Not at hact
      rcases hact with ⟨hir0, hit0⟩
      -- If any `j ∈ SL` outside class of `i` has `B j r = 0` or `B j t = 0`, ALL `k ∈ SL` vanish there!
      by_cases hex_r0 : ∃ j ∈ SL, ¬ PropSq B i j ∧ B j r = 0
      · rcases hex_r0 with ⟨j, hjSL, hnot_ij, hjr0⟩
        -- Since `L_i, L_j` are independent and span `L`, every `k ∈ SL` has `L_k ∈ span {L_i, L_j}`!
        have hall_r0 : ∀ k ∈ SL, B k r = 0 := by
          intro k hkSL
          rcases (hSL_mem i).mp hiSL with ⟨ai, bi, hi_eq⟩
          rcases (hSL_mem j).mp hjSL with ⟨aj, bj, hj_eq⟩
          rcases (hSL_mem k).mp hkSL with ⟨ak, bk, hk_eq⟩
          have hdet : ai * bj - bi * aj ≠ 0 := by
            intro h0
            by_cases hbi0 : bi = 0
            · have hai_ne : ai ≠ 0 := by
                intro h; rcases exists_entry_ne_zero_of_isUnit_det B hBdet i with ⟨r₀, hr₀⟩
                have := hi_eq r₀; rw [h, hbi0, zero_mul, zero_mul, add_zero] at this
                exact pow_ne_zero 2 hr₀ this
              have hbj0 : bj = 0 := (mul_eq_zero.mp (by linear_combination h0 + aj * hbi0)).resolve_left hai_ne
              have haj_ne : aj ≠ 0 := by
                intro h; rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
                have := hj_eq r₀; rw [h, hbj0, zero_mul, zero_mul, add_zero] at this
                exact pow_ne_zero 2 hr₀ this
              exact hnot_ij ⟨aj * ai⁻¹, mul_ne_zero haj_ne (inv_ne_zero hai_ne), fun r' => by
                rw [hj_eq r', hi_eq r', hbi0, hbj0]; simp only [zero_mul, add_zero]
                rw [← mul_assoc, show aj * ai⁻¹ * ai = aj * (ai⁻¹ * ai) by ring, inv_mul_cancel₀ hai_ne, mul_one]⟩
            · have hbj_ne : bj ≠ 0 := by
                intro hbj0; rw [hbj0, mul_zero, zero_sub, neg_eq_zero] at h0
                have haj0 : aj = 0 := (mul_eq_zero.mp h0).resolve_left hbi0
                rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
                have := hj_eq r₀; rw [haj0, hbj0, zero_mul, zero_mul, add_zero] at this
                exact pow_ne_zero 2 hr₀ this
              exact hnot_ij ⟨bj * bi⁻¹, mul_ne_zero hbj_ne (inv_ne_zero hbi0), fun r' => by
                rw [hj_eq r', hi_eq r']
                have haj_eq : aj = bj * bi⁻¹ * ai := by
                  have h1 : aj * bi = bj * ai := by linear_combination -h0
                  have h2 := congrArg (· * bi⁻¹) h1
                  rw [mul_assoc, mul_inv_cancel₀ hbi0, mul_one] at h2
                  rw [h2]; ring
                rw [haj_eq, mul_add, ← mul_assoc, ← mul_assoc,
                  show bj * bi⁻¹ * bi = bj * (bi⁻¹ * bi) by ring, inv_mul_cancel₀ hbi0, mul_one]⟩
          -- Now `sqRow B k r = 0` since `ai*sqRow u r + bi*sqRow v r = 0` and `aj*sqRow u r + bj*sqRow v r = 0`!
          have h1 := hi_eq r; have h2 := hj_eq r; have h3 := hk_eq r
          dsimp [sqRow] at h1 h2 h3
          rw [hir0, zero_pow (by omega)] at h1
          rw [hjr0, zero_pow (by omega)] at h2
          have hu0 : (B u r) ^ 2 = 0 := by
            have hdet_u : (ai * bj - bi * aj) * (B u r) ^ 2 = 0 := by linear_combination -bj * h1 + bi * h2
            exact (mul_eq_zero.mp hdet_u).resolve_left hdet
          have hv0 : (B v r) ^ 2 = 0 := by
            have hdet_v : (ai * bj - bi * aj) * (B v r) ^ 2 = 0 := by linear_combination aj * h1 - ai * h2
            exact (mul_eq_zero.mp hdet_v).resolve_left hdet
          rw [hu0, hv0, mul_zero, mul_zero, add_zero] at h3
          exact eq_zero_of_pow_eq_zero h3
        dsimp [HL]; apply Finset.sum_eq_zero; intro k hk; apply Finset.sum_eq_zero; intro l _
        rw [hall_r0 k hk, zero_mul, zero_mul]
      · by_cases hex_t0 : ∃ j ∈ SL, ¬ PropSq B i j ∧ B j t = 0
        · rcases hex_t0 with ⟨j, hjSL, hnot_ij, hjt0⟩
          have hall_t0 : ∀ k ∈ SL, B k t = 0 := by
            intro k hkSL
            rcases (hSL_mem i).mp hiSL with ⟨ai, bi, hi_eq⟩
            rcases (hSL_mem j).mp hjSL with ⟨aj, bj, hj_eq⟩
            rcases (hSL_mem k).mp hkSL with ⟨ak, bk, hk_eq⟩
            have hdet : ai * bj - bi * aj ≠ 0 := by
              intro h0
              by_cases hbi0 : bi = 0
              · have hai_ne : ai ≠ 0 := by
                  intro h; rcases exists_entry_ne_zero_of_isUnit_det B hBdet i with ⟨r₀, hr₀⟩
                  have := hi_eq r₀; rw [h, hbi0, zero_mul, zero_mul, add_zero] at this
                  exact pow_ne_zero 2 hr₀ this
                have hbj0 : bj = 0 := (mul_eq_zero.mp (by linear_combination h0 + aj * hbi0)).resolve_left hai_ne
                have haj_ne : aj ≠ 0 := by
                  intro h; rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
                  have := hj_eq r₀; rw [h, hbj0, zero_mul, zero_mul, add_zero] at this
                  exact pow_ne_zero 2 hr₀ this
                exact hnot_ij ⟨aj * ai⁻¹, mul_ne_zero haj_ne (inv_ne_zero hai_ne), fun r' => by
                  rw [hj_eq r', hi_eq r', hbi0, hbj0]; simp only [zero_mul, add_zero]
                  rw [← mul_assoc, show aj * ai⁻¹ * ai = aj * (ai⁻¹ * ai) by ring, inv_mul_cancel₀ hai_ne, mul_one]⟩
              · have hbj_ne : bj ≠ 0 := by
                  intro hbj0; rw [hbj0, mul_zero, zero_sub, neg_eq_zero] at h0
                  have haj0 : aj = 0 := (mul_eq_zero.mp h0).resolve_left hbi0
                  rcases exists_entry_ne_zero_of_isUnit_det B hBdet j with ⟨r₀, hr₀⟩
                  have := hj_eq r₀; rw [haj0, hbj0, zero_mul, zero_mul, add_zero] at this
                  exact pow_ne_zero 2 hr₀ this
                exact hnot_ij ⟨bj * bi⁻¹, mul_ne_zero hbj_ne (inv_ne_zero hbi0), fun r' => by
                  rw [hj_eq r', hi_eq r']
                  have haj_eq : aj = bj * bi⁻¹ * ai := by
                    have h1 : aj * bi = bj * ai := by linear_combination -h0
                    have h2 := congrArg (· * bi⁻¹) h1
                    rw [mul_assoc, mul_inv_cancel₀ hbi0, mul_one] at h2
                    rw [h2]; ring
                  rw [haj_eq, mul_add, ← mul_assoc, ← mul_assoc,
                    show bj * bi⁻¹ * bi = bj * (bi⁻¹ * bi) by ring, inv_mul_cancel₀ hbi0, mul_one]⟩
            have h1 := hi_eq t; have h2 := hj_eq t; have h3 := hk_eq t
            dsimp [sqRow] at h1 h2 h3
            rw [hit0, zero_pow (by omega)] at h1
            rw [hjt0, zero_pow (by omega)] at h2
            have hu0 : (B u t) ^ 2 = 0 := by
              have hdet_u : (ai * bj - bi * aj) * (B u t) ^ 2 = 0 := by linear_combination -bj * h1 + bi * h2
              exact (mul_eq_zero.mp hdet_u).resolve_left hdet
            have hv0 : (B v t) ^ 2 = 0 := by
              have hdet_v : (ai * bj - bi * aj) * (B v t) ^ 2 = 0 := by linear_combination aj * h1 - ai * h2
              exact (mul_eq_zero.mp hdet_v).resolve_left hdet
            rw [hu0, hv0, mul_zero, mul_zero, add_zero] at h3
            exact eq_zero_of_pow_eq_zero h3
          dsimp [HL]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro l hl
          rw [hall_t0 l hl, mul_zero, zero_mul]
        · push Not at hex_r0 hex_t0
          -- Every `j ∈ SL` outside class of `i` has BOTH `B j r ≠ 0` AND `B j t ≠ 0`!
          rcases exists_entry_ne_zero_of_isUnit_det B hBdet i with ⟨w, hw⟩
          let depP : Fin m → ZMod p := fun j =>
            if j ∈ SL ∧ PropSq B i j then sqRow B j w * HL j r t else 0
          have hdepP0 : ∀ h : Fin m, ∑ j : Fin m, depP j * B j h = 0 := by
            intro h
            have hpol := hpolar w r t h
            have hsum_eq : ∑ j : Fin m, depP j * B j h =
                ∑ j ∈ SL, sqRow B j w * (B j r * HL j t h + B j t * HL j r h + B j h * HL j r t) := by
              rw [← Finset.sum_subset (Finset.subset_univ SL)]
              · apply Finset.sum_congr rfl; intro j hjSL
                by_cases hpr : PropSq B i j
                · have hjr : B j r = 0 := (support_eq_of_propSq B hpr r).mpr hir0
                  have hjt : B j t = 0 := (support_eq_of_propSq B hpr t).mpr hit0
                  simp only [depP, hjSL, hpr, and_self, ↓reduceIte, hjr, hjt, zero_mul, zero_add]
                  ring
                · have hjr_ne : B j r ≠ 0 := hex_r0 j hjSL hpr
                  have hjt_ne : B j t ≠ 0 := hex_t0 j hjSL hpr
                  have h1 : HL j t h = 0 := hHL_active j t h hjSL (Or.inl hjt_ne)
                  have h2 : HL j r h = 0 := hHL_active j r h hjSL (Or.inl hjr_ne)
                  have h3 : HL j r t = 0 := hHL_active j r t hjSL (Or.inl hjr_ne)
                  simp [depP, hjSL, hpr, h1, h2, h3]
              · intro j _ hjNot; simp [depP, hjNot]
            rw [hsum_eq]; exact hpol
          have hi0 := coeff_eq_zero_of_row_comb_eq_zero B hBdet depP hdepP0 i
          simp only [depP, hiSL, propSq_refl B i, and_self, ↓reduceIte] at hi0
          exact (mul_eq_zero.mp hi0).resolve_left (pow_ne_zero 2 hw)
  -- Step E: Recover `T5 Q i i i j k = 0` from `HL i r t = 0` via `M = B⁻¹`!
  intro i j k hiSL hjSL hkSL
  let M : Matrix (Fin m) (Fin m) (ZMod p) := B⁻¹
  have hBM : B * M = 1 := Matrix.mul_nonsing_inv B hBdet
  have h0 : ∑ r : Fin m, ∑ t : Fin m, M r j * M t k * HL i r t = 0 :=
    Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun t _ => by
      rw [hHL_all_zero i r t ((hSL_mem i).mpr hiSL), mul_zero]))
  have hcalc : ∑ r : Fin m, ∑ t : Fin m, M r j * M t k * HL i r t = T5 Q i i i j k := by
    dsimp [HL]
    calc ∑ r : Fin m, ∑ t : Fin m, M r j * M t k * ∑ a ∈ SL, ∑ b ∈ SL, B a r * B b t * T5 Q i i i a b
        = ∑ r : Fin m, ∑ t : Fin m, ∑ a ∈ SL, ∑ b ∈ SL,
            (B a r * M r j) * (B b t * M t k) * T5 Q i i i a b := by
              apply Finset.sum_congr rfl; intro r _
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      _ = ∑ r : Fin m, ∑ a ∈ SL, ∑ t : Fin m, ∑ b ∈ SL,
            (B a r * M r j) * (B b t * M t k) * T5 Q i i i a b := by
              apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
      _ = ∑ a ∈ SL, ∑ r : Fin m, ∑ b ∈ SL, ∑ t : Fin m,
            (B a r * M r j) * (B b t * M t k) * T5 Q i i i a b := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
      _ = ∑ a ∈ SL, ∑ b ∈ SL, ∑ r : Fin m, ∑ t : Fin m,
            (B a r * M r j) * (B b t * M t k) * T5 Q i i i a b := by
              apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a ∈ SL, ∑ b ∈ SL, (∑ r : Fin m, B a r * M r j) * (∑ t : Fin m, B b t * M t k) * T5 Q i i i a b := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a ∈ SL, ∑ b ∈ SL, (if a = j then (1 : ZMod p) else 0) *
            (if b = k then (1 : ZMod p) else 0) * T5 Q i i i a b := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              have ha : ∑ r : Fin m, B a r * M r j = if a = j then 1 else 0 := by
                rw [← Matrix.mul_apply, hBM, Matrix.one_apply]
              have hb : ∑ t : Fin m, B b t * M t k = if b = k then 1 else 0 := by
                rw [← Matrix.mul_apply, hBM, Matrix.one_apply]
              rw [ha, hb]
      _ = T5 Q i i i j k := by
              rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single k]
                · simp
                · intro b _ hbk; simp [hbk]
                · intro hm; exact False.elim (hm ((hSL_mem k).mpr hkSL))
              · intro a _ haj; apply Finset.sum_eq_zero; intro b _; simp [haj]
              · intro hm; exact False.elim (hm ((hSL_mem j).mpr hjSL))
  rw [← hcalc]; exact h0

/-- **Capped Degree-5 Exclusion Theorem (`g_3 ≥ 6`)**:
For every prime `p ≥ 5` and any `m : ℕ`, NO nonzero homogeneous degree-5 squarefree polynomial `Q`
can have every surviving monomial of max exponent equal to 3 (`(∃ i, 3 ≤ α i) ∧ (∀ i, α i ≤ 3)`). -/
lemma capped_deg5_impossible [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (Q : MvPolynomial (Fin m) (ZMod p)) (hQne : Q ≠ 0) (hQh : IsHomog 5 Q)
    (B : Matrix (Fin m) (Fin m) (ZMod p)) (hBdet : IsUnit B.det)
    (hD2 : ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0)
    (hcap : ∀ α ∈ Q.support, (∃ i : Fin m, 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ 3)) :
    False := by
  have h6ne : (6 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := by
      simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 3) (by omega) (by omega)
    have h6 : (6 : ZMod p) = (2 : ZMod p) * (3 : ZMod p) := by norm_num
    rw [h6]; exact mul_ne_zero h2 h3
  have h12ne : (12 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by omega) (by omega)
    have h12 : (12 : ZMod p) = (2 : ZMod p) * (6 : ZMod p) := by norm_num
    rw [h12]; exact mul_ne_zero h2 h6ne
  -- Every `T5 Q i i i j k = 0` for ALL `i, j, k`!
  have hT5_all : ∀ i j k : Fin m, T5 Q i i i j k = 0 := by
    intro i j k
    by_cases hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · rcases hdist with ⟨hij, hik, hjk⟩
      by_cases hpr_ij : PropSq B i j
      · by_cases hpr_ik : PropSq B i k
        · exact T5_eq_zero_within_class hp5 B hBdet Q hD2 hcap hpr_ij hpr_ik
        · exact T5_eq_zero_on_sqLine hp5 B hBdet Q hD2 hcap hpr_ik i j k
            ⟨1, 0, fun r => by simp⟩
            (by rcases hpr_ij with ⟨c, _, hc⟩; exact ⟨c, 0, fun r => by simp [hc r]⟩)
            ⟨0, 1, fun r => by simp⟩
      · by_cases hsp : InSqSpan B i j k
        · exact T5_eq_zero_on_sqLine hp5 B hBdet Q hD2 hcap hpr_ij i j k
            ⟨1, 0, fun r => by simp⟩ ⟨0, 1, fun r => by simp⟩ hsp
        · exact (eq1_inSqSpan_or_zero B hBdet Q hD2 hcap hij hik hjk hpr_ij hsp).1
    · have hnot : i = j ∨ i = k ∨ j = k := by by_contra h; push Not at h; exact hdist h
      exact T5_eq_zero_of_not_distinct hp5 B hBdet Q hD2 hcap i j k hnot
  -- Pick any `α ∈ Q.support` (`mdeg α = 5`, `∃ i, α i = 3`, `∀ x, α x ≤ 3`) → must be `32` or `311`!
  have hsupp_ne : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; exact hQne (MvPolynomial.support_eq_empty.mp he)
  rcases hsupp_ne with ⟨α, hα⟩
  have hdeg5 : mdeg α = 5 := hQh α hα
  rcases hcap α hα with ⟨⟨i, hi3⟩, hle3⟩
  have hi_eq3 : α i = 3 := Nat.le_antisymm (hle3 i) hi3
  have hrest_sum : ∑ x ∈ Finset.univ.erase i, α x = 2 := by
    have hsum : ∑ x : Fin m, α x = 5 := hdeg5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_eq3] at hsum
    omega
  -- Some `j ≠ i` has `α j ≥ 1`!
  have hex_j : ∃ j ∈ Finset.univ.erase i, 1 ≤ α j := by
    by_contra hall; push Not at hall
    have h0 : ∑ x ∈ Finset.univ.erase i, α x = 0 :=
      Finset.sum_eq_zero (fun x hx => by have := hall x hx; omega)
    omega
  rcases hex_j with ⟨j, hj_er, hj1⟩
  have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
  have hrest2 : α j + ∑ x ∈ (Finset.univ.erase i).erase j, α x = 2 := by
    rw [Finset.add_sum_erase _ _ hj_er]; exact hrest_sum
  by_cases hj2 : α j = 2
  · -- Shape `(3, 2)`!
    have hother0 : ∀ x ∈ (Finset.univ.erase i).erase j, α x = 0 := by
      have hsum0 : ∑ x ∈ (Finset.univ.erase i).erase j, α x = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum0)
    have hα_eq : α = Finsupp.single i (3 : ℕ) + Finsupp.single j (2 : ℕ) := by
      ext x
      by_cases hxi : x = i
      · subst x; simp [hi_eq3, Finsupp.single_eq_of_ne hji.symm]
      · by_cases hxj : x = j
        · subst x; simp [hj2, Finsupp.single_eq_of_ne hji]
        · have hx0 := hother0 x (Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩)
          simp [hx0, Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxj]
    have hT0 := hT5_all i j j
    rw [T5_32 Q hji.symm, ← hα_eq] at hT0
    exact mem_support_iff.mp hα ((mul_eq_zero.mp hT0).resolve_left h12ne)
  · -- Shape `(3, 1, 1)`!
    have hj_eq1 : α j = 1 := by omega
    have hsum1 : ∑ x ∈ (Finset.univ.erase i).erase j, α x = 1 := by omega
    have hex_k : ∃ k ∈ (Finset.univ.erase i).erase j, 1 ≤ α k := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ (Finset.univ.erase i).erase j, α x = 0 :=
        Finset.sum_eq_zero (fun x hx => by have := hall x hx; omega)
      omega
    rcases hex_k with ⟨k, hk_er, hk1⟩
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_er).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk_er)).1
    have hrest3 : α k + ∑ x ∈ ((Finset.univ.erase i).erase j).erase k, α x = 1 := by
      rw [Finset.add_sum_erase _ _ hk_er]; exact hsum1
    have hk_eq1 : α k = 1 := by omega
    have hother0 : ∀ x ∈ ((Finset.univ.erase i).erase j).erase k, α x = 0 := by
      have hsum0 : ∑ x ∈ ((Finset.univ.erase i).erase j).erase k, α x = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum0)
    have hα_eq : α = Finsupp.single i (3 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single k (1 : ℕ) := by
      ext x
      by_cases hxi : x = i
      · subst x; simp [hi_eq3, Finsupp.single_eq_of_ne hji.symm, Finsupp.single_eq_of_ne hki.symm]
      · by_cases hxj : x = j
        · subst x; simp [hj_eq1, Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hkj.symm]
        · by_cases hxk : x = k
          · subst x; simp [hk_eq1, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
          · have hx0 := hother0 x (Finset.mem_erase.mpr ⟨hxk, Finset.mem_erase.mpr ⟨hxj,
              Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩⟩)
            simp [hx0, Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxj, Finsupp.single_eq_of_ne hxk]
    have hT0 := hT5_all i j k
    rw [T5_311 Q hji.symm hki.symm hkj.symm, ← hα_eq] at hT0
    exact mem_support_iff.mp hα ((mul_eq_zero.mp hT0).resolve_left h6ne)

/-! ### Section 6: Upgraded Induction `7 * 2^k - 1` and Public Targets -/

/-- Upgraded Exponential Degree Lower Bound (Oli Cycle 05 Section 4):
For every prime `p ≥ 5` and every `k` with `k + 3 ≤ p - 1`, any nonzero reduced homogeneous
degree-`d` squarefree polynomial `Q` whose monomials all have max exponent exactly `k + 3`
satisfies `7 * 2 ^ k - 1 ≤ d`. -/
lemma exp_degree_lower_bound_7 {p : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    ∀ k : ℕ, k + 3 ≤ p - 1 →
    ∀ {m d : ℕ} (Q : MvPolynomial (Fin m) (ZMod p)),
      Q ≠ 0 →
      trunc p Q = Q →
      IsHomog d Q →
      (∃ B : Matrix (Fin m) (Fin m) (ZMod p), IsUnit B.det ∧ ∀ r : Fin m, dirDeriv B r (dirDeriv B r Q) = 0) →
      (∀ α ∈ Q.support, (∃ i : Fin m, k + 3 ≤ α i) ∧ (∀ i : Fin m, α i ≤ k + 3)) →
      7 * 2 ^ k - 1 ≤ d := by
  intro k
  induction k with
  | zero =>
    intro _ m d Q hQne _ hQh hB hcap
    rcases hB with ⟨B, hBdet, hD2⟩
    have hge5 : 5 ≤ d := base_case_a3 hp5 Q hQne hQh B hBdet hD2 (fun α hα => (hcap α hα).1)
    by_cases hd5 : d = 5
    · subst hd5
      exact False.elim (capped_deg5_impossible hp5 Q hQne hQh B hBdet hD2 hcap)
    · omega
  | succ k ih =>
    intro hk m d Q hQne hQt hQh hB hcap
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
        ((∃ t : Fin s, k + 3 ≤ β (g t)) ∧ (∀ t : Fin s, β (g t) ≤ k + 3)) := by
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
      have hexp_sub : (∃ t : Fin s, k + 3 ≤ β (g t)) ∧ (∀ t : Fin s, β (g t) ≤ k + 3) := by
        rcases hcap (β + oneS) hQmem with ⟨⟨i, hi⟩, hle⟩
        constructor
        · have hi_mem : i ∈ (β + oneS).support := by rw [Finsupp.mem_support_iff]; omega
          rw [hsupp_eq] at hi_mem
          let t : Fin s := e.symm ⟨i, hi_mem⟩
          have hgt : g t = i := by simp [g, t]
          refine ⟨t, ?_⟩; rw [hgt]
          simp only [Finsupp.add_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true hi_mem)] at hi; omega
        · intro t
          have ht_le := hle (g t)
          simp only [Finsupp.add_apply, honeS_apply, ite_eq_left_of_eq_true _ _ (eq_true (hg_mem t))] at ht_le
          omega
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
    have hU_cap : ∀ γ ∈ U.support, (∃ t : Fin s, k + 3 ≤ γ t) ∧ (∀ t : Fin s, γ t ≤ k + 3) := by
      intro γ hγ
      rcases (hU_full_props _ (hU_supp γ hγ)).2.2.2.2.2 with ⟨⟨t, ht⟩, hle⟩
      constructor
      · rw [Finsupp.mapDomain_apply_of_injective hg] at ht; exact ⟨t, ht⟩
      · intro t'; have ht' := hle t'; rwa [Finsupp.mapDomain_apply_of_injective hg] at ht'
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
    have hdeg_lt_s : d - s < s := by
      by_contra hnot
      have heq_ds : d - s = s := by omega
      have hd_eq : d = 2 * s := by omega
      have hUh_s : IsHomog s U := by rwa [heq_ds] at hU_homog
      have hQh_2s : IsHomog (2 * s) Q := by rwa [hd_eq] at hQh
      have hU_exp2 : ∀ γ ∈ U.support, ∃ t : Fin s, 2 ≤ γ t := fun γ hγ => by
        rcases (hU_cap γ hγ).1 with ⟨t, ht⟩; exact ⟨t, by omega⟩
      exact no_equality_at_support_reduction hp5 Q hQt hQh_2s B hBdet hD2 hα_max_ge
        S rfl g hg hg_mem U hU_ne hU_trunc hUh_s hU_full_ne hU_dirVec hU_exp2
    have hih := ih (by omega) U hU_ne hU_trunc hU_homog ⟨B', hB'det, hU_D2⟩ hU_cap
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow_succ : 7 * 2 ^ (k + 1) = 2 * (7 * 2 ^ k) := by ring
    omega

/-- Main Cycle 05 Full Theorem: For every prime `p ≥ 5`, every `n < 7 * 2 ^ (p - 4) - 1`,
and every invertible matrix `M ∈ GL_n(ZMod p)`, `trunc p (stdProd p n * rowProd M) ≠ 0`. -/
theorem trunc_leading_ne_zero_7exp {n : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (hn : n < 7 * 2 ^ (p - 4) - 1)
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
  have hsat : ∀ α ∈ Q.support, (∃ i : Fin n, p - 1 ≤ α i) ∧ (∀ i : Fin n, α i ≤ p - 1) := by
    intro α hα
    constructor
    · by_contra hall; push Not at hall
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
    · intro i
      have hlt : α i < p := by rw [← hQt] at hα; exact trunc_support_lt hα i
      omega
  have hbound := exp_degree_lower_bound_7 hp5 (p - 4) (by omega) Q hQne hQt hQh ⟨B, hBdet, hD2⟩
    (fun α hα => by
      rcases hsat α hα with ⟨⟨i, hi⟩, hle⟩
      exact ⟨⟨i, by omega⟩, fun j => by have := hle j; omega⟩)
  omega

end CappedDeg5Core

/-! ## Public Theorem -/

/-- Public theorem proving `AlonJaegerTarsiUniform.statement`: for every prime `p ≥ 5`,
every dimension `n` with `n + 2 ≤ 7 * 2 ^ (p - 4)`, and every invertible matrix
`M ∈ GL_n(ZMod p)`, both `twoBasisProd M ≠ 0` and `SatisfiesInhomAJT M` hold. -/
theorem result : statement := by
  intro p n hp hp5 hn M hM
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hlt : n < 7 * 2 ^ (p - 4) - 1 := by omega
  have htrunc := trunc_leading_ne_zero_7exp hp5 hlt M hM
  exact ⟨twoBasisProd_ne_zero_of_trunc_leading_ne_zero M htrunc,
         satisfiesInhomAJT_of_trunc_leading_ne_zero M htrunc⟩

end AlonJaegerTarsiUniform
