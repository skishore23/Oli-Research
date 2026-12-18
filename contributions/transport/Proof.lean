import Scope
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite dual certificate for sorted matching. The potential is needed
only for the proof. The executable computes the two sorted clouds. -/
namespace CloudTransport

/-- Both orders of the arguments give the usual 1-Lipschitz condition. -/
def short (f : ℝ → ℝ) : Prop := ∀ u v, f u - f v ≤ |u - v|

private lemma flip {f : ℝ → ℝ} (hf : short f) : short (fun t => -f t) := by
  intro u v
  rw [abs_sub_comm]
  linarith [hf v u]

/-- Raise the potential to a line of slope -1 through the new right endpoint.
It stays fixed to the right, so every earlier tight pair stays tight. -/
private lemma extendLeft {f : ℝ → ℝ} (hf : short f) (a b : ℝ) (hab : a ≤ b) :
    ∃ g, short g ∧ g a - g b = |a - b| ∧
      ∀ u v, b ≤ v → f u - f v = |u - v| → g u - g v = |u - v| := by
  let g := fun t => max (f t) (f b + b - t)
  have hg : short g := by
    intro u v
    apply sub_le_iff_le_add.mpr
    apply max_le
    · have hv : f v ≤ g v := le_max_left _ _
      linarith [hf u v]
    · have hv : f b + b - v ≤ g v := le_max_right _ _
      linarith [neg_le_abs (u - v)]
  have fixed (v : ℝ) (hv : b ≤ v) : g v = f v := by
    have h := hf b v
    rw [abs_of_nonpos (sub_nonpos.mpr hv)] at h
    exact max_eq_left (by linarith)
  refine ⟨g, hg, le_antisymm (hg a b) ?_, ?_⟩
  · rw [fixed b le_rfl, abs_of_nonpos (sub_nonpos.mpr hab)]
    have ha : f b + b - a ≤ g a := le_max_right _ _
    linarith
  · intro u v hv huv
    apply le_antisymm (hg u v)
    rw [fixed v hv, ← huv]
    exact sub_le_sub (le_max_left _ _) le_rfl

/-- Sorted pairs share one common dual witness, even with ties. -/
theorem potential {ι : Type*} [LinearOrder ι] (x y : ι → ℝ)
    (hx : Monotone x) (hy : Monotone y) (s : Finset ι) :
    ∃ f, short f ∧ ∀ i ∈ s, f (x i) - f (y i) = |x i - y i| := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, fun u v => by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf, hs⟩ := ih
    rcases le_total (x a) (y a) with h | h
    · obtain ⟨g, hg, he, keep⟩ := extendLeft hf _ _ h
      refine ⟨g, hg, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact he
      · exact keep _ _ (hy (ha i hi).le) (hs i hi)
    · obtain ⟨g, hg, he, keep⟩ := extendLeft (flip hf) _ _ h
      refine ⟨fun t => -g t, flip hg, ?_⟩
      intro i hi
      rw [abs_sub_comm]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · linarith
      · have hrev : -f (y i) - -f (x i) = |y i - x i| := by
          rw [abs_sub_comm]
          linarith [hs i hi]
        linarith [keep (y i) (x i) (hx (ha i hi).le) hrev]

variable {n : ℕ} (x y : Fin (n+1) → ℚ)

/-- Weak duality uses both marginals and does not restrict the plan to a permutation. -/
lemma dualBound (p : Fin (n+1) → Fin (n+1) → ℝ) (hp : coupling p)
    (f : ℝ → ℝ) (hf : short f) :
    (1 / (n+1 : ℝ)) * ((∑ i, f (x i)) - ∑ j, f (y j)) ≤ cost x y p := by
  have row : ∑ i, ∑ j, p i j * f (x i) = (1 / (n+1 : ℝ)) * ∑ i, f (x i) := by
    simp_rw [← Finset.sum_mul, hp.2.1, Finset.mul_sum]
  have col : ∑ i, ∑ j, p i j * f (y j) = (1 / (n+1 : ℝ)) * ∑ j, f (y j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hp.2.2, Finset.mul_sum]
  rw [mul_sub, ← row, ← col, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hf _ _) (hp.1 i j)

private lemma castDistance :
    (distance x y : ℝ) = (1 / (n+1 : ℝ)) *
      ∑ i, |(x (Tuple.sort x i) : ℝ) - (y (Tuple.sort y i) : ℝ)| := by
  simp only [distance, Rat.cast_div, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  rw [one_div, div_eq_inv_mul]

theorem lower (p : Fin (n+1) → Fin (n+1) → ℝ) (hp : coupling p) :
    (distance x y : ℝ) ≤ cost x y p := by
  obtain ⟨f, hf, tight⟩ := potential
    (fun i => (x (Tuple.sort x i) : ℝ)) (fun i => (y (Tuple.sort y i) : ℝ))
    (fun _ _ hij => Rat.cast_le.mpr (Tuple.monotone_sort x hij))
    (fun _ _ hij => Rat.cast_le.mpr (Tuple.monotone_sort y hij)) Finset.univ
  rw [castDistance]
  have h : (∑ i, |(x (Tuple.sort x i) : ℝ) - (y (Tuple.sort y i) : ℝ)|) =
      (∑ i, f (x i)) - ∑ j, f (y j) := by
    rw [← Equiv.sum_comp (Tuple.sort x) (fun i => f (x i)),
      ← Equiv.sum_comp (Tuple.sort y) (fun j => f (y j)), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => (tight i hi).symm
  rw [h]
  exact dualBound x y p hp f hf

/-- Map each original index to the original destination of the same rank. -/
theorem attained : ∃ p, coupling p ∧ cost x y p = (distance x y : ℝ) := by
  let e := (Tuple.sort x).symm.trans (Tuple.sort y)
  let w := 1 / (n+1 : ℝ)
  let p := fun i j => if e i = j then w else 0
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold p w
    split <;> positivity
  · intro i
    simp [p, w]
  · intro j
    simp [p, ← e.eq_symm_apply, w]
  · rw [castDistance, Finset.mul_sum]
    unfold cost
    rw [← Equiv.sum_comp (Tuple.sort x) (fun i => ∑ j, p i j * |(x i : ℝ) - (y j : ℝ)|)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [p, e, w, ite_mul]

theorem permute (σ τ : Equiv.Perm (Fin (n+1))) :
    distance (x ∘ σ) (y ∘ τ) = distance x y := by
  unfold distance
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (fun a b : ℚ => |a - b|)
    (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := σ)) i)
    (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := y) (σ := τ)) i)

theorem result : CloudTransport.statement := by
  intro m u v
  exact ⟨⟨attained u v, by
    rintro _ ⟨p, hp, rfl⟩
    exact lower u v p hp⟩, permute u v⟩

end CloudTransport
