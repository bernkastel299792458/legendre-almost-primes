import LegendreP2.Inputs

/-! F8 / P3. Signed step functions pay one error at each endpoint and
a height difference at each interior boundary (L0b §2A). -/
namespace LegendreP2.Primes
open Finset

private theorem summationByParts (f w : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), w j * (f (j+1) - f j) =
      w n * f (n+1) - w 0 * f 0 +
        ∑ j ∈ range n, (w j - w (j+1)) * f (j+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => (w j - w (j+1))*f (j+1))]
    ring

theorem abel_steps (n : ℕ) (t w δ : ℕ → ℝ)
    (hδ : ∀ j ≤ n+1, |Hleft (t j) - Real.log (Real.log (t j)) - mertensConstant| ≤ δ j) :
    |∑ j ∈ range (n+1), w j * ((Hleft (t (j+1)) - Hleft (t j)) -
      (Real.log (Real.log (t (j+1))) - Real.log (Real.log (t j))))| ≤
    |w 0| * δ 0 + |w n| * δ (n+1) + ∑ j ∈ range n, |w (j+1)-w j| * δ (j+1) := by
  let f := fun j => Hleft (t j) - Real.log (Real.log (t j)) - mertensConstant
  have hr (j : ℕ) : (Hleft (t (j+1)) - Hleft (t j)) -
      (Real.log (Real.log (t (j+1))) - Real.log (Real.log (t j))) =
      f (j+1) - f j := by dsimp [f]; ring
  simp_rw [hr]
  rw [summationByParts]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hδ 0 (by omega)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hδ _ le_rfl) (abs_nonneg _))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hδ _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)

end LegendreP2.Primes
