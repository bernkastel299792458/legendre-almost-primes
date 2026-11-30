import LegendreP2.Primes.Product
import Mathlib.Analysis.Complex.ExponentialBounds

/-! F8 / P2. Absolute product bounds on the 7-log tier. -/
namespace LegendreP2.Primes

theorem absolute_from_log7 (ha : endpointBudget 7 (5/2)) {x : ℝ} (hx : Real.exp 7 ≤ x) :
    1-1/(2*(Real.log x)^2) ≤ productNorm x ∧ productNorm x ≤ 1+1/(2*(Real.log x)^2) := by
  let u := Real.log x
  have hx0 := (Real.exp_pos 7).trans_le hx
  have hu : 7 ≤ u := (Real.le_log_iff_exp_le hx0).mpr hx
  have hu0 : 0 < u := by linarith
  have hx1 : 1 < x := (Real.log_pos_iff hx0.le).mp hu0
  have env := productNorm_enclosure hx1 (ha x hx)
  have expU : Real.exp u = x := Real.exp_log hx0
  have series := Real.sum_le_exp_of_nonneg hu0.le 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  rw [expU] at series
  have p3 : 7*u^2 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]
  have p4 : 49*u^2 ≤ u^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hu0.le 3)]
  have p5 : 343*u^2 ≤ u^5 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hu0.le 4)]
  have tail : 1/(2*(x-1)) ≤ 1/(10*u^2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have err : (5/2:ℝ)/u^3 ≤ (5/14)/u^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have both : (5/2:ℝ)/u^3+1/(2*(x-1)) ≤ (23/50)/u^2 := by
    apply (add_le_add err tail).trans
    field_simp
    nlinarith [sq_pos_of_pos hu0]
  let b : ℝ := (23/50)/u^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : b ≤ 1/50 := by
    dsimp [b]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7) hu]
  have hp : 1 / (2*u^2) = (25/23) * b := by unfold b; ring
  change 1-1/(2*u^2) ≤ productNorm x ∧ productNorm x ≤ 1+1/(2*u^2)
  constructor
  · apply le_trans _ ((Real.one_sub_le_exp_neg _).trans env.1)
    apply sub_le_sub_left
    have hfrac : (5/14:ℝ)/u^2 ≤ (1/2)/u^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg u)
    exact (err.trans hfrac).trans_eq (by ring)
  · apply env.2.trans ((Real.exp_le_exp.mpr both).trans _)
    apply (Real.exp_bound_div_one_sub_of_interval hb (by linarith)).trans
    rw [hp, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hb (show 0 ≤ 1/50-b by linarith)]

theorem exp7_bound : Real.exp 7 ≤ 1100 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

end LegendreP2.Primes
