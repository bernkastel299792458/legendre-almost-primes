import LegendreP2.Inputs
import LegendreP2.Primes.CountFactorial

/-! F8/P1, blueprint §3. Transfer of the factorial bound on θ to π, using
the prime-counting Abel identity with both endpoints retained. -/
namespace LegendreP2.Primes

open Real MeasureTheory Set

private lemma thetaIntegral {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume a b := by
  apply intervalIntegrable_iff.mpr
  rw [Set.uIoc_of_le hb, ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Icc_subset_Icc_left ha)

private lemma logThreshold {x : ℝ} (hx : 65536 ≤ x) : 10 ≤ log x := by
  have h : log (65536 : ℝ) = 16 * log 2 := by
    rw [show (65536 : ℝ) = 2^16 by norm_num, log_pow]; norm_num
  have := log_le_log (by norm_num : (0:ℝ) < 65536) hx
  linarith only [this,h,log_two_gt_d9]

private lemma integral_cost {x : ℝ} (hx : 65536 ≤ x) :
    (∫ t in (65536:ℝ)..x, Chebyshev.theta t / (t * log t ^ 2)) ≤
    (7/50) * x / log x - (7/50) * 65536 / log 65536 := by
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun t ↦ (7/50) * t / log t)
    (g' := fun t ↦ (7/50) * (log t - 1) / log t ^ 2) hx
  · intro t ht
    have hp : 0 < t := by linarith [ht.1]
    have hn : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    fun_prop (disch := positivity)
  · intro t ht
    have hp : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    have hd := (((hasDerivAt_id t).const_mul (7/50:ℝ)).div (hasDerivAt_log hp) hl)
    have he : ((7/50:ℝ)*1*log t - (7/50)*t*t⁻¹) / log t ^ 2 =
        (7/50) * (log t-1) / log t ^ 2 := by field_simp
    rw [← he]
    exact hd.hasDerivWithinAt
  · exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Icc_subset_Icc_left (by norm_num))
  · intro t ht
    have hl := logThreshold ht.1.le
    have hp : 0 < t := by linarith [ht.1]
    have hlog : 0 < log t ^ 2 := by positivity
    calc
      _ ≤ ((28/25)*t) / (t * log t ^ 2) :=
        div_le_div_of_nonneg_right (thetaUpper ht.1.le) (by positivity)
      _ = (28/25) / log t ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hl]) hlog.le

/-- On the infinite ray only the finite anchor at 65536 is needed. -/
theorem countUpperRay
    (hAnchor : (Nat.primeCounting 65536 : ℝ) - Chebyshev.theta 65536 / log 65536 <
      (7/50) * 65536 / log 65536) {x : ℝ} (hx : 65536 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < (63/50) * x / log x := by
  have hAbel := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith : 2 ≤ x)
  have hBase := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by norm_num : (2:ℝ) ≤ 65536)
  norm_num1 at hBase
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (thetaIntegral (show (2:ℝ) ≤ 2 by norm_num) (show 2 ≤ (65536:ℝ) by norm_num))
    (thetaIntegral (by norm_num) hx)
  have hu := div_le_div_of_nonneg_right (thetaUpper hx) (log_nonneg (show 1 ≤ x by linarith))
  have he : (63/50:ℝ)*x / log x = (28/25)*x/log x + (7/50)*x/log x := by ring
  rw [he]
  linarith only [hAbel,hBase,hAdd,hu,integral_cost hx,hAnchor]

/-- Exact global P1 interface after supplying the two finite leaves. -/
theorem countUpper_of_finite
    (hSmall : ∀ x : ℝ, 1 < x → x < 65536 →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) < (63/50)*x/log x)
    (hAnchor : (Nat.primeCounting 65536 : ℝ) - Chebyshev.theta 65536 / log 65536 <
      (7/50)*65536 / log 65536) : countUpper := by
  intro x hx
  rcases lt_or_ge x 65536 with h | h
  · exact hSmall x hx h
  · exact countUpperRay hAnchor h

end LegendreP2.Primes
