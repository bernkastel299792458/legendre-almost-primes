import LegendreP2.Proofs.H27a.Euler
import LegendreP2.Proofs.G03.Gamma

/-! S8 direct root price. Sharpen the normalization with G03's harmonic
enclosure and the hybrid record at the first true logarithmic tag. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton

def eulerLoSharp (t : ℚ) : ℚ := max (112288/100000 / (100027/100000))
  (2*(1-endpointRate t/t^3)/(1781076/1000000))

theorem eulerLowerSharp (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    {t : ℚ} (ht : 7 ≤ t) {z : ℝ} (hz : 463181 ≤ z) (hl : (t:ℝ) ≤ Real.log z) :
    (eulerLoSharp t : ℝ) ≤ Real.log z * oddEuler z := by
  have h2 : 2 < z := by linarith
  have pos := mul_nonneg (Real.log_pos (by linarith : 1 < z)).le (Primes.V_pos z).le
  have d := (G03.dimension_iff ..).mp pe.dim 463181 z (by norm_num) hz hz
  have hh := rs.record.1
  unfold hybridC at hh
  rw [G08.oddEuler_eq_two_mul_V (by norm_num)] at hh
  unfold productNorm at d
  have fac := Real.exp_pos Real.eulerMascheroniConstant
  have de : Real.log 463181 * V 463181 < (100027/100000)*(Real.log z * V z) := by
    apply lt_of_mul_lt_mul_left (a := Real.exp Real.eulerMascheroniConstant) _ fac.le
    linarith only [d]
  have er := endpointRate_sound pe ht (by linarith : 0 < z) hl
  rw [G03.error_eq] at er
  have le0 := (Primes.productNorm_enclosure (by linarith : 1 < z) er).1
  have le1 := (Real.add_one_le_exp _).trans le0
  have γ := (Real.exp_le_exp.mpr G03.gamma_upper).trans (show
      Real.exp (577217/1000000:ℝ) ≤ 1781076/1000000 from by
    have ck : (Interval.expPoint 16 (577217/1000000)).hi ≤ (1781076/1000000) := by decide +kernel
    simpa using (Interval.expPoint_sound 16 (577217/1000000)).2.trans ((Rat.cast_le (K:=ℝ)).mpr ck))
  have g := mul_le_mul_of_nonneg_right γ pos
  unfold productNorm at le1
  rw [G08.oddEuler_eq_two_mul_V h2,eulerLoSharp,Rat.cast_max]
  apply max_le
  · push_cast
    nlinarith only [hh,de]
  · push_cast only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_pow] at le1 ⊢
    nlinarith only [le1,g]

end LegendreP2.Proofs.H27a
