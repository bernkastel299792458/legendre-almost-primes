import PrimeAlternative.SmoothSquares.Series

namespace PrimeAlternative.SmoothSquares
open Real LegendreP2.Skeleton
noncomputable section

theorem tariff_constants {D inv L : ℝ} {n : ℕ} (npos : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2) :
    let δ:ℝ:=19/100
    let h:ℝ:=2*n
    ((2+log (4*((1-δ)*h)/(δ*h)))/π ≤ 2) ∧
    (sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ 4) ∧
    (sqrt (2*D/π)*(3/π) ≤ inv) ∧
    (sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ 8*exp (L/8)) := by
  dsimp only
  have ratio : 4*((1-19/100:ℝ)*(2*n))/((19/100)*(2*n))=324/19 := by field_simp;ring
  rw [ratio]
  have flat : (2+log (324/19:ℝ))/π ≤ 2 := by apply le_of_lt;interval_cert 20 12
  have mid : sqrt (5/2:ℝ)*((2+log (324/19:ℝ))/π) ≤ 4 := by apply le_of_lt;interval_cert 20 12
  have rt : sqrt (2*D/π) ≤ inv := Real.sqrt_le_iff.mpr ⟨iv,(div_le_iff₀ pi_pos).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left pi_gt_three.le (sq_nonneg inv),ds])⟩
  have inverse : sqrt (2*D/π)*(3/π) ≤ inv := by
    apply le_trans _ rt
    exact mul_le_of_le_one_right (sqrt_nonneg _) ((div_le_one pi_pos).mpr pi_gt_three.le)
  have sc : sqrt (20/sqrt 2:ℝ)*cusp (324/19:ℝ) ≤ 8 := by apply le_of_lt;unfold cusp;interval_cert 20 12
  have shiftCap : ((exp L+2*n)/(π*((19/100)*(2*n))))^(1/4:ℝ) ≤ exp (L/8) := by
    have pre : (exp L+2*n)/(π*((19/100)*(2*n))) ≤ n := by
      rw [xe,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left pi_gt_three.le (sq_nonneg (n:ℝ)),
        mul_le_mul_of_nonneg_left large (Nat.cast_nonneg n)]
    have v:=Real.rpow_le_rpow (by positivity) pre (by norm_num : 0 ≤ (1/4:ℝ))
    apply v.trans_eq
    rw [←nlog,←Real.exp_mul];congr 1;ring
  exact ⟨flat,mid,inverse,mul_le_mul sc shiftCap (Real.rpow_nonneg (by positivity) _) (by norm_num)⟩

#print axioms tariff_constants
end
end PrimeAlternative.SmoothSquares


