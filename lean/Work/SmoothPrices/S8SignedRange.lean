import MovingCore

namespace ClosedCusp.SignedRange

/-- A common secant lower bound for an affine numerator at a positive varying denominator.
The slope is charged at the upper end. The constant is charged at the endpoint
chosen by its sign, including when the numerator changes sign on the prime range. -/
theorem ratio {x a u z l h : ℝ} (left : a ≤ x) (pos : 0 < l) (lz : l ≤ z) (zh : z ≤ h) :
    (x-a)/h + min (u/l) (u/h) ≤ (x-a+u)/z := by
  have zp := pos.trans_le lz
  have d := div_le_div_of_nonneg_left (sub_nonneg.mpr left) zp zh
  have c : min (u/l) (u/h) ≤ u/z := by
    by_cases hu : 0 ≤ u
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hu zp zh)
    · have neg := div_le_div_of_nonneg_left (show 0 ≤ -u by linarith) pos lz
      simp only [neg_div] at neg
      exact (min_le_left _ _).trans (neg_le_neg_iff.mp neg)
  rw [add_div]
  exact add_le_add d c

/-- Signed singleton price with two Gram rates. The mark starts at `a` in
normalized coordinates, so the entire width `log p/E-a` has nonnegative sign. -/
theorem affine {A B a E E0 N gl gu rho b c Z s : ℝ}
    (ep : 0 < E0) (range : E0 ≤ E) (lp : 0 < gl)
    (lower : gl*E ≤ N) (upper : N ≤ gu*E) (d : b ≤ c)
    (rz : 0 ≤ rho) (logpos : 0 ≤ Z) (start : a ≤ Z/E)
    (capA : A ≤ 1-rho+rho*(min ((a+(b-c)/E0)/gl) ((a+(b-c)/E0)/gu)-a/gu))
    (capB : B ≤ rho/gu)
    (coeff : 1-rho+rho*((Z+b-c)/N) ≤ s) : A+B*(Z/E) ≤ s := by
  have e := ep.trans_le range
  have n := (mul_pos lp e).trans_le lower
  have lg : gl ≤ N/E := (le_div_iff₀ e).mpr lower
  have hg : N/E ≤ gu := (div_le_iff₀ e).mpr upper
  have bound := ratio (u:=a+(b-c)/E0) start lp lg hg
  have neg := div_le_div_of_nonneg_left (sub_nonneg.mpr d) ep range
  have ev : (b-c)/E0 ≤ (b-c)/E := by
    calc
      _ = -((c-b)/E0) := by ring
      _ ≤ -((c-b)/E) := neg_le_neg neg
      _ = _ := by ring
  have rates : (Z/E-a+(a+(b-c)/E0))/(N/E) ≤ (Z+b-c)/N := by
    have major := div_le_div_of_nonneg_right (add_le_add_left ev (Z/E)) (div_pos n e).le
    calc
      _ = (Z/E+(b-c)/E0)/(N/E) := by ring
      _ ≤ (Z/E+(b-c)/E)/(N/E) := by simpa only [add_comm (Z/E)] using major
      _ = _ := by field_simp [n.ne',e.ne'] <;> ring
  have slope := mul_le_mul_of_nonneg_right capB (div_nonneg logpos e.le)
  have dim := mul_le_mul_of_nonneg_left (bound.trans rates) rz
  have regroup : rho*((Z/E-a)/gu) = (rho/gu)*(Z/E)-rho*(a/gu) := by ring
  rw [mul_add,regroup] at dim
  linarith only [slope,capA,dim,coeff]

#print axioms ratio
#print axioms affine
end ClosedCusp.SignedRange
