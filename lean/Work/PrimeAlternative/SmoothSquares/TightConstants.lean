import PrimeAlternative.SmoothSquares.Constants
namespace PrimeAlternative.SmoothSquares
open Real
noncomputable section

theorem tight_tariff {D inv L : ℝ} {n : ℕ} (npos : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2) :
    let δ:ℝ:=19/100
    let h:ℝ:=2*n
    ((2+log (4*((1-δ)*h)/(δ*h)))/π ≤ 77/50) ∧
    (sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ 487/200) ∧
    (sqrt (2*D/π)*(3/π) ≤ inv) ∧
    (sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ 108/25*exp (L/8)) := by
  dsimp only
  have ratio : 4*((1-19/100:ℝ)*(2*n))/((19/100)*(2*n))=324/19 := by field_simp;ring
  rw [ratio]
  have flat : (2+log (324/19:ℝ))/π < 77/50 := by interval_cert 22 15
  have mid : sqrt (5/2:ℝ)*((2+log (324/19:ℝ))/π) < 487/200 := by interval_cert 22 15
  have invcap := (tariff_constants npos large xe nlog iv ds).2.2.1
  let c : ℝ := (101/100)/(π*(2*19/100))
  have cp : 0<c := by dsimp [c];positivity
  have sc : sqrt (20/sqrt 2:ℝ)*cusp (324/19:ℝ)*c^(1/4:ℝ) < 108/25 := by
    unfold c cusp
    interval_cert 25 16
  have fee0 : 0 ≤ sqrt (20/sqrt 2:ℝ)*cusp (324/19:ℝ) := by
    apply le_of_lt;unfold cusp;interval_cert 20 12
  have pre : (exp L+2*n)/(π*((19/100)*(2*n))) ≤ c*n := by
    rw [xe,div_le_iff₀ (by positivity)]
    have cancel : c*(π*(2*19/100))=101/100 := div_mul_cancel₀ _ (by positivity)
    have right : c*(n:ℝ)*(π*((19/100)*(2*n)))=(101/100)*(n:ℝ)^2 := by
      rw [←cancel];ring
    rw [right]
    nlinarith only [mul_le_mul_of_nonneg_right large npos.le]
  have powcap:=Real.rpow_le_rpow (by positivity) pre (by norm_num : 0≤(1/4:ℝ))
  have nv : (n:ℝ)^(1/4:ℝ)=exp (L/8) := by rw [←nlog,←Real.exp_mul];congr 1;ring
  rw [Real.mul_rpow cp.le npos.le,nv] at powcap
  refine ⟨flat.le,mid.le,invcap,(mul_le_mul_of_nonneg_left powcap fee0).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right sc.le (exp_pos _).le

#print axioms tight_tariff
end
end PrimeAlternative.SmoothSquares

