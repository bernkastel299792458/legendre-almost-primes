import S8.SmoothDyadic

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28
open private axis_scale from LegendreP2.Proofs.H28.FreqSpatialChecker
noncomputable section
set_option maxHeartbeats 0

def normalized (outer : Bool) (depth : ℕ) (u v c d L α τ δ t : ℝ) :=
  let a := if outer then d else 33/128
  let b := if outer then 33/128 else d
  let M := (2+log (4*(1-δ)/δ))/π
  let g (φ : ℝ) := oriented outer (normalizedAxis depth u v c t φ)
  τ*t*α*(sqrt (a*(33/128)*b)*M*g 0 1 (1/2) +
    b*sqrt a*(L*M+3/π*fourthMass)*g 0 (1/2) 1 +
    sqrt (a*b*L/(2*π))*sqrt 2*(3/π)*g (-1/2) (3/2) (3/2) +
    4*(2/π)^(1/4:ℝ)*sqrt a*b*fourthMass*((1/2+exp (-(t/2)))/(π*δ))^(1/4:ℝ)*g (1/8) (1/2) 1)

theorem normalize_grid (outer : Bool) (depth : ℕ) (u v c d L α τ δ t : ℝ) (cp : 0≤c) (dp : 0<δ) :
    2*α*(treeCoefficients outer d L (exp t/2) (exp (t/2)) (δ*exp (t/2))
      ((2+log (4*(1-δ)/δ))/π) L).bill
      (oriented outer (axisTotal (exp (u*t)) (c*exp (v*t)) depth)) *
      (τ*t)/(2*exp (t/2)) = normalized outer depth u v c d L α τ δ t := by
  let T (p q : ℝ) := oriented outer (axisTotal (exp (u*t)) (c*exp (v*t)) depth) p q
  let N (φ p q : ℝ) := oriented outer (normalizedAxis depth u v c t φ) p q
  have h (φ p q : ℝ) : T p q * exp (φ*t) / exp (t/2) = N φ p q := by
    cases dir : outer <;> simp only [T,N,oriented,dir,Bool.false_eq_true,ite_true,ite_false]
    all_goals apply axis_scale _ _ _ _ _ _ _ _ cp
  have h0 (p q : ℝ) : T p q / exp (t/2) = N 0 p q := by simpa using h 0 p q
  have hneg : 1/sqrt (exp t/2) = sqrt 2*exp ((-1/2)*t) := by
    rw [Real.sqrt_div (exp_nonneg _),← Real.exp_half,show (-1/2:ℝ)*t= -(t/2) by ring,Real.exp_neg]
    field_simp
  have e : exp t = exp (t/2)*exp (t/2) := by rw [←Real.exp_add]; congr 1;ring
  have arg : (exp t/2+exp (t/2))/(π*(δ*exp (t/2))) =
      ((1/2+exp (-(t/2)))/(π*δ))*exp (t/2) := by
    rw [e,Real.exp_neg]
    field_simp
    <;> ring
  have high : ((exp t/2+exp (t/2))/(π*(δ*exp (t/2))))^(1/4:ℝ) =
      ((1/2+exp (-(t/2)))/(π*δ))^(1/4:ℝ)*exp ((1/8)*t) := by
    rw [arg,Real.mul_rpow (by positivity) (exp_nonneg _),← Real.exp_mul]
    congr 2
    ring
  let a := if outer then d else (33/128:ℝ)
  let b := if outer then (33/128:ℝ) else d
  let M := (2+log (4*(1-δ)/δ))/π
  let A := sqrt (a*(33/128)*b)*M
  let B := b*sqrt a*(L*M+3/π*fourthMass)
  let C := sqrt (a*b*L/(2*π))
  let E := 4*(2/π)^(1/4:ℝ)*sqrt a*b*fourthMass
  let H := ((1/2+exp (-(t/2)))/(π*δ))^(1/4:ℝ)
  have co : treeCoefficients outer d L (exp t/2) (exp (t/2)) (δ*exp (t/2)) M L =
      coefficients a b (33/128) L (exp t/2) (exp (t/2)) (δ*exp (t/2)) M L := by cases outer <;> rfl
  rw [co]
  change 2*α*(A*T 1 (1/2) + (B+E*((exp t/2+exp (t/2))/(π*(δ*exp (t/2))))^(1/4:ℝ))*T (1/2) 1 +
      C/sqrt (exp t/2)*(3/π)*T (3/2) (3/2))*(τ*t)/(2*exp (t/2)) =
      τ*t*α*(A*N 0 1 (1/2) + B*N 0 (1/2) 1 + C*sqrt 2*(3/π)*N (-1/2) (3/2) (3/2) +
      E*H*N (1/8) (1/2) 1)
  rw [show C/sqrt (exp t/2) = C*(1/sqrt (exp t/2)) by ring,hneg,high,←h0,←h0,←h,←h]
  dsimp only [H]
  ring

#print axioms normalize_grid
end
end LegendreP2.Proofs.S8SmoothMoments
