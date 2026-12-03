import S8.SmoothGrid
import LegendreP2.Proofs.H28.FreqSpatialChecker

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28 Finset
noncomputable section
set_option maxHeartbeats 0

def fourthMass : ℝ := 16/(3*π)

structure SpatialCoefficients where
  diagonal : ℝ
  linear : ℝ
  inverse : ℝ

def SpatialCoefficients.bill (c : SpatialCoefficients) (G : ℝ → ℝ → ℝ) :=
  c.diagonal*G 1 (1/2) + c.linear*G (1/2) 1 + c.inverse*G (3/2) (3/2)

def coefficients (a b η L X H s M P : ℝ) : SpatialCoefficients :=
  ⟨sqrt (a*η*b)*M,
   b*sqrt a*(P*M+3/π*fourthMass) +
     4*(2/π)^(1/4:ℝ)*sqrt a*b*fourthMass*((X+H)/(π*s))^(1/4:ℝ),
   sqrt (a*b*L/(2*π))/sqrt X*(3/π)⟩

theorem quarter_geometry (U V Z s : ℝ) (up : 0<U) (vp : 0<V) (zp : 0≤Z) (sp : 0<s) :
    U^(1/4:ℝ)*V^(3/4:ℝ)*Z^(1/4:ℝ)*(U*V/(π*s))^(1/4:ℝ) =
    U^(1/2:ℝ)*V*(Z/(π*s))^(1/4:ℝ) := by
  rw [Real.div_rpow (mul_nonneg up.le vp.le) (by positivity),Real.div_rpow zp (by positivity),
    Real.mul_rpow up.le vp.le]
  rw [show U^(1/2:ℝ)=U^(1/4:ℝ)*U^(1/4:ℝ) by rw [← Real.rpow_add up]; norm_num]
  have v : V^(3/4:ℝ)*V^(1/4:ℝ)=V := by rw [← Real.rpow_add vp]; norm_num
  conv_rhs => rw [← v]
  ring

theorem local_spatial (U V a b η L X H α l s P : ℝ)
    (up : 0<U) (vp : 0<V) (bp : 0≤b) (xp : 0<X) (hp : 0≤H) (ap : 0≤α) (sp : 0<s)
    (m0 : 0≤(2+log (4*l/s))/π)
    (cap : sqrt (poisson (12*(X+H)/(U^2*V)) (U*V/(π*s))) ≤ P) :
    (Rates.scale α (oddRates U V a b η L X H (U*V/(π*s)))).total U V l s ≤
    α*(coefficients a b η L X H s ((2+log (4*l/s))/π) P).bill (fun p q=>axisMonomial p q U V) := by
  let C := 12*(X+H)/(U^2*V)
  let T := U*V/(π*s)
  let M := (2+log (4*l/s))/π
  let F := b*sqrt a*sqrt U*V
  let E := 4*(2/π)^(1/4:ℝ)*sqrt a*b
  have cp : 0≤C := by dsimp [C]; positivity
  have tp : 0<T := by dsimp [T]; positivity
  have arg : 1≤2+T*C := by linarith only [mul_nonneg tp.le cp]
  have pp : 4≤poisson C T := by
    dsimp [poisson]
    linarith only [mul_nonneg (by positivity : 0≤3/π) (log_nonneg arg)]
  have sq : 2 ≤ sqrt (poisson C T) := by
    calc (2:ℝ) = sqrt 4 := by norm_num
         _ ≤ _ := Real.sqrt_le_sqrt pp
  have slope : logQuarter C T * T^(1/4:ℝ) ≤ 3/π := by
    unfold logQuarter
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos tp _).ne',div_le_iff₀ (by linarith : 0<sqrt (poisson C T))]
    calc (6:ℝ)/π = (3/π)*2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)
  have fourth' : T^(1/4:ℝ)/((1/4:ℝ)*(1-1/4))/π = T^(1/4:ℝ)*fourthMass := by
    unfold fourthMass
    ring
  have c0 := mul_le_mul_of_nonneg_left cap (show 0≤F*M by dsimp only [F,M]; positivity)
  have c1 := mul_le_mul_of_nonneg_left slope (show 0≤F*fourthMass by dsimp [F,fourthMass]; positivity)
  have geo := quarter_geometry U V (X+H) s up vp (by positivity) sp
  change U^_ * V^_ * (X+H)^_ * T^_ = _ at geo
  have hi := congrArg (fun v : ℝ => E*fourthMass*v) geo
  have inv : (U*V)^(3/2:ℝ)=U^(3/2:ℝ)*V^(3/2:ℝ) := Real.mul_rpow up.le vp.le
  unfold Rates.total
  change α*(sqrt (a*η*b)*U*sqrt V+F*sqrt (poisson C T))*M +
    α*(sqrt (a*b*L/(2*π))*(U*V)^(3/2:ℝ)/sqrt X)*(3/π) +
    α*(F*logQuarter C T + E*U^(1/4:ℝ)*V^(3/4:ℝ)*(X+H)^(1/4:ℝ))*
      (T^(1/4:ℝ)/((1/4:ℝ)*(1-1/4))/π) ≤ _
  rw [fourth', inv]
  rw [show (α*(sqrt (a*η*b)*U*sqrt V+F*sqrt (poisson C T))*M+
       α*(sqrt (a*b*L/(2*π))*(U^(3/2:ℝ)*V^(3/2:ℝ))/sqrt X)*(3/π)+
       α*(F*logQuarter C T+E*U^(1/4:ℝ)*V^(3/4:ℝ)*(X+H)^(1/4:ℝ))*(T^(1/4:ℝ)*fourthMass)) =
       α*((sqrt (a*η*b)*U*sqrt V+F*sqrt (poisson C T))*M+
       (sqrt (a*b*L/(2*π))*(U^(3/2:ℝ)*V^(3/2:ℝ))/sqrt X)*(3/π)+
       (F*logQuarter C T+E*U^(1/4:ℝ)*V^(3/4:ℝ)*(X+H)^(1/4:ℝ))*(T^(1/4:ℝ)*fourthMass)) by ring]
  apply mul_le_mul_of_nonneg_left _ ap
  dsimp only [coefficients,SpatialCoefficients.bill,axisMonomial]
  simp only [Real.rpow_one,← Real.sqrt_eq_rpow]
  change F*M*sqrt (poisson C T) ≤ F*M*P at c0
  dsimp only [F,E,M] at *
  simp only [← Real.sqrt_eq_rpow] at hi
  linear_combination c0 + c1 + hi

#print axioms quarter_geometry
#print axioms local_spatial
end
end LegendreP2.Proofs.S8SmoothMoments
