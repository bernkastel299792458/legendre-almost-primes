import PrimeAlternative.SmoothSquares.Grid
import PrimeAlternative.LcmAxis
import S8.SmoothSpatial

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset S8SmoothMoments
noncomputable section

def blend (F : ℝ→ℝ→ℝ) (X len L A ρ l s : ℝ) :=
  A*sqrt ρ*((2+log (4*l/s))/π)*F 1 (1/2) +
  A*ρ*sqrt (5/2)*((2+log (4*l/s))/π)*F (1/2) 1 +
  A*sqrt ρ*sqrt (2*L/π)*(3/π)/sqrt X*F (3/2) (3/2) +
  A*ρ*sqrt (20/sqrt 2)*cusp (4*l/s)*((X+len)/(π*s))^(1/4:ℝ)*F (1/2) 1

theorem box_blend {U V X len L A ρ h l s : ℝ} (u : 0<U) (v : 0<V) (sp : 0<s)
    (z : 0≤X+len) :
    boxCharge (geEndpointBill (rectCoeff true U V L A ρ h) X len) U V l s =
      blend (fun p q=>h*(V^p*U^q)) X len L A ρ l s := by
  have g:=quarter_geometry V U (X+len) s v u z sp
  rw [mul_comm V U] at g
  dsimp [blend,boxCharge,geEndpointBill,rectCoeff,coeff]
  simp only [sqrt_one,mul_one,Real.rpow_one] at *
  linear_combination (A*ρ*h*sqrt (20/sqrt 2)*cusp (4*l/s))*g

theorem grid_blend (I J : Finset ℕ) (T R X len L A ρ l s : ℝ) (H : ℕ→ℝ)
    (tp : 0<T) (rp : 0<R) (sp : 0<s) (z : 0≤X+len) :
    gridBill true T R X len L A ρ l s H I J =
      blend (lcmGridMonomial true T R H I J) X len L A ρ l s := by
  have per (i j : ℕ) := box_blend (U:=oddBoxTop T i) (V:=oddBoxTop R j) (L:=L) (A:=A) (ρ:=ρ) (h:=H j) (l:=l) (div_pos tp (by positivity)) (div_pos rp (by positivity)) sp z
  dsimp only [gridBill]
  simp_rw [per]
  simp only [blend,lcmGridMonomial,lcmMonomial,ite_true,sum_add_distrib,mul_sum]

#print axioms grid_blend
end
end PrimeAlternative.SmoothSquares

