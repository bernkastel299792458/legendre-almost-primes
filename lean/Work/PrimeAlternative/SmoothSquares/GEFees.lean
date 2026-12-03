import PrimeAlternative.SmoothSquares.GEProfile
import PrimeAlternative.SmoothSquares.TightConstants
namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6
noncomputable section

def geScales (inv ph : ℝ) : Fin 4→ℝ := ![1101/1000,487/200,inv,(108/25)*ph]

theorem local_fees {L D inv c : ℝ} {n : ℕ} (np : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2)
    (cp : 0<c) (i : Fin 4) :
    let h:ℝ:=2*n
    let δ:ℝ:=19/100
    let F:=geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i
    0 ≤ F ∧ F ≤ geScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i) := by
  let h:ℝ:=2*n
  let δ:ℝ:=19/100
  have hp : 0<h := by dsimp [h];positivity
  have dp : 0<δ := by norm_num [δ]
  have eq0 : 4*((1-δ)*h/c)/(δ*h/c)=4*((1-δ)*h)/(δ*h) := by field_simp
  have eq1 : (exp L/c+h/c)/(π*(δ*h/c))=(exp L+h)/(π*(δ*h)) := by field_simp <;> ring
  have ratio : 4*((1-δ)*h)/(δ*h)=324/19 := by dsimp [δ];field_simp <;> ring
  have sq0 : 0<exp L/c := div_pos (exp_pos _) cp
  have p : (exp L/c)^(-(1/2):ℝ)=(sqrt (exp L/c))⁻¹ := by rw [Real.rpow_neg sq0.le,Real.sqrt_eq_rpow]
  have cu : 0 ≤ cusp (324/19:ℝ) := ClosedCusp.coefficient_nonneg (by norm_num)
  have ff : 0 ≤ (2+log (324/19:ℝ))/π := by apply le_of_lt;interval_cert 16 10
  obtain ⟨cap,mid,ic,high⟩ := tight_tariff np large xe nlog iv ds
  change (2+log (4*((1-δ)*h)/(δ*h)))/π ≤ _ at cap
  change sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ _ at mid
  change sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ _ at high
  rw [ratio] at cap mid high
  change 0 ≤ geFees _ _ _ _ _ i ∧ _
  have a0 : sqrt (51/100:ℝ)*((2+log (324/19:ℝ))/π) ≤ 1101/1000 := by
    apply le_of_lt;interval_cert 24 16
  have low : 0 ≤ ((exp L+h)/(π*(δ*h)))^(1/4:ℝ) := Real.rpow_nonneg (by positivity) _
  have a2 := mul_le_mul_of_nonneg_right ic (inv_nonneg.mpr (sqrt_nonneg (exp L/c)))
  change (0 ≤ geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i) ∧
    geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i ≤ geScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i)
  fin_cases i <;> dsimp [geFees,geScales,entry,gePhase]
  · rw [eq0,ratio,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,a0⟩
  · rw [eq0,ratio,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,mid⟩
  · rw [show (-1/2:ℝ)=-(1/2) by ring,p,div_eq_mul_inv]
    exact ⟨by positivity,a2⟩
  · rw [eq0,eq1,ratio,Real.rpow_zero,mul_one]
    exact ⟨mul_nonneg (mul_nonneg (sqrt_nonneg _) cu) low,high⟩

#print axioms local_fees
end
end PrimeAlternative.SmoothSquares

