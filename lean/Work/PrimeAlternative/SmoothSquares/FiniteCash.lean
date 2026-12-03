import PrimeAlternative.SmoothSquares.FiniteEstimate
import PrimeAlternative.SmoothSquares.Cash
namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset MovingLcm LegendreP2.Interval
noncomputable section
def finiteUnit (p : Profile) (depth : ℕ) (A root ρ inv : ℚ) (i : Fin 4) :=
  A*qTag root ρ (77/50) (487/200) inv (108/25) i*finiteFactor p depth (entry i)
def finiteBudget (p : Profile) (depth : ℕ) (B D t b rad A root ρ inv : ℚ) :=
  t*D*∑ i : Fin 4,finiteUnit p depth A root ρ inv i*ceilingExp B D (qPower t b rad i)

theorem finite_pay (p : Profile) (depth : ℕ) {B D t b rad A root ρ inv price : ℚ} {L : ℝ} (tp : 0<t) (lp : 0<L)
    (bl : (B:ℝ) ≤ L) (ld : L ≤ (D:ℝ)) (zp : ∀ i,0 ≤ finiteUnit p depth A root ρ inv i)
    (cash : finiteBudget p depth B D t b rad A root ρ inv ≤ (1-19/100)*price) :
    2*∑ i : Fin 4, (finiteUnit p depth A root ρ inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)  ≤ 
      (1-19/100:ℝ)*(2*exp (L/2))/((t:ℝ)*L)*price := by
  have tr := (Rat.cast_pos (K:=ℝ)).mpr tp
  have dp := lp.trans_le ld
  let Z:=fun i=>((finiteUnit p depth A root ρ inv i:ℚ):ℝ)
  have z (i) : 0 ≤ Z i := Rat.cast_nonneg.mpr (zp i)
  have eq (s : ℝ) : exp (s*L)=exp ((s-1/2)*L)*exp (L/2) := by rw [←exp_add];congr 1;ring
  let xx:=fun i=>exp (((qPower t b rad i:ℝ)-1/2)*L)
  have reduced : (t:ℝ)*L*(∑ i:Fin 4,Z i*xx i)  ≤  (1-19/100:ℝ)*price := by
    have s := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (ceiling (s:=qPower t b rad i) bl ld) (z i))
    have h0 : 0  ≤  ∑ i:Fin 4,Z i*xx i := sum_nonneg (fun i _=>mul_nonneg (z _) (exp_pos _).le)
    have mul := mul_le_mul (mul_le_mul_of_nonneg_left ld tr.le) s h0 (mul_nonneg tr.le dp.le)
    apply mul.trans
    have money := (Rat.cast_le (K:=ℝ)).mpr cash
    simpa only [finiteBudget,Z,Rat.cast_mul,Rat.cast_sum,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using money
  have scale := mul_le_mul_of_nonneg_right reduced (show 0 ≤ 2*exp (L/2) by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tr lp)).mpr
  have sumEq : (∑ i : Fin 4, (finiteUnit p depth A root ρ inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)) =
      (∑ i : Fin 4,Z i*xx i)*exp (L/2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [Z,xx]
    rw [eq]
    ring
  rw [sumEq]
  linarith only [scale]

#print axioms finite_pay
end
end PrimeAlternative.SmoothSquares

