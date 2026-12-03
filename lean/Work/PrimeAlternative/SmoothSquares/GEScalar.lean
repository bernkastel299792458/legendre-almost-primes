import PrimeAlternative.SmoothSquares.GETransform
import PrimeAlternative.SmoothSquares.Cash
import PrimeAlternative.MovingGeometry

namespace PrimeAlternative.SmoothSquares.GE
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset LegendreP2.Interval
noncomputable section

def qPrice (inv : ℚ) : Fin 4→ℚ := ![1101/1000,487/200,inv,108/25]
def qPower (t b rad : ℚ) (i : Fin 4) :=
  t*b*((geP4 (entry i):ℚ)/4)+t*rad*(((geP4 (entry i):ℚ)/4)+((geQ4 (entry i):ℚ)/4))+qShift i
def fee (g A root inv : ℚ) (i : Fin 4) := A*root*qPrice inv i*geSpatialQ g (entry i)
def budget (B D t b rad g A root inv : ℚ) :=
  t*D*∑ i:Fin 4, fee g A root inv i*ceilingExp B D (qPower t b rad i)

theorem scalar {t b rad g A root inv : ℚ} {L : ℝ} (gp : 0<g) (ap : 0 ≤ A) (qp : 0 ≤ root) (ip : 0 ≤ inv) :
    pairedFee (geDataWeight g) (exp (((t:ℝ)*b)*L)) (exp (((t:ℝ)*rad)*L)) (exp L) A ((root:ℝ)^2) inv (exp (L/8))
        ≤  ∑ i:Fin 4, (fee g A root inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L) := by
  have ar := (Rat.cast_nonneg (K:=ℝ)).mpr ap
  have qr := (Rat.cast_nonneg (K:=ℝ)).mpr qp
  have ir := (Rat.cast_nonneg (K:=ℝ)).mpr ip
  unfold pairedFee
  rw [Real.sqrt_sq qr]
  apply sum_le_sum
  intro i _
  have factor:=geSpatialBound g gp (entry i)
  have cc : 0 ≤ geScales inv (exp (L/8)) i := by fin_cases i <;> dsimp [geScales] <;> positivity
  apply (mul_le_mul_of_nonneg_left factor (show 0  ≤  _ by positivity)).trans_eq
  let extra : Fin 4→ℝ:=![0,0,0,1/8]
  have split : geScales inv (exp (L/8)) i=(qPrice inv i:ℝ)*exp (extra i*L) := by
    fin_cases i <;> norm_num [geScales,qPrice,extra] <;> ring_nf
  have power : (qPower t b rad i:ℝ)=((t:ℝ)*b)*firstPower i+
      ((t:ℝ)*rad)*(firstPower i+secondPower i)+gePhase (entry i)+extra i := by
    fin_cases i <;> norm_num [qPower,firstPower,secondPower,qShift,entry,geP4,geQ4,gePhase,extra] <;> ring
  have arith : exp (((t:ℝ)*b)*L)^firstPower i*
      exp (((t:ℝ)*rad)*L)^(firstPower i+secondPower i)*(exp L)^gePhase (entry i)*
      exp (extra i*L)=exp ((qPower t b rad i:ℝ)*L) := by
    rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_mul,←exp_add,←exp_add,←exp_add,power]
    congr 1;ring
  rw [split,←arith]
  unfold fee
  push_cast only [Rat.cast_mul]
  ring

theorem pay {B D t b rad g A root inv price : ℚ} {L : ℝ} (tp : 0<t) (lp : 0<L)
    (bl : (B:ℝ)  ≤  L) (ld : L  ≤  (D:ℝ)) (zp : ∀ i,0  ≤  fee g A root inv i)
    (cash : budget B D t b rad g A root inv  ≤  (1-19/100)*price) :
    2*∑ i : Fin 4, (fee g A root inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)   ≤  
      (1-19/100:ℝ)*(2*exp (L/2))/((t:ℝ)*L)*price := by
  have tr := (Rat.cast_pos (K:=ℝ)).mpr tp
  have dp := lp.trans_le ld
  let Z:=fun i=>((fee g A root inv i:ℚ):ℝ)
  have z (i) : 0  ≤  Z i := Rat.cast_nonneg.mpr (zp i)
  have eq (s : ℝ) : exp (s*L)=exp ((s-1/2)*L)*exp (L/2) := by rw [←exp_add];congr 1;ring
  let xx:=fun i=>exp (((qPower t b rad i:ℝ)-1/2)*L)
  have reduced : (t:ℝ)*L*(∑ i:Fin 4,Z i*xx i)   ≤   (1-19/100:ℝ)*price := by
    have s := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (ceiling (s:=qPower t b rad i) bl ld) (z i))
    have h0 : 0   ≤   ∑ i:Fin 4,Z i*xx i := sum_nonneg (fun i _=>mul_nonneg (z _) (exp_pos _).le)
    have mul := mul_le_mul (mul_le_mul_of_nonneg_left ld tr.le) s h0 (mul_nonneg tr.le dp.le)
    apply mul.trans
    have money := (Rat.cast_le (K:=ℝ)).mpr cash
    simpa only [budget,Z,Rat.cast_mul,Rat.cast_sum,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using money
  have scale := mul_le_mul_of_nonneg_right reduced (show 0  ≤  2*exp (L/2) by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tr lp)).mpr
  have sumEq : (∑ i : Fin 4, (fee g A root inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)) =
      (∑ i : Fin 4,Z i*xx i)*exp (L/2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [Z,xx]
    rw [eq]
    ring
  rw [sumEq]
  linarith only [scale]


#print axioms scalar
#print axioms pay
end
end PrimeAlternative.SmoothSquares.GE
