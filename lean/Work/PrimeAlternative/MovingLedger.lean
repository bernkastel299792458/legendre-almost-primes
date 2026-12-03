import PrimeAlternative.MovingMoments

namespace PrimeAlternative.MovingGE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 LegendreP2.Interval
noncomputable section

def powerQ (t b rad κ : ℚ) (i : Fin 4) :=
  let p := (geP4 i:ℚ)/4
  let q := (geQ4 i:ℚ)/4
  t*b*p+t*rad*(p+q)+(![0,0,-1/2,(1+κ)/4] : Fin 4 → ℚ) i

def coefficientQ (B κ : ℚ) : Fin 4 → ℚ :=
  ![κ/3+7/(6*B),κ/3+7/(6*B),2,3/B]

def dQ (g α q : ℚ) (i : Fin 4) : ℚ :=
  α*q*geCoeffQ 1 i*geSpatialQ g i

def upperFee (B t b rad κ g α q : ℚ) (i : Fin 4) : ℚ :=
  t*dQ g α q i*coefficientQ B κ i*B^2*(expPoint 32 ((powerQ t b rad κ i-1/2)*B)).hi

def quote (B t b rad κ g α q : ℚ) : ℚ := ∑ i : Fin 4, upperFee B t b rad κ g α q i

theorem decays {B L m : ℝ} (bp : 0<B) (h : B≤L) (ok : 2≤(1/2-m)*B) :
    L^2*exp ((m-1/2)*L) ≤ B^2*exp ((m-1/2)*B) := by
  have pos : 0≤L-B := sub_nonneg.mpr h
  have sl : L/B ≤ exp (((1/2-m)/2)*(L-B)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ bp]
    nlinarith only [mul_le_mul_of_nonneg_right ok pos]
  have pw : (L/B)^2 ≤ exp ((1/2-m)*(L-B)) := by
    calc _ ≤ (exp (((1/2-m)/2)*(L-B)))^2 := pow_le_pow_left₀ (div_nonneg (bp.trans_le h).le bp.le) sl 2
         _ = _ := by rw [←exp_nat_mul];congr 1;push_cast;ring
  have z := mul_le_mul_of_nonneg_right pw (sq_nonneg B)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ bp.ne')] at z
  have z' := mul_le_mul_of_nonneg_right z (exp_pos ((m-1/2)*L)).le
  rw [mul_right_comm (exp _),←exp_add,show (1/2-m)*(L-B)+(m-1/2)*L=(m-1/2)*B by ring,mul_comm (exp _)] at z'
  exact z'

theorem cast_power (t b rad κ : ℚ) (i : Fin 4) :
    (powerQ t b rad κ i:ℝ) = S i t b rad+shift κ i := by
  fin_cases i <;> norm_num [powerQ,S,shift] <;> ring

theorem cast_coeff (B κ : ℚ) (i : Fin 4) :
    (coefficientQ B κ i:ℝ)=charges B κ i := by
  fin_cases i <;> norm_num [coefficientQ,charges]

theorem cast_dQ (g α q : ℚ) (i : Fin 4) :
    (dQ g α q i:ℝ)=(α:ℝ)*q*coeff i*(geSpatialQ g i:ℝ) := by
  fin_cases i <;> norm_num [dQ,coeff,geCoeffQ]

theorem rescale {B t b rad κ g α q price : ℚ} {L : ℝ}
    (bp : 0<B) (tp : 0<t) (h : (B:ℝ)≤L) (kp : 0≤κ)
    (positive : ∀ i, 0≤dQ g α q i)
    (all : ∀ i, 2≤(1/2-powerQ t b rad κ i)*B)
    (fee : quote B t b rad κ g α q ≤ price) :
    2*L*∑ i : Fin 4,(dQ g α q i:ℝ)*charges B κ i*exp ((S i t b rad+shift κ i)*L) ≤
      2*exp (L/2)/((t:ℝ)*L)*price := by
  have br : 0<(B:ℝ) := Rat.cast_pos.mpr bp
  have tr : 0<(t:ℝ) := Rat.cast_pos.mpr tp
  have lp := br.trans_le h
  have ck := (Rat.cast_le (K:=ℝ)).mpr fee
  unfold quote at ck
  push_cast only [Rat.cast_sum] at ck
  have per (i : Fin 4) : (t:ℝ)*(dQ g α q i:ℝ)*charges B κ i*L^2*
      exp (((powerQ t b rad κ i:ℝ)-1/2)*L) ≤ (upperFee B t b rad κ g α q i:ℝ) := by
    have a0 := (Rat.cast_nonneg (K:=ℝ)).mpr (positive i)
    have kk := (Rat.cast_nonneg (K:=ℝ)).mpr kp
    have c0 : 0≤charges B κ i := by fin_cases i <;> dsimp [charges] <;> positivity
    have a := (Rat.cast_le (K:=ℝ)).mpr (all i)
    push_cast at a
    have z := decays br h a
    have X := (expPoint_sound 32 ((powerQ t b rad κ i-1/2)*B)).2
    push_cast at X
    have z' := z.trans (mul_le_mul_of_nonneg_left X (sq_nonneg _))
    have d := mul_le_mul_of_nonneg_left z' (mul_nonneg (mul_nonneg tr.le a0) c0)
    unfold upperFee
    push_cast only [Rat.cast_mul,Rat.cast_pow]
    rw [cast_coeff]
    linarith only [d]
  have sum := (sum_le_sum (fun i _ => per i)).trans ck
  have scaled := mul_le_mul_of_nonneg_right sum (exp_pos (L/2)).le
  rw [sum_mul] at scaled
  simp_rw [mul_assoc (_*_*_*L^2),←exp_add,show ∀ x : ℝ,(x-1/2)*L+L/2=x*L from fun x => by ring,cast_power] at scaled
  have τ : (t:ℝ)*L ≠ 0 := (mul_pos tr lp).ne'
  rw [show 2*exp (L/2)/((t:ℝ)*L)*(price:ℝ)=(2*exp (L/2)*price)/((t:ℝ)*L) by ring,le_div_iff₀ (mul_pos tr lp)]
  have collect : (∑ i : Fin 4,(t:ℝ)*(dQ g α q i:ℝ)*charges B κ i*L^2*exp ((S i t b rad+shift κ i)*L)) =
      ((t:ℝ)*L^2)*∑ i : Fin 4,(dQ g α q i:ℝ)*charges B κ i*exp ((S i t b rad+shift κ i)*L) := by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [collect] at scaled
  nlinarith only [scaled]

#print axioms rescale
end
end PrimeAlternative.MovingGE

