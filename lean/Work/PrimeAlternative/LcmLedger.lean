import PrimeAlternative.LcmMoments
import PrimeAlternative.LcmAxis
import PrimeAlternative.MovingLedger

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 LegendreP2.Interval
noncomputable section

def powerQ (t b rad κ : ℚ) (i : Fin 4) : ℚ :=
  t*b*((geQ4 i:ℚ)/4)+(2*t*rad)*((geP4 i:ℚ)/4)+(![0,0,-1/2,(1+κ)/4] : Fin 4 → ℚ) i
def freqQ (B κ : ℚ) : Fin 4 → ℚ := ![κ/3+7/(6*B),κ/3+7/(6*B),2,37/(20*B)]
def spatialQ (p : Profile) (A ρ u : ℚ) (i : Fin 4) :=
  A*(![1,8/5,1,19/5] : Fin 4 → ℚ) i*(![u,ρ,u,ρ] : Fin 4 → ℚ) i*factor p i
def single (p : Profile) (B t b rad κ A ρ u : ℚ) (i : Fin 4) :=
  t*spatialQ p A ρ u i*freqQ B κ i*B^2*(expPoint 32 ((powerQ t b rad κ i-1/2)*B)).hi
def quote (p : Profile) (B t b rad κ A ρ u : ℚ) := ∑ i : Fin 4,single p B t b rad κ A ρ u i

theorem decays {B L m : ℝ} (bp : 0<B) (h : B≤L) (ok : 6≤(1/2-m)*B) :
    (L/B)^4*L^2*exp ((m-1/2)*L) ≤ B^2*exp ((m-1/2)*B) := by
  have pos : 0≤L-B := sub_nonneg.mpr h
  have sl : L/B ≤ exp (((1/2-m)/6)*(L-B)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ bp]
    nlinarith only [mul_le_mul_of_nonneg_right ok pos]
  have pw : (L/B)^6 ≤ exp ((1/2-m)*(L-B)) := by
    calc _ ≤ (exp (((1/2-m)/6)*(L-B)))^6 := pow_le_pow_left₀ (div_nonneg (bp.trans_le h).le bp.le) sl 6
         _ = _ := by rw [←exp_nat_mul];congr 1;push_cast;ring
  have z := mul_le_mul_of_nonneg_right pw (sq_nonneg B)
  have eq : (L/B)^6*B^2 = (L/B)^4*L^2 := by field_simp <;> ring
  rw [eq] at z
  have m' := mul_le_mul_of_nonneg_right z (exp_pos ((m-1/2)*L)).le
  rw [mul_right_comm (exp _),←exp_add,show (1/2-m)*(L-B)+(m-1/2)*L=(m-1/2)*B by ring,mul_comm (exp _)] at m'
  exact m'

theorem cast_power (t b rad κ : ℚ) (i : Fin 4) : (powerQ t b rad κ i:ℝ) = slope t b rad i+MovingGE.shift κ i := by
  fin_cases i <;> norm_num [powerQ,slope,MovingGE.shift]
theorem cast_fee (B κ : ℚ) (i : Fin 4) : (freqQ B κ i:ℝ)=fee B κ i := by
  fin_cases i <;> norm_num [freqQ,fee]
theorem cast_spatial (p : Profile) (A ρ u : ℚ) (i : Fin 4) :
    (spatialQ p A ρ u i:ℝ)=spatial p A ρ u i := by
  fin_cases i <;> norm_num [spatialQ,spatial,sparse,scales]

theorem rescale (p : Profile) {B t b rad κ A ρ u price : ℚ} {L : ℝ}
    (bp : 0<B) (tp : 0<t) (h : (B:ℝ)≤L) (kp : 0≤κ)
    (positive : ∀ i, 0 ≤ spatialQ p A ρ u i)
    (all : ∀ i, 6≤(1/2-powerQ t b rad κ i)*B)
    (cash : quote p B t b rad κ A ρ u ≤ price) :
    2*L*∑ i : Fin 4,(L/(B:ℝ))^4*spatial p A ρ u i*fee B κ i*exp ((slope t b rad i+MovingGE.shift κ i)*L) ≤
      2*exp (L/2)/((t:ℝ)*L)*price := by
  have br := (Rat.cast_pos (K:=ℝ)).mpr bp
  have tr := (Rat.cast_pos (K:=ℝ)).mpr tp
  have lp := br.trans_le h
  have ck := (Rat.cast_le (K:=ℝ)).mpr cash
  unfold quote at ck
  push_cast only [Rat.cast_sum] at ck
  have per (i : Fin 4) : (t:ℝ)*spatial p A ρ u i*fee B κ i*(L/(B:ℝ))^4*L^2*
      exp (((powerQ t b rad κ i:ℝ)-1/2)*L) ≤ (single p B t b rad κ A ρ u i:ℝ) := by
    have a0 := (Rat.cast_nonneg (K:=ℝ)).mpr (positive i)
    rw [cast_spatial] at a0
    have kk := (Rat.cast_nonneg (K:=ℝ)).mpr kp
    have c0 : 0≤fee B κ i := by fin_cases i <;> dsimp [fee] <;> positivity
    have a := (Rat.cast_le (K:=ℝ)).mpr (all i)
    push_cast at a
    have z := decays br h a
    have X := (expPoint_sound 32 ((powerQ t b rad κ i-1/2)*B)).2
    push_cast at X
    have z' := z.trans (mul_le_mul_of_nonneg_left X (sq_nonneg _))
    have d := mul_le_mul_of_nonneg_left z' (mul_nonneg (mul_nonneg tr.le a0) c0)
    unfold single
    push_cast only [Rat.cast_mul,Rat.cast_pow]
    rw [cast_fee,cast_spatial]
    linarith only [d]
  have sum := (sum_le_sum (fun i _ => per i)).trans ck
  have scaled := mul_le_mul_of_nonneg_right sum (exp_pos (L/2)).le
  rw [sum_mul] at scaled
  simp_rw [mul_assoc (_*_*_*_*L^2),←exp_add,show ∀ x : ℝ,(x-1/2)*L+L/2=x*L from fun x => by ring,cast_power] at scaled
  rw [show 2*exp (L/2)/((t:ℝ)*L)*(price:ℝ)=(2*exp (L/2)*price)/((t:ℝ)*L) by ring,le_div_iff₀ (mul_pos tr lp)]
  have collect : (∑ i : Fin 4,(t:ℝ)*spatial p A ρ u i*fee B κ i*(L/(B:ℝ))^4*L^2*
      exp ((slope t b rad i+MovingGE.shift κ i)*L)) = ((t:ℝ)*L^2)*∑ i : Fin 4,
      (L/(B:ℝ))^4*spatial p A ρ u i*fee B κ i*exp ((slope t b rad i+MovingGE.shift κ i)*L) := by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [collect] at scaled
  nlinarith only [scaled]

#print axioms rescale
end
end PrimeAlternative.MovingLcm

