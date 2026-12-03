import PrimeAlternative.FrozenRay
import LegendreP2.Proofs.H28.FreqRayMoments

namespace PrimeAlternative.MovingGE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

def moments (B L κ : ℝ) : FrequencyPower → ℝ
  | .flat => (κ/3+7/(6*B))*L
  | .invRoot => 2
  | .fourthRoot => (9/4)*exp (κ*L/4)

theorem payable_moments {B L κ : ℝ} (bp : 0<B) (bl : B≤L) (kp : 0≤κ)
    {K : ℕ} (eq : K=⌈exp (κ*L)⌉₊) (p : FrequencyPower) :
    (∑ k∈Icc 1 K, gridTerm p K k) ≤ moments B L κ p := by
  have lp := bp.trans_le bl
  have e := one_le_exp_iff.mpr (mul_nonneg kp lp.le)
  have kpos : 0<K := eq ▸ Nat.ceil_pos.mpr (exp_pos _)
  have kn : 0<(K:ℝ) := by exact_mod_cast kpos
  have ceil : (K:ℝ) < exp (κ*L)+1 := eq ▸ Nat.ceil_lt_add_one (exp_pos _).le
  have c : (K:ℝ) ≤ 2*exp (κ*L) := by linarith
  have lK : log K ≤ κ*L+1 := by
    apply (log_le_log kn _).trans_eq (log_exp _)
    rw [exp_add]
    exact c.trans (by nlinarith only [mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (exp_pos (κ*L)).le])
  cases p
  · apply (rayFlatMoment K).trans
    change _ ≤ (κ/3+7/(6*B))*L
    have hlog : 0 ≤ log (K:ℝ) := log_nonneg (by exact_mod_cast kpos)
    have d := div_le_div_of_nonneg_left (show 0≤1+log (K:ℝ) by linarith) (by norm_num : 0<(3:ℝ)) pi_gt_three.le
    have h : 7/6 ≤ 7/(6*B)*L := by
      rw [show 7/(6*B)*L=(7*L)/(6*B) by ring,le_div_iff₀ (by positivity)]
      linarith only [bl]
    linarith only [d,lK,h]
  · apply (rayInverseMoment K kpos).trans
    dsimp [moments]
    have d := div_le_div_of_nonneg_left (by norm_num : 0≤(3:ℝ)) (by norm_num : 0<(3:ℝ)) pi_gt_three.le
    linarith
  · apply (rayFourthMoment K kpos).trans
    have d := div_le_div_of_nonneg_left (by norm_num : 0≤(4:ℝ)) (by norm_num : 0<(3:ℝ)) pi_gt_three.le
    have root := Real.rpow_le_rpow kn.le c (by norm_num : 0≤(1/4:ℝ))
    rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul] at root
    have two : (2:ℝ)^(1/4:ℝ) ≤ 6/5 := (show (2:ℝ)^(1/4:ℝ)<6/5 by interval_cert 18 12).le
    have h := mul_le_mul (show (1/2+(4:ℝ)/π)≤11/6 by linarith) (root.trans
      (mul_le_mul_of_nonneg_right two (exp_pos _).le)) (by positivity) (by norm_num)
    have ex : κ*L*(1/4)=κ*L/4 := by ring
    rw [ex] at h
    dsimp [moments]
    linarith only [h,exp_pos (κ*L/4)]

def S (i : Fin 4) (t b rad : ℝ) : ℝ :=
  t*b*((geP4 i:ℝ)/4)+t*rad*((geP4 i:ℝ)/4+(geQ4 i:ℝ)/4)
def shift (κ : ℝ) : Fin 4 → ℝ := ![0,0,-1/2,(1+κ)/4]
def coeff : Fin 4 → ℝ := ![72/100,2,1,4]
def charges (B κ : ℝ) : Fin 4 → ℝ := ![κ/3+7/(6*B),κ/3+7/(6*B),2,3/B]

def envelope (D S : Fin 4 → ℝ) (L : ℝ) : FrequencyEnvelope :=
  ⟨D 0*exp (S 0*L)+D 1*exp (S 1*L), D 2*L*exp ((S 2-1/2)*L),
   D 3*(4/3)*exp ((S 3+1/4)*L)⟩

theorem envelope_charge (D Z : Fin 4 → ℝ) {B L κ : ℝ}
    (bp : 0<B) (bl : B≤L) (d0 : ∀i,0≤D i) :
    (envelope D Z L).charge (moments B L κ) ≤
      2*L*∑ i : Fin 4,D i*charges B κ i*exp ((Z i+shift κ i)*L) := by
  have f : exp ((Z 3+1/4)*L)*exp (κ*L/4) = exp ((Z 3+(1+κ)/4)*L) := by
    rw [←exp_add];congr 1;ring
  have h : 1 ≤ L/B := (le_div_iff₀ bp).mpr (by simpa)
  have pos : 0 ≤ D 3*exp ((Z 3+(1+κ)/4)*L) := mul_nonneg (d0 _) (exp_pos _).le
  have z := mul_le_mul_of_nonneg_right h pos
  rw [Fin.sum_univ_four]
  change 2*((D 0*exp (Z 0*L)+D 1*exp (Z 1*L))*((κ/3+7/(6*B))*L)
     +D 2*L*exp ((Z 2-1/2)*L)*2+D 3*(4/3)*exp ((Z 3+1/4)*L)*(9/4*exp (κ*L/4))) ≤
    2*L*(D 0*(κ/3+7/(6*B))*exp ((Z 0+0)*L)+D 1*(κ/3+7/(6*B))*exp ((Z 1+0)*L)+
       D 2*2*exp ((Z 2+(-1)/2)*L)+D 3*(3/B)*exp ((Z 3+(1+κ)/4)*L))
  simp only [add_zero,neg_div,←sub_eq_add_neg]
  rw [show D 3*(4/3)*exp ((Z 3+1/4)*L)*(9/4*exp (κ*L/4)) =
      3*D 3*exp ((Z 3+(1+κ)/4)*L) by rw [←f];ring]
  linear_combination 6*z

#print axioms payable_moments
#print axioms envelope_charge
end
end PrimeAlternative.MovingGE

