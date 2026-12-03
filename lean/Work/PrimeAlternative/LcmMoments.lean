import PrimeAlternative.MovingMoments

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

def M (B L κ : ℝ) : FrequencyPower → ℝ
  | .flat => (κ/3+7/(6*B))*L
  | .invRoot => 2
  | .fourthRoot => (46/25)*exp (κ*L/4)

def Env (D S : Fin 4 → ℝ) (L : ℝ) : FrequencyEnvelope :=
  ⟨D 0*exp (S 0*L)+D 1*exp (S 1*L),D 2*L*exp ((S 2-1/2)*L),
   D 3*(185/184)*exp ((S 3+1/4)*L)⟩

def fee (B κ : ℝ) : Fin 4 → ℝ := ![κ/3+7/(6*B),κ/3+7/(6*B),2,37/(20*B)]

theorem moments {B L κ : ℝ} (bp : 0<B) (bl : B≤L) (kp : 0≤κ) (five : 5≤κ*L)
    {K : ℕ} (eq : K=⌈exp (κ*L)⌉₊) (p : FrequencyPower) :
    (∑ k∈Icc 1 K, gridTerm p K k)≤M B L κ p := by
  cases p
  · exact MovingGE.payable_moments bp bl kp eq .flat
  · exact MovingGE.payable_moments bp bl kp eq .invRoot
  · have kc : 0<K := eq ▸ Nat.ceil_pos.mpr (exp_pos _)
    have e : (100:ℝ)≤exp (κ*L) := (show (100:ℝ)<exp 5 by interval_cert 24 16).le.trans (exp_le_exp.mpr five)
    have ceil : (K:ℝ)<exp (κ*L)+1 := eq ▸ Nat.ceil_lt_add_one (exp_pos _).le
    apply (rayFourthMoment K kc).trans
    have c : (K:ℝ)≤(101/100)*exp (κ*L) := by linarith only [ceil,e]
    have rt := Real.rpow_le_rpow (Nat.cast_nonneg K) c (by norm_num : 0≤(1/4:ℝ))
    rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul] at rt
    have pad : (101/100:ℝ)^(1/4:ℝ)≤1003/1000 := (show (101/100:ℝ)^(1/4:ℝ)<1003/1000 by interval_cert 20 15).le
    have d := div_le_div_of_nonneg_left (by norm_num : 0≤(4:ℝ)) (by norm_num : 0<(3:ℝ)) pi_gt_three.le
    have h := mul_le_mul (show 1/2+4/π≤11/6 by linarith) (rt.trans (mul_le_mul_of_nonneg_right pad (exp_pos _).le)) (by positivity) (by norm_num)
    rw [show κ*L*(1/4)=κ*L/4 by ring] at h
    dsimp [M];linarith only [h,exp_pos (κ*L/4)]

theorem normalized (D Z : Fin 4 → ℝ) {B L κ : ℝ} (bp : 0<B) (bl : B≤L) (d0 : ∀i,0≤D i) :
    (Env D Z L).charge (M B L κ) ≤
      2*L*∑ i : Fin 4,D i*fee B κ i*exp ((Z i+MovingGE.shift κ i)*L) := by
  have f : exp ((Z 3+1/4)*L)*exp (κ*L/4) = exp ((Z 3+(1+κ)/4)*L) := by rw [←exp_add];congr 1;ring
  have h : 1≤L/B := (le_div_iff₀ bp).mpr (by simpa)
  have z := mul_le_mul_of_nonneg_right h (mul_nonneg (d0 3) (exp_pos ((Z 3+(1+κ)/4)*L)).le)
  rw [Fin.sum_univ_four]
  change 2*((D 0*exp (Z 0*L)+D 1*exp (Z 1*L))*((κ/3+7/(6*B))*L)
     +D 2*L*exp ((Z 2-1/2)*L)*2+D 3*(185/184)*exp ((Z 3+1/4)*L)*(46/25*exp (κ*L/4))) ≤
    2*L*(D 0*(κ/3+7/(6*B))*exp ((Z 0+0)*L)+D 1*(κ/3+7/(6*B))*exp ((Z 1+0)*L)+
       D 2*2*exp ((Z 2+(-1)/2)*L)+D 3*(37/(20*B))*exp ((Z 3+(1+κ)/4)*L))
  simp only [add_zero,neg_div,←sub_eq_add_neg]
  rw [show D 3*(185/184)*exp ((Z 3+1/4)*L)*(46/25*exp (κ*L/4)) =
    (37/20)*D 3*exp ((Z 3+(1+κ)/4)*L) by rw [←f];ring]
  linear_combination (37/10)*z

theorem endpoint (A D Z : Fin 4 → ℝ) (L H : ℝ) (hh : 0≤H) (small : H≤exp L/100)
    (dp : ∀i,0≤D i) (f : ∀i,A i=D i*exp (Z i*L)*(if i=2 then L else 1)) (k : ℕ) :
    (geEndpointBill A (exp L) H).rate k ≤ (Env D Z L).rate k := by
  have inv : A 2/sqrt (exp L) = D 2*L*exp ((Z 2-1/2)*L) := by
    rw [f,sqrt_eq_rpow,←Real.exp_mul,div_eq_mul_inv,←exp_neg]
    rw [show (Z 2-1/2)*L=Z 2*L+ -(L*(1/2)) by ring,exp_add]
    simp;ring
  have high : exp L+H ≤ (101/100)*exp L := by linarith
  have xh := Real.rpow_le_rpow (show 0≤exp L+H by positivity) high (by norm_num : 0≤(1/4:ℝ))
  rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul] at xh
  have pad : (101/100:ℝ)^(1/4:ℝ) ≤ 185/184 := (show (101/100:ℝ)^(1/4:ℝ)<185/184 by interval_cert 20 15).le
  have v := xh.trans (mul_le_mul_of_nonneg_right pad (exp_pos _).le)
  have grow : A 3*(exp L+H)^(1/4:ℝ) ≤ D 3*(185/184)*exp ((Z 3+1/4)*L) := by
    rw [f]
    have z := mul_le_mul_of_nonneg_left v (mul_nonneg (dp 3) (exp_pos (Z 3*L)).le)
    rw [add_mul,exp_add]
    simp;convert z using 1 <;> ring
  change A 0+A 1+(A 2/sqrt (exp L))*_+(A 3*(exp L+H)^(1/4:ℝ))*_ ≤ _
  rw [inv,f 0,f 1]
  have ff := mul_le_mul_of_nonneg_right grow (show 0≤FrequencyPower.fourthRoot.factor k from by dsimp [FrequencyPower.factor];positivity)
  norm_num [FrequencyEnvelope.rate,Env]
  simpa only [one_div] using ff

#print axioms moments
#print axioms normalized
#print axioms endpoint
end
end PrimeAlternative.MovingLcm

