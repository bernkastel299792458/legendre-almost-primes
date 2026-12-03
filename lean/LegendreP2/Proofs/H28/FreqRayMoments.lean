import LegendreP2.Proofs.H28.FreqMoments
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform positive-order moments for the S5 ray. The Fejér term is
summed exactly and the Vaaler term uses integrals of decreasing powers. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

private theorem triangular (K : ℕ) :
    (∑ k ∈ Icc 1 K, (k:ℝ)) = (K:ℝ)*((K:ℝ)+1)/2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),ih]
    push_cast
    ring

private theorem fejerMass (K : ℕ) :
    (∑ k ∈ Icc 1 K, (1-(k:ℝ)/(K+1:ℝ))/(K+1:ℝ)) ≤ 1/2 := by
  rw [← sum_div,sum_sub_distrib,← sum_div,triangular]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  have pos : 0 < (K:ℝ)+1 := by positivity
  field_simp [pos.ne']
  nlinarith

theorem boundedPowerSum (K : ℕ) (hk : 1 ≤ K) (a : ℝ) (ha : a ≤ 0) (hne : a ≠ -1) :
    (∑ k ∈ Icc 1 K, (k:ℝ)^a) ≤ 1+((K:ℝ)^(a+1)-1)/(a+1) := by
  have pos : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have dec : AntitoneOn (fun x : ℝ => x^a) (Set.Icc (1:ℝ) K) := by
    intro x hx y _ xy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) xy ha
  have nonzero : (0:ℝ) ∉ Set.uIcc 1 (K:ℝ) := by
    rw [Set.uIcc_of_le pos]
    exact fun h => (zero_lt_one.not_ge h.1)
  rw [← sum_erase_add (Icc 1 K) _ (left_mem_Icc.mpr hk),Icc_erase_left,add_comm,
    Nat.cast_one,Real.one_rpow]
  apply add_le_add_right
  calc
    _ = ∑ i ∈ Ico 1 K, ((i+1 : ℕ) : ℝ)^a := by
      rw [← Ico_add_one_add_one_eq_Ioc]
      exact (sum_Ico_add' (fun j : ℕ => (j:ℝ)^a) 1 K 1).symm
    _ ≤ ∫ x in (1:ℝ)..(K:ℝ), x^a := by
      have d : AntitoneOn (fun x : ℝ => x^a) (Set.Icc ((1:ℕ):ℝ) (K:ℝ)) := by simpa using dec
      simpa using AntitoneOn.sum_le_integral_Ico hk d
    _ = _ := by rw [integral_rpow (Or.inr ⟨hne,nonzero⟩),Real.one_rpow]

private theorem rawMoment (p : FrequencyPower) (K : ℕ) (W H : ℝ)
    (maximal : ∀ k ∈ Icc 1 K, 0 ≤ p.factor k ∧ p.factor k ≤ W)
    (wp : 0 ≤ W) (harm : (∑ k ∈ Icc 1 K, p.factor k/k) ≤ H) :
    (∑ k ∈ Icc 1 K, gridTerm p K k) ≤ W/2+H/Real.pi := by
  have per (k : ℕ) (mem : k ∈ Icc 1 K) : gridTerm p K k ≤
      (p.factor k/k)/Real.pi+W*((1-(k:ℝ)/(K+1:ℝ))/(K+1:ℝ)) := by
    obtain ⟨low,high⟩ := mem_Icc.mp mem
    have kp : 0 < (k:ℝ) := by exact_mod_cast low
    have j : 0 < (K:ℝ)+1 := by positivity
    have z : (k:ℝ)/(K+1:ℝ) < 1 := (div_lt_one j).mpr (by exact_mod_cast (by omega : k < K+1))
    have crit := (G17.vaalerBound.1 _ ⟨div_pos kp j,z⟩).2
    have weight := maximal k mem
    unfold gridTerm
    rw [mul_add]
    apply add_le_add
    · calc
        _ ≤ p.factor k*(1/(Real.pi*k)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right crit (by positivity)) weight.1
        _ = _ := by ring
    · exact mul_le_mul_of_nonneg_right weight.2 (div_nonneg (sub_nonneg.mpr z.le) j.le)
  apply (sum_le_sum per).trans
  rw [sum_add_distrib,← sum_div,← mul_sum,add_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_left (fejerMass K) wp).trans_eq (by ring))
    (div_le_div_of_nonneg_right harm Real.pi_pos.le)

theorem rayFlatMoment (K : ℕ) : (∑ k ∈ Icc 1 K, gridTerm .flat K k) ≤
    1/2+(1+Real.log K)/Real.pi := by
  apply rawMoment .flat K 1 (1+Real.log K) (fun k _ => by norm_num [FrequencyPower.factor])
    (by norm_num)
  simpa only [FrequencyPower.factor,one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log K

theorem rayInverseMoment (K : ℕ) (hk : 1 ≤ K) : (∑ k ∈ Icc 1 K, gridTerm .invRoot K k) ≤
    1/2+3/Real.pi := by
  refine rawMoment .invRoot K 1 3 ?_ (by norm_num) ?_
  · intro k mem
    have kr : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp mem).1
    have root : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt kr
    change 0 ≤ 1/Real.sqrt k ∧ 1/Real.sqrt k ≤ 1
    exact ⟨by positivity, (one_div_le_one_div_of_le zero_lt_one root).trans_eq (by norm_num)⟩
  · have eq (k : ℕ) (mem : k ∈ Icc 1 K) : FrequencyPower.invRoot.factor k/(k:ℝ) = (k:ℝ)^(-3/2:ℝ) := by
      have kp : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp mem).1
      rw [FrequencyPower.factor,Real.sqrt_eq_rpow,show (-3/2:ℝ) = -(1/2)-1 by norm_num,
        Real.rpow_sub kp,Real.rpow_neg kp.le,Real.rpow_one,one_div]
    rw [sum_congr rfl eq]
    have h := boundedPowerSum K hk (-3/2) (by norm_num) (by norm_num)
    norm_num at h
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) K) (-1/2:ℝ)]

theorem rayFourthMoment (K : ℕ) (hk : 1 ≤ K) : (∑ k ∈ Icc 1 K, gridTerm .fourthRoot K k) ≤
    (1/2+4/Real.pi)*(K:ℝ)^(1/4:ℝ) := by
  have factor (k : ℕ) : FrequencyPower.fourthRoot.factor k = (k:ℝ)^(1/4:ℝ) := by
    rw [FrequencyPower.factor,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num
  have charge := rawMoment .fourthRoot K ((K:ℝ)^(1/4:ℝ)) (4*(K:ℝ)^(1/4:ℝ))
    (fun k mem => by rw [factor]; exact ⟨by positivity,Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (mem_Icc.mp mem).2) (by norm_num)⟩) (by positivity)
  apply (charge ?_).trans_eq (by ring)
  have eq (k : ℕ) (mem : k ∈ Icc 1 K) : FrequencyPower.fourthRoot.factor k/(k:ℝ) = (k:ℝ)^(-3/4:ℝ) := by
    have kp : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp mem).1
    rw [factor,show (-3/4:ℝ) = 1/4-1 by norm_num,Real.rpow_sub kp,Real.rpow_one]
  rw [sum_congr rfl eq]
  have h := boundedPowerSum K hk (-3/4) (by norm_num) (by norm_num)
  norm_num at h
  linarith

def rayMomentCap (x : ℝ) : FrequencyPower → ℝ
  | .flat => 1/2+(1+x)/Real.pi
  | .invRoot => 1/2+3/Real.pi
  | .fourthRoot => (1/2+4/Real.pi)*Real.exp (x/4)

theorem uniformRayMoment (x : ℝ) (xp : 0 ≤ x) (p : FrequencyPower) :
    let K := ⌊Real.exp x⌋₊
    (∑ k ∈ Icc 1 K, gridTerm p K k) ≤ rayMomentCap x p := by
  let K := ⌊Real.exp x⌋₊
  have hk : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_exp xp)
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  have le : (K:ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_nonneg _)
  cases p with
  | flat =>
    apply (rayFlatMoment K).trans
    have logBound := (Real.log_le_log pos le).trans_eq (Real.log_exp x)
    exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right logBound _) Real.pi_pos.le) _
  | invRoot => exact rayInverseMoment K hk
  | fourthRoot =>
    apply (rayFourthMoment K hk).trans
    have power := Real.rpow_le_rpow pos.le le (by norm_num : 0 ≤ (1/4:ℝ))
    rw [← Real.exp_mul,show x*(1/4) = x/4 by ring] at power
    exact mul_le_mul_of_nonneg_left power (by positivity)

#print axioms rayFlatMoment
#print axioms rayInverseMoment
#print axioms rayFourthMoment
#print axioms uniformRayMoment
end
end LegendreP2.Proofs.H28
