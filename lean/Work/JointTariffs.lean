import SmallBoxes

namespace ClosedCusp.SmallBoxes
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 Finset Real
noncomputable section

theorem joint_tariffs (b : FourierBox) (l s R S C F Z : ℝ) (hs : 0<s) (sr : 0<S) (rp : 0 ≤ R) (cp : 0 ≤ C)
    (hb : highFrequency b s ≤ R/S)
    (sf : Summable (fun k : ℕ => smoothPrice b (k+1) l s))
    (sz : Summable (fun k : ℕ => ((k:ℝ)+1)^(1/4:ℝ)*smoothPrice b (k+1) l s))
    (ordinary : (∑' k : ℕ,smoothPrice b (k+1) l s) ≤ 2)
    (station : stationary b l s ≤ C*S^(-(1/4):ℝ))
    (cf : (2:ℝ)^(1/2:ℝ)*(2*R/Real.pi)^(1/2:ℝ) ≤ F)
    (cz : C^(1/3:ℝ)*((7/3:ℝ)*R/Real.pi)^(2/3:ℝ) ≤ Z) :
    ((∑' k : ℕ,smoothPrice b (k+1) l s) ≤ F*S^(-(1/2):ℝ)) ∧
    stationary b l s ≤ Z*S^(-(3/4):ℝ) := by
  let m := ∑' k : ℕ,smoothPrice b (k+1) l s
  have top0 := high_sum b l s 0 hs (by norm_num) (by simpa using sf)
  have top1 := high_sum b l s (1/4) hs (by norm_num) sz
  have h0 : m ≤ (2*R/Real.pi)*S^(-(1:ℝ)) := by
    have pp := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb Real.pi_pos.le) (by norm_num : (0:ℝ)≤2)
    change m ≤ _
    have small : m ≤ highFrequency b s/Real.pi*2 := by norm_num [m] at top0 ⊢;exact top0
    apply (small.trans pp).trans_eq
    rw [Real.rpow_neg_one];ring
  have h1 : stationary b l s ≤ ((7/3:ℝ)*R/Real.pi)*S^(-(1:ℝ)) := by
    have pp := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb Real.pi_pos.le) (by norm_num : (0:ℝ)≤7/3)
    have small : stationary b l s ≤ highFrequency b s/Real.pi*(7/3) := by
      change (∑' k : ℕ,_) ≤ _
      simpa only [show (1+1/(1-1/4):ℝ)=7/3 by norm_num] using top1
    apply (small.trans pp).trans_eq
    rw [Real.rpow_neg_one];ring
  constructor
  · by_cases nm : 0 ≤ m
    · have x := interpolate m 2 (2*R/Real.pi) S 0 1 (1/2) nm (by norm_num) (by positivity)
        sr (by norm_num) (by norm_num) (by simpa using ordinary) h0
      norm_num only [show (1-1/2:ℝ)=1/2 by norm_num,zero_mul,zero_add,one_mul] at x
      exact x.trans (mul_le_mul_of_nonneg_right cf (Real.rpow_nonneg sr.le _))
    · exact (le_of_not_ge nm).trans (mul_nonneg (le_trans (by positivity) cf) (Real.rpow_nonneg sr.le _))
  · by_cases nm : 0 ≤ stationary b l s
    · have x := interpolate (stationary b l s) C ((7/3:ℝ)*R/Real.pi) S (1/4) 1 (2/3) nm cp (by positivity)
        sr (by norm_num) (by norm_num) station h1
      norm_num only [show (1-2/3:ℝ)=1/3 by norm_num,one_mul,show (1/4*(1/3)+2/3:ℝ)=3/4 by norm_num] at x
      exact x.trans (mul_le_mul_of_nonneg_right cz (Real.rpow_nonneg sr.le _))
    · exact (le_of_not_ge nm).trans (mul_nonneg (le_trans (by positivity) cz) (Real.rpow_nonneg sr.le _))

#print axioms joint_tariffs
end
end ClosedCusp.SmallBoxes
