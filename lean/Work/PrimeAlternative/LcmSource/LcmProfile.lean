import LegendreP2.Proofs.H28.LcmNormData
import PrimeAlternative.LcmSource.RankinBoxes
import PrimeAlternative.LcmSource.DeepBox

/-! S7 and S5 F-SQ. Check one rational lcm norm for the actual
right-closed dyadic box. The degree zero selects the deep polynomial. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem rankPowerBill (d j : ℕ) (a : ℕ → ℚ) (H : ℚ) (dp : 0 < d)
    (test : (2:ℚ)^(j*d+j+1)*(rationalPrefix a j)^(2*d) ≤ H^(2*d)) :
    (2:ℝ)^j*((2:ℝ)^(j+1))^(1/(d:ℝ))*(rankPartial (fun i => (a i:ℝ)) j)^2 ≤ (H:ℝ)^2 := by
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have cast : (rationalPrefix a j:ℝ) = rankPartial (fun i => (a i:ℝ)) j := by
    simp [rankPartial,rationalPrefix]
  have root : (((2:ℝ)^(j+1))^(1/(d:ℝ)))^d = (2:ℝ)^(j+1) := by
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤2^(j+1)),one_div_mul_cancel dr.ne',Real.rpow_one]
  apply (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) dp.ne').mp
  rw [mul_pow,mul_pow,root,← pow_mul,← pow_mul,← pow_mul,← pow_add,← cast]
  simpa only [Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Nat.add_assoc] using
    (Rat.cast_le (K:=ℝ)).mpr test

theorem lcmNorm_sound (S T : Finset ℕ) (closed : divClosed S) (R : ℝ) (j : ℕ)
    (r : 1 < R) (size : ∀ n ∈ S, (n:ℝ) < R) (unit : ∀ n ∈ S, |selbergCoeff S n| ≤ 1)
    (v : LcmNorm) (rate : ℕ → ℕ → ℚ) (checked : v.check j rate)
    (top : R^2/2^j ≤ Real.exp v.logTop)
    (box : ∀ m ∈ T, m ∈ lcmSupport S ∧ R^2/2^j/2 < (m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j)
    (paid : 0 < v.degree → ∀ i ≤ j,
      (∑ a ∈ S.filter (fun a : ℕ => G28.oddBin R a = i),
        lcmColors a (fun p => (p:ℝ)^(-(1/(v.degree:ℝ))))*(selbergCoeff S a)^2) ≤
          G28.oddBoxTop R i*(rate v.degree i:ℝ)) :
    0 ≤ (v.height:ℝ) ∧ (∑ m ∈ T, (lcmCoeff S (selbergCoeff S) m)^2) ≤ (v.height:ℝ)^2*(R^2/2^j) := by
  obtain ⟨pos,test⟩ := checked
  refine ⟨by exact_mod_cast pos,?_⟩
  by_cases zero : v.degree=0
  · rw [if_pos zero] at test
    have cap : (deepWheelCap:ℝ)*deepPoly 8 (v.logTop:ℝ) ≤ (v.height:ℝ)^2 := by
      simpa only [deepWheelCap,deepPoly,rationalPoly,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
        Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr test
    exact (deepLcmBox S T closed R j _ r size unit (Nat.cast_nonneg _) top box).trans
      ((mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq (mul_comm ..))
  · rw [if_neg zero] at test
    have dp := Nat.pos_of_ne_zero zero
    exact rankinBoxEnergy S T closed (selbergCoeff S) R (1/(v.degree:ℝ)) j (by linarith) (by positivity)
      size (fun i => (rate v.degree i:ℝ)) _ (paid dp) (fun m hm => (box m hm).2.1)
      (rankPowerBill _ _ _ _ dp test)

#print axioms rankPowerBill
#print axioms lcmNorm_sound
end
end LegendreP2.Proofs.H28
