import LegendreP2.Proofs.H28.FreqGeometry
import LegendreP2.Proofs.H28.DCNumbers

/-! Physical prime endpoints and dyadic depth on a bounded hard-window row. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem lcmPrimeDepth (Q : Finset ℕ) (ell lo hi : ℝ) (d : ℕ)
    (width : ell*(hi-lo) < (69/100)*(d:ℝ))
    (support : ∀ q ∈ Q, q.Prime ∧ Real.exp (ell*lo) ≤ q ∧ (q:ℝ) < Real.exp (ell*hi)) :
    Q.image (oddBin (Real.exp (ell*hi))) ⊆ range d := by
  have lg : (69/100:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have w := width.trans_le (mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg d))
  have h := Real.exp_lt_exp.mpr (show ell*hi < ell*lo+(d:ℝ)*Real.log 2 by linarith only [w])
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  exact dyadic_depth Q _ _ d h fun q hq =>
    ⟨(support q hq).1.pos,(support q hq).2.1,(support q hq).2.2.le⟩

theorem lcmAxisLog (z l : ℝ) (zp : 0≤z) (upper : 4+z≤l) :
    1+Real.log (2*Real.exp z+2) ≤ l := by
  have one := Real.one_le_exp zp
  have h := Real.log_le_log (by positivity : 0<2*Real.exp z+2)
    (show 2*Real.exp z+2 ≤ 4*Real.exp z by linarith only [one])
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
  linarith only [h,upper,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem lcmSquareAmplitude (r : BandRow) (n : ℕ) (b : OuterBlock)
    (valid : (r.kernel n).Valid) (lo : 0≤b.lo) (q : ℕ) (hq : q ∈ blockPrimes r n b) :
    |squareWeight r n 1 q| ≤ (oddAmplitude r b.lo:ℝ) := by
  obtain ⟨mem,left⟩ := mem_filter.mp hq
  have nn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
  simpa only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nn] using
    amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (Nat.mem_primesBelow.mp mem).2.pos lo left

#print axioms lcmPrimeDepth
#print axioms lcmAxisLog
end
end LegendreP2.Proofs.H28
