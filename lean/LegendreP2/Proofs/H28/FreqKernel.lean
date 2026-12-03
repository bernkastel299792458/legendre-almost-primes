import LegendreP2.Skeleton.Oscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! S7 FOURIER_PROOF, frequency moments in F-SQ and F-ROS.
Enclose the Vaaler multiplier on a rational frequency bin by truncating
the Mittag-Leffler expansion. The omitted terms have one sign. Cancel
the first pole algebraically so bins can include the upper endpoint 1. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

private def term (z : ℝ) (n : ℕ) := 2*z/(((n:ℝ)+1)^2-z^2)

private theorem cotSum {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasSum (term z) (1/z - Real.pi*Real.cot (Real.pi*z)) := by
  have hn : (z:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨i, hi⟩
    have h : (i:ℝ) = z := by exact_mod_cast hi
    have l : (0:ℤ) < i := by exact_mod_cast (show (0:ℝ) < i by linarith)
    have r : i < (1:ℤ) := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
    omega
  have series := (summable_cotTerm hn).hasSum
  rw [← cot_series_rep' hn] at series
  apply Complex.hasSum_ofReal.mp
  convert series.neg using 1
  · funext n
    rw [cotTerm_identity hn n]
    simp only [term, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [show ((z:ℂ)+(n+1))*(z-(n+1)) = -(((n:ℂ)+1)^2-z^2) by ring]
    simp only [div_eq_mul_inv, inv_neg, mul_neg, neg_neg, one_mul]
  · push_cast
    ring

/-- Rational upper multiplier on a whole bin. Taking equal endpoints
handles individual small frequencies exactly up to the one-sided tail. -/
def kernelCap (a b : ℚ) (N : ℕ) : ℚ :=
  1 - 2*a^2/(1+b) - ∑ n ∈ range N, 2*a^2*(1-b)/(((n:ℚ)+2)^2-a^2)

theorem vaalerW_le_kernelCap {a b : ℚ} {z : ℝ} (N : ℕ)
    (h0 : 0 ≤ a) (ha : (a:ℝ) ≤ z) (hb : z ≤ (b:ℝ)) (h1 : b ≤ 1)
    (hz : 0 < z) (hz1 : z < 1) : vaalerW z ≤ (kernelCap a b N : ℝ) := by
  have ap : 0 ≤ (a:ℝ) := by exact_mod_cast h0
  have b1 : (b:ℝ) ≤ 1 := by exact_mod_cast h1
  have bp := hz.trans_le hb
  have factor : 0 ≤ z*(1-z) := mul_nonneg hz.le (by linarith)
  have bGap : 0 ≤ 1-(b:ℝ) := sub_nonneg.mpr b1
  have hs := cotSum hz hz1
  have hn (n : ℕ) : 0 < ((n:ℝ)+1)^2-z^2 := by
    have l : 0 < (n:ℝ)+1-z := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith only [mul_pos l (by positivity : 0 < (n:ℝ)+1+z)]
  have part := hs.summable.sum_le_tsum (range (N+1))
    (fun n _ => div_nonneg (by positivity : 0 ≤ 2*z) (hn n).le)
  change (∑ i ∈ range (N+1), term z i) ≤ ∑' i, term z i at part
  rw [hs.tsum_eq, sum_range_succ'] at part
  have part' := mul_le_mul_of_nonneg_left part factor
  have d0 : 1-z^2 ≠ 0 := by simpa using (hn 0).ne'
  have first : z*(1-z)*term z 0 = 2*z^2/(1+z) := by
    simp only [term, Nat.cast_zero, zero_add, one_pow]
    field_simp [d0, (by linarith : 0 < 1+z).ne']
    ring
  have bin0 : 2*(a:ℝ)^2/(1+b) ≤ 2*z^2/(1+z) := by
    have hsq := pow_le_pow_left₀ ap ha 2
    gcongr
  have locals (n : ℕ) : 2*(a:ℝ)^2*(1-b)/(((n:ℝ)+2)^2-a^2) ≤ z*(1-z)*term z (n+1) := by
    have d := hn (n+1)
    rw [Nat.cast_add_one, add_assoc, one_add_one_eq_two] at d
    simp only [term, Nat.cast_add_one, add_assoc, one_add_one_eq_two]
    rw [← mul_div_assoc]
    have hNum : 2*(a:ℝ)^2*(1-b) ≤ 2*z^2*(1-z) :=
      mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(a:ℝ)^2*(1-b))
      d (sub_le_sub_left (pow_le_pow_left₀ ap ha 2) _)).trans
    apply div_le_div_of_nonneg_right _ d.le
    linarith only [hNum]
  have sumBd := sum_le_sum (s := range N) (fun n _ => locals n)
  rw [← mul_sum] at sumBd
  rw [mul_add, first] at part'
  unfold kernelCap vaalerW
  push_cast
  have denom : z*(1-z)*(1/z) = 1-z := by field_simp
  nlinarith only [part', bin0, sumBd, denom]

#print axioms vaalerW_le_kernelCap
end
end LegendreP2.Proofs.H28
