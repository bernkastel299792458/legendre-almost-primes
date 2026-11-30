import LegendreP2.Proofs.G17.Sine
import LegendreP2.Vaaler.Main

/-! B1 from R4/VAALER_PROOF.md, sections on the coefficients and pointwise error.
Pairing the Fejér modes gives the real cosine kernel. Together with the real
sine polynomial this transports F5's bound, including at integer jumps. -/

namespace LegendreP2.Proofs.G17
open Skeleton
open scoped BigOperators

private theorem fejer_re_eq (K : ℕ) (t : ℝ) :
    (Vaaler.fejer K t).re = fejerPoly K t := by
  unfold Vaaler.fejer fejerPoly
  rw [← sum_range_shift, Finset.mul_sum]
  simp only [Complex.add_re, Complex.one_re, Complex.re_sum, Complex.re_ofReal_mul,
    Vaaler.character, Complex.exp_ofReal_mul_I_re, neg_mul, mul_neg, Real.cos_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc (2 * Real.pi)]
  ring

theorem vaalerBound : VaalerBound := by
  constructor
  · intro z hz
    rw [← weight_eq_vaalerW]
    exact Vaaler.weight_bounds hz.1 hz.2
  · intro K hK t
    have h := Vaaler.pointwise_bound K hK t
    rw [poly_eq_vaalerPoly, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, fejer_re_eq] at h
    exact h

end LegendreP2.Proofs.G17
