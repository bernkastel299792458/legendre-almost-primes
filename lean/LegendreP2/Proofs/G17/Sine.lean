import LegendreP2.Proofs.G17.Frequencies
import LegendreP2.Vaaler.Symmetry

/-! # 正负频率合并为正弦项

对应 R4/VAALER_PROOF.md 的 Vaaler 多项式。负频系数是正频系数的相反数，
因此一对复指数给出实正弦项，系数为 `-W(k/(K+1))/(πk)`。
-/

namespace LegendreP2.Proofs.G17
open LegendreP2.Vaaler

private theorem character_sub_neg (x : ℝ) :
    character x - character (-x) = 2 * (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  simp only [character, mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_sin]
  ring

private theorem frequency_pair (K k : ℕ) (hk : 0 < k) (t : ℝ) :
    coeff K (k : ℤ) * character ((k : ℝ) * t) +
      coeff K (-(k : ℤ)) * character (-(k : ℝ) * t) =
    -((Skeleton.vaalerW (k / (K + 1 : ℝ)) *
      Real.sin (2 * Real.pi * k * t) / (Real.pi * k) : ℝ) : ℂ) := by
  rw [coeff_neg, neg_mul (coeff K _), ← sub_eq_add_neg, ← mul_sub,
    neg_mul (k : ℝ), character_sub_neg, ← mul_assoc (2 * Real.pi)]
  simp only [coeff, Int.cast_natCast, Nat.abs_cast, weight_eq_vaalerW,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hp, hkc, Complex.I_ne_zero]
  <;> ring

/-- The paired Fourier polynomial of F5 is the skeleton's real sine polynomial. -/
theorem poly_eq_vaalerPoly (K : ℕ) (t : ℝ) :
    LegendreP2.Vaaler.poly K t = (LegendreP2.Skeleton.vaalerPoly K t : ℂ) := by
  unfold poly Skeleton.vaalerPoly
  rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  calc
    _ = ∑ k ∈ Finset.Icc 1 K, (coeff K (k : ℤ) * character ((k : ℝ) * t) +
        coeff K (-(k : ℤ)) * character (-(k : ℝ) * t)) :=
      sum_range_shift K _
    _ = _ := Finset.sum_congr rfl fun k hk =>
      frequency_pair K k (Finset.mem_Icc.mp hk).1 t

end LegendreP2.Proofs.G17
