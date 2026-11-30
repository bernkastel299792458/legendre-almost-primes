import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! T2c, S5 ASSEMBLY §§3–4 and V5 CERTIFICATE_AUDIT (half-line).
The value of a nonnegative polynomial-exponential cost at the left endpoint
bounds it everywhere on the ray once the exponent gap pays for the power. -/

namespace LegendreP2.Proofs.G26

theorem tail_power (C d L₀ L : ℝ) (k : ℕ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hL : 0 < L₀) (ht : L₀ ≤ L) (hgap : (k : ℝ) ≤ d * L₀) :
    C * L^k * Real.exp (-d*L) ≤ C * L₀^k * Real.exp (-d*L₀) := by
  let u := (L - L₀) / L₀
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht) hL.le
  have hscale : u * L₀ = L - L₀ := div_mul_cancel₀ _ hL.ne'
  have hbase : L ≤ L₀ * Real.exp u := by
    nlinarith only [hscale, mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hL.le]
  have hcost : (k : ℝ) * u ≤ d * (L - L₀) := calc
    (k : ℝ) * u ≤ (d * L₀) * u := mul_le_mul_of_nonneg_right hgap hu
    _ = d * (L - L₀) := by rw [← hscale]; ring
  have hpow := pow_le_pow_left₀ (hL.le.trans ht) hbase k
  calc
    C * L^k * Real.exp (-d*L)
        ≤ C * (L₀ * Real.exp u)^k * Real.exp (-d*L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (Real.exp_pos _).le
    _ = C * L₀^k * Real.exp ((k : ℝ) * u + -d*L) := by
      rw [mul_pow, ← Real.exp_nat_mul, Real.exp_add]
      ring
    _ ≤ C * L₀^k * Real.exp (-d*L₀) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcost]))
        (mul_nonneg hC (pow_nonneg hL.le k))

end LegendreP2.Proofs.G26
