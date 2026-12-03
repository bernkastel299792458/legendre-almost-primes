import LegendreP2.Proofs.H28.WheelCell
import LegendreP2.Proofs.G28.Priority468

/-! U2t, S7 §I. Geometry and singleton weights of the S5 row. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def support : Finset ℕ := {1}
private def weight (_ : ℕ) : ℚ := 1

theorem wheel468Rates210 : WheelRates 210 48 (-270) 318 support weight
    17 (8 / 35) (106 / 35) := by decide +kernel

theorem wheel468Rates30030 : WheelRates 30030 5760 (-100770) 106530 support weight
    17 (192 / 1001) (7102 / 1001) := by decide +kernel

theorem wheel468Degree : (rowAt row468).DegreeOK := by
  have hpow : (2:ℝ)^100 ≤ Real.exp (468/2) := by
    calc
      _ ≤ (Real.exp 1)^100 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^100) hpow
  unfold BandRow.DegreeOK
  rw [show (rowAt row468).lo = 468 by decide +kernel,
      show (rowAt row468).eps = 1/10^24 by decide +kernel]
  push_cast
  rw [neg_div, Real.exp_neg, ← one_div]
  linarith only [he]

#print axioms wheel468Degree

end LegendreP2.Proofs.H28
