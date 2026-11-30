import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! S1 WEIGHTS §3, (6). At the cube-root cutoff, the small-square
rounding cost and the large-square quotient count give the stated tail. -/

namespace LegendreP2.Proofs.G07

theorem square_cutoff_identity (n : ℕ) (hn : 0 < n) :
    let x := (n : ℝ)^2
    let T := x ^ (1/3 : ℝ)
    T + (x + 2*(n : ℝ))/T^2 =
      2*(n : ℝ)*(1 + 1/(n : ℝ))*x ^ (-(1/6 : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := (n : ℝ) ^ (1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hn' _
  have hcube : a^3 = (n : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hn'.le _ 3]
    norm_num
  have hcut : ((n : ℝ)^2) ^ (1/3 : ℝ) = a^2 := by
    dsimp [a]
    rw [← Real.rpow_natCast_mul hn'.le 2, ← Real.rpow_mul_natCast hn'.le _ 2]
    congr 1 <;> norm_num
  have hinv : ((n : ℝ)^2) ^ (-(1/6 : ℝ)) = a⁻¹ := by
    dsimp [a]
    rw [← Real.rpow_natCast_mul hn'.le 2, ← Real.rpow_neg hn'.le]
    congr 1 <;> norm_num
  dsimp only
  rw [hcut, hinv, ← hcube]
  field_simp [ha.ne'] <;> ring

end LegendreP2.Proofs.G07
