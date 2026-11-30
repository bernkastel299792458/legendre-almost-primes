import LegendreP2.Statement
import LegendreP2.Skeleton.Inputs

/-! Shared endpoints, L coordinate, and witness. L0 blueprint §§1–2,
S9/PREFIX9_PROOF.md. The natural window ends at the last integer before
the next square. -/
namespace LegendreP2.Skeleton

def Good (n : ℕ) : Prop := ∃ a : ℕ,
  n^2 < a ∧ a < (n+1)^2 ∧ ArithmeticFunction.cardFactors a ≤ 2

noncomputable def logX (n : ℕ) : ℝ := Real.log ((n : ℝ)^2)

theorem window_end (n a : ℕ) : a < (n+1)^2 ↔ a ≤ n^2 + 2*n := by
  rw [show (n+1)^2 = n^2 + 2*n + 1 by ring]
  omega

/-- A2 · S9/PREFIX9_PROOF.md, L0b/INPUTS.md §1. C1 log enclosure at two
integers. 15–50 lines, low. This is the only transcendental seam check. -/
theorem seam_bounds : logX 11789 < 75/4 ∧ 75/4 ≤ logX 11790 := by sorry

theorem seam_lower (n : ℕ) (hn : 11790 ≤ n) : 75/4 ≤ logX n := by
  refine seam_bounds.2.trans (Real.log_le_log (by positivity) ?_)
  gcongr

end LegendreP2.Skeleton
