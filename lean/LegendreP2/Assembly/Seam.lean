import LegendreP2.Finite.SeamRange
import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Interval.Tactic
import LegendreP2.Skeleton.Core

/-! Blueprint §2 and S9, finite-to-analytic seam at log(n²) = 40. -/
namespace LegendreP2.Assembly
open Skeleton

/-- The last finite window and the first analytic window straddle 40. -/
theorem seam_bounds_40 : logX 485165195 < 40 ∧ 40 < logX 485165196 := by
  unfold logX
  push_cast
  constructor <;> interval_cert 64 20

theorem seam_lower_40 (n : ℕ) (hn : 485165196 ≤ n) : 40 ≤ logX n := by
  refine seam_bounds_40.2.le.trans (Real.log_le_log (by positivity) ?_)
  gcongr

theorem dusart56_iff : LegendreInputs.Dusart56 ↔ LegendreP2.Dusart56 :=
  Proofs.G03.dusart56_iff

end LegendreP2.Assembly
