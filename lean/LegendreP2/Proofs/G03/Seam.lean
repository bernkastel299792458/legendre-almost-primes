import LegendreP2.Skeleton.Core
import LegendreP2.Interval.Tactic

/-! A2 (S9/PREFIX9_PROOF.md and L0b §1). Rational log enclosures at the two
adjacent integer squares certify the seam at 75/4. -/

namespace LegendreP2.Proofs.G03
open LegendreP2.Skeleton

theorem seam_bounds : logX 11789 < 75/4 ∧ 75/4 ≤ logX 11790 := by
  unfold logX
  push_cast
  constructor
  · interval_cert 32 10
  · exact le_of_lt (by interval_cert 32 10)

end LegendreP2.Proofs.G03
