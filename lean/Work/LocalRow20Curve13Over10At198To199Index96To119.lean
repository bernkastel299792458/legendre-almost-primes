import LocalRow20Curve13Over10At198To199PureBundle360
import LocalRow20Curve13Over10At198To199PureBundle392
import LocalRow20Curve13Over10At198To199PureBundle424
import LocalRow20Curve13Over10At198To199PureBundle456
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index96To119
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 96 ≤ i) (hi : i < 120) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt384.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt388.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt392.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt396.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt400.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt404.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt408.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt412.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt416.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt420.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt424.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt428.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt432.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt436.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt440.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt444.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt448.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt452.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt456.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt460.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt464.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt468.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt472.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt476.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index96To119
