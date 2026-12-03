import LocalRow20Curve13Over10At198To199PureBundle456
import LocalRow20Curve13Over10At198To199PureBundle488
import LocalRow20Curve13Over10At198To199PureBundle520
import LocalRow20Curve13Over10At198To199PureBundle552
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index120To143
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 120 ≤ i) (hi : i < 144) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt480.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt484.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt488.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt492.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt496.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt500.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt504.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt508.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt512.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt516.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt520.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt524.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt528.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt532.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt536.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt540.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt544.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt548.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt552.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt556.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt560.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt564.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt568.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt572.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index120To143
