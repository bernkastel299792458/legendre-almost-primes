import LocalRow20Curve13Over10At198To199PureBundle936
import LocalRow20Curve13Over10At198To199PureBundle968
import LocalRow20Curve13Over10At198To199PureBundle1000
import LocalRow20Curve13Over10At198To199PureBundle1032
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index240To263
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 240 ≤ i) (hi : i < 264) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt960.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt964.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt968.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt972.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt976.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt980.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt984.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt988.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt992.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt996.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1000.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1004.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1008.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1012.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1016.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1020.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1024.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1028.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1032.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1036.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1040.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1044.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1048.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1052.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index240To263
