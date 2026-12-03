import LocalRow20Curve13Over10At198To199PureBundle840
import LocalRow20Curve13Over10At198To199PureBundle872
import LocalRow20Curve13Over10At198To199PureBundle904
import LocalRow20Curve13Over10At198To199PureBundle936
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index216To239
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 216 ≤ i) (hi : i < 240) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt864.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt868.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt872.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt876.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt880.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt884.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt888.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt892.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt896.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt900.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt904.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt908.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt912.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt916.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt920.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt924.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt928.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt932.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt936.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt940.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt944.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt948.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt952.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt956.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index216To239
