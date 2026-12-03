import LocalRow20Curve13Over10At198To199PureBundle648
import LocalRow20Curve13Over10At198To199PureBundle680
import LocalRow20Curve13Over10At198To199PureBundle712
import LocalRow20Curve13Over10At198To199PureBundle744
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index168To191
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 168 ≤ i) (hi : i < 192) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt672.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt676.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt680.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt684.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt688.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt692.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt696.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt700.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt704.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt708.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt712.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt716.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt720.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt724.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt728.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt732.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt736.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt740.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt744.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt748.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt752.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt756.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt760.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt764.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index168To191
