import LocalRow20Curve13Over10At198To199PureBundle744
import LocalRow20Curve13Over10At198To199PureBundle776
import LocalRow20Curve13Over10At198To199PureBundle808
import LocalRow20Curve13Over10At198To199PureBundle840
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index192To215
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 192 ≤ i) (hi : i < 216) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt768.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt772.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt776.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt780.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt784.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt788.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt792.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt796.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt800.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt804.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt808.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt812.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt816.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt820.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt824.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt828.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt832.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt836.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt840.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt844.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt848.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt852.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt856.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt860.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index192To215
