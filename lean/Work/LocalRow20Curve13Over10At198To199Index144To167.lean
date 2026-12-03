import LocalRow20Curve13Over10At198To199PureBundle552
import LocalRow20Curve13Over10At198To199PureBundle584
import LocalRow20Curve13Over10At198To199PureBundle616
import LocalRow20Curve13Over10At198To199PureBundle648
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index144To167
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 144 ≤ i) (hi : i < 168) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt576.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt580.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt584.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt588.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt592.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt596.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt600.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt604.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt608.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt612.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt616.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt620.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt624.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt628.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt632.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt636.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt640.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt644.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt648.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt652.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt656.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt660.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt664.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt668.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index144To167
