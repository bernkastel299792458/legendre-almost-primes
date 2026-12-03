import LocalRow20Curve13Over10At198To199PureBundle1128
import LocalRow20Curve13Over10At198To199PureBundle1160
import LocalRow20Curve13Over10At198To199PureBundle1192
import LocalRow20Curve13Over10At198To199PureBundle1224
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index288To311
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 288 ≤ i) (hi : i < 312) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt1152.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1156.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1160.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1164.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1168.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1172.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1176.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1180.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1184.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1188.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1192.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1196.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1200.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1204.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1208.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1212.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1216.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1220.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1224.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1228.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1232.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1236.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1240.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1244.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index288To311
