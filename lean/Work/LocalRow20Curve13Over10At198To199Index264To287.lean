import LocalRow20Curve13Over10At198To199PureBundle1032
import LocalRow20Curve13Over10At198To199PureBundle1064
import LocalRow20Curve13Over10At198To199PureBundle1096
import LocalRow20Curve13Over10At198To199PureBundle1128
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index264To287
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 264 ≤ i) (hi : i < 288) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199PureAt1056.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1060.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1064.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1068.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1072.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1076.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1080.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1084.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1088.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1092.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1096.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1100.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1104.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1108.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1112.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1116.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1120.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1124.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1128.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1132.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1136.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1140.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1144.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt1148.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index264To287
