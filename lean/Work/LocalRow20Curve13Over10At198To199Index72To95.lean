import LocalRow20Curve13Over10At198To199MixedBundle288
import LocalRow20Curve13Over10At198To199MixedBundle324
import LocalRow20Curve13Over10At198To199PureBundle360
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index72To95
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 72 ≤ i) (hi : i < 96) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199MixedAt288.paid72 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt288.paid73 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt288.paid74 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt300.paid75 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt300.paid76 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt300.paid77 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt312.paid78 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt312.paid79 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt312.paid80 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt324.paid81 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt324.paid82 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt324.paid83 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt336.paid84 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt336.paid85 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt336.paid86 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt348.paid87 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt348.paid88 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt348.paid89 pe
  · exact LocalRow20Curve13Over10At198To199PureAt360.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt364.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt368.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt372.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt376.atIndex pe
  · exact LocalRow20Curve13Over10At198To199PureAt380.atIndex pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index72To95
