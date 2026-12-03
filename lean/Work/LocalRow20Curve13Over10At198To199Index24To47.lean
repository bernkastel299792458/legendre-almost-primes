import LocalRow20Curve13Over10At198To199MixedBundle72
import LocalRow20Curve13Over10At198To199MixedBundle108
import LocalRow20Curve13Over10At198To199MixedBundle144
import LocalRow20Curve13Over10At198To199MixedBundle180
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index24To47
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 24 ≤ i) (hi : i < 48) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199MixedAt96.paid24 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt96.paid25 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt96.paid26 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt108.paid27 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt108.paid28 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt108.paid29 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt120.paid30 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt120.paid31 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt120.paid32 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt132.paid33 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt132.paid34 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt132.paid35 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt144.paid36 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt144.paid37 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt144.paid38 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt156.paid39 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt156.paid40 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt156.paid41 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt168.paid42 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt168.paid43 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt168.paid44 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt180.paid45 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt180.paid46 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt180.paid47 pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index24To47
