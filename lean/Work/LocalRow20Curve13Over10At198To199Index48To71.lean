import LocalRow20Curve13Over10At198To199MixedBundle180
import LocalRow20Curve13Over10At198To199MixedBundle216
import LocalRow20Curve13Over10At198To199MixedBundle252
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index48To71
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 48 ≤ i) (hi : i < 72) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199MixedAt192.paid48 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt192.paid49 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt192.paid50 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt204.paid51 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt204.paid52 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt204.paid53 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt216.paid54 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt216.paid55 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt216.paid56 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt228.paid57 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt228.paid58 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt228.paid59 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt240.paid60 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt240.paid61 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt240.paid62 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt252.paid63 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt252.paid64 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt252.paid65 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt264.paid66 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt264.paid67 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt264.paid68 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt276.paid69 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt276.paid70 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt276.paid71 pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index48To71
