import LocalRow20Curve13Over10At198To199MixedBundle0
import LocalRow20Curve13Over10At198To199MixedBundle36
import LocalRow20Curve13Over10At198To199MixedBundle72
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index3To23
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 3 ≤ i) (hi : i < 24) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199MixedAt12.paid3 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt12.paid4 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt12.paid5 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt24.paid6 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt24.paid7 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt24.paid8 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt36.paid9 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt36.paid10 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt36.paid11 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt48.paid12 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt48.paid13 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt48.paid14 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt60.paid15 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt60.paid16 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt60.paid17 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt72.paid18 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt72.paid19 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt72.paid20 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt84.paid21 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt84.paid22 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt84.paid23 pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index3To23
