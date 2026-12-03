import LocalRow20Curve13Over10At198To199MixedBundle0
namespace ClosedCusp.LocalRow20Curve13Over10At198To199Index0To2
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow20Curve13Over10At198To199
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 0 ≤ i) (hi : i < 3) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact LocalRow20Curve13Over10At198To199MixedAt0.paid0 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt0.paid1 pe
  · exact LocalRow20Curve13Over10At198To199MixedAt0.paid2 pe
#print axioms paid
end ClosedCusp.LocalRow20Curve13Over10At198To199Index0To2
