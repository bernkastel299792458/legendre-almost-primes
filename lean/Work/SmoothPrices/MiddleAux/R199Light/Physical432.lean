import SmoothPrices.MiddleAux.R199Light.Plan
import SmoothPrices.MiddleAux.R199Shared.Pure1
import SmoothPrices.MiddleAux.R199Shared.Pure2
namespace ClosedCusp.Aux199LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 432 ≤ i) (upper : i < 441) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedTerminal1848.paid pe
  · exact Aux199SharedTerminal1852.paid pe
  · exact Aux199SharedTerminal1856.paid pe
  · exact Aux199SharedTerminal1860.paid pe
  · exact Aux199SharedTerminal1864.paid pe
  · exact Aux199SharedTerminal1868.paid pe
  · exact Aux199SharedTerminal1872.paid pe
  · exact Aux199SharedTerminal1876.paid pe
  · exact Aux199SharedTerminal1880.paid pe
#print axioms block432
end ClosedCusp.Aux199LightFunding
