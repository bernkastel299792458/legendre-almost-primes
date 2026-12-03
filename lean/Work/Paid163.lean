import ThinLow163Closed
import WindowUnion

namespace LegendreP2.S8Progress
open LegendreP2.Skeleton ClosedCusp ConsecutiveSquares

theorem p163 (pe : LegendreInputs.PrimeEstimates) : WindowUnion.Paid 163 165 :=
  WindowUnion.ofBand rfl rfl (ThinLow163Closed.good pe)

#print axioms p163
end LegendreP2.S8Progress
