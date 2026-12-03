import SmoothPrices.S8Regular290Budget
import SmoothPrices.S8Funded290Bank12
namespace ClosedCusp.Sparse290.Condensed
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
theorem registered (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := @BeforeWheels.registered wheelPrices pe
#print axioms registered
end
end ClosedCusp.Sparse290.Condensed
