import Wheel.Shared.P73U2Part0
import Wheel.Shared.P73U2Part8
import Wheel.Shared.P73U2Part16
import Wheel.Shared.P73U2Part24
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP73U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem stored : Between test 0 uppers.size := (merge (merge (merge (merge check0 (merge check600 check1200)) (merge (merge check1800 check2400) (merge check3000 check3600))) (merge (merge check4200 (merge check4800 check5400)) (merge (merge check6000 check6600) (merge check7200 check7800)))) (merge (merge (merge check8182 (merge check8485 check8803)) (merge (merge check9104 check9429) (merge check9746 check10054))) (merge (merge check10367 (merge check10674 check10978)) (merge (merge check11284 check11599) (merge check11917 check12251)))))
theorem sound (j s : ℕ) : wheelCount 40729680599249024150621323470 s (2*j)≤fee j :=
  valid (rawBound ShelfU2.registered19 ShelfU2.registered73) moves uppers stored j s
#print axioms sound
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP73U2
