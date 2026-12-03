import Wheel.Shared.P67U2Part0
import Wheel.Shared.P67U2Part8
import Wheel.Shared.P67U2Part16
import Wheel.Shared.P67U2Part24
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP67U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem stored : Between test 0 uppers.size := (merge (merge (merge (merge (merge check0 check466) (merge check706 check947)) (merge (merge check1219 check1474) (merge check1730 check2011))) (merge (merge (merge check2291 check2566) (merge check2859 check3142)) (merge (merge check3419 check3718) (merge check4014 check4307)))) (merge (merge (merge (merge check4585 check4873) (merge check5182 check5479)) (merge (merge check5777 check6094) (merge check6391 check6686))) (merge (merge (merge check6977 check7277) (merge check7597 check7892)) (merge (merge check8206 check8495) (merge check8803 check9104)))))
theorem sound (j s : ℕ) : wheelCount 7858321551080267055879090 s (2*j)≤fee j :=
  valid (rawBound ShelfU2.registered19 ShelfU2.registered67) moves uppers stored j s
#print axioms sound
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP67U2
