import Wheel.Shared.P97U2Part0
import Wheel.Shared.P97U2Part8
import Wheel.Shared.P97U2Part16
import Wheel.Shared.P97U2Part24
import Wheel.Shared.P97U2Part32
import Wheel.Shared.P97U2Part40
import Wheel.Shared.P97U2Part48
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP97U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem stored : Between test 0 uppers.size := (merge (merge (merge (merge (merge check0 (merge check600 check1200)) (merge check1800 (merge check2400 check3000))) (merge (merge check3600 (merge check4200 check4800)) (merge (merge check5400 check6000) (merge check6600 check7200)))) (merge (merge (merge check7800 (merge check8400 check9000)) (merge (merge check9600 check10200) (merge check10746 check11091))) (merge (merge check11390 (merge check11721 check12031)) (merge (merge check12346 check12637) (merge check12970 check13279))))) (merge (merge (merge (merge check13591 (merge check13939 check14249)) (merge check14556 (merge check14873 check15176))) (merge (merge check15512 (merge check15829 check16156)) (merge (merge check16495 check16804) (merge check17143 check17462)))) (merge (merge (merge check17767 (merge check18118 check18459)) (merge (merge check18782 check19106) (merge check19447 check19749))) (merge (merge check20093 (merge check20414 check20755)) (merge (merge check21106 check21432) (merge check21770 check22138))))))
theorem sound (j s : ℕ) : wheelCount 2305567963945518424753102147331756070 s (2*j)≤fee j :=
  valid (rawBound ShelfU2.registered19 ShelfU2.registered97) moves uppers stored j s
#print axioms sound
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP97U2
