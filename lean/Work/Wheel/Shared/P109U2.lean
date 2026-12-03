import Wheel.Shared.P109U2Part0
import Wheel.Shared.P109U2Part8
import Wheel.Shared.P109U2Part16
import Wheel.Shared.P109U2Part24
import Wheel.Shared.P109U2Part32
import Wheel.Shared.P109U2Part40
import Wheel.Shared.P109U2Part48
import Wheel.Shared.P109U2Part56
import Wheel.Shared.P109U2Part64
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP109U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem stored : Between test 0 uppers.size := (merge (merge (merge (merge (merge (merge check0 check600) (merge check1200 check1800)) (merge (merge check2400 check3000) (merge check3600 check4200))) (merge (merge (merge check4800 check5400) (merge check6000 check6600)) (merge (merge check7200 check7800) (merge check8400 (merge check9000 check9600))))) (merge (merge (merge (merge check10200 check10800) (merge check11400 check12000)) (merge (merge check12600 check13200) (merge check13800 (merge check14400 check15000)))) (merge (merge (merge check15600 check16200) (merge check16800 check17400)) (merge (merge check18000 check18600) (merge check19200 (merge check19708 check20059)))))) (merge (merge (merge (merge (merge check20419 check20766) (merge check21122 check21464)) (merge (merge check21784 check22114) (merge check22435 (merge check22749 check23090)))) (merge (merge (merge check23419 check23773) (merge check24124 check24451)) (merge (merge check24768 check25123) (merge check25421 (merge check25757 check26124))))) (merge (merge (merge (merge check26434 check26779) (merge check27104 check27454)) (merge (merge check27801 check28172) (merge check28504 (merge check28818 check29177)))) (merge (merge (merge check29506 check29859) (merge check30196 check30547)) (merge (merge check30881 check31228) (merge check31558 (merge check31927 check32527)))))))
theorem sound (j s : ℕ) : wheelCount 279734996817854936178276161872067809674997230 s (2*j)≤fee j :=
  valid (rawBound ShelfU2.registered19 ShelfU2.registered109) moves uppers stored j s
#print axioms sound
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP109U2
