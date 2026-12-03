import S8.RealRows.WheelBank293D64From0
import S8.RealRows.WheelBank293D64From72
import S8.RealRows.WheelBank293D64From144
import S8.RealRows.WheelBank293D64From216
import S8.RealRows.WheelBank293D64From288
import S8.RealRows.WheelBank293D64From360
import S8.RealRows.WheelBank293D64From432
import S8.RealRows.WheelBank293D64From504
import S8.RealRows.WheelBank293D64From576
namespace ClosedCusp.WheelBank293D64
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
theorem stored : Between verifyWidth 0 624 := (merge (merge (merge (merge (merge (merge (merge width0 width4) (merge width8 width12)) (merge (merge width16 width20) (merge width24 (merge width28 width32)))) (merge (merge (merge width36 width40) (merge width44 (merge width48 width52))) (merge (merge width56 width60) (merge width64 (merge width68 width72))))) (merge (merge (merge (merge width76 width80) (merge width84 (merge width88 width92))) (merge (merge width96 width100) (merge width104 (merge width108 width112)))) (merge (merge (merge width116 width120) (merge width124 (merge width128 width132))) (merge (merge width136 width140) (merge width144 (merge width148 width152)))))) (merge (merge (merge (merge (merge width156 width160) (merge width164 width168)) (merge (merge width172 width176) (merge width180 (merge width184 width188)))) (merge (merge (merge width192 width196) (merge width200 (merge width204 width208))) (merge (merge width212 width216) (merge width220 (merge width224 width228))))) (merge (merge (merge (merge width232 width236) (merge width240 (merge width244 width248))) (merge (merge width252 width256) (merge width260 (merge width264 width268)))) (merge (merge (merge width272 width276) (merge width280 (merge width284 width288))) (merge (merge width292 width296) (merge width300 (merge width304 width308))))))) (merge (merge (merge (merge (merge (merge width312 width316) (merge width320 width324)) (merge (merge width328 width332) (merge width336 (merge width340 width344)))) (merge (merge (merge width348 width352) (merge width356 (merge width360 width364))) (merge (merge width368 width372) (merge width376 (merge width380 width384))))) (merge (merge (merge (merge width388 width392) (merge width396 (merge width400 width404))) (merge (merge width408 width412) (merge width416 (merge width420 width424)))) (merge (merge (merge width428 width432) (merge width436 (merge width440 width444))) (merge (merge width448 width452) (merge width456 (merge width460 width464)))))) (merge (merge (merge (merge (merge width468 width472) (merge width476 width480)) (merge (merge width484 width488) (merge width492 (merge width496 width500)))) (merge (merge (merge width504 width508) (merge width512 (merge width516 width520))) (merge (merge width524 width528) (merge width532 (merge width536 width540))))) (merge (merge (merge (merge width544 width548) (merge width552 (merge width556 width560))) (merge (merge width564 width568) (merge width572 (merge width576 width580)))) (merge (merge (merge width584 width588) (merge width592 (merge width596 width600))) (merge (merge width604 width608) (merge width612 (merge width616 width620))))))))
theorem bounds (ids : List ℕ) (h : ids.all (fun i=>decide (i<624))=true) :
    SparseTails.p293.wheel.CapTable (indexedCaps widths counts ids) :=
  selectedCaps SparseHybrid.stage293_valid SparseTails.p293 rfl widths counts 624 stored ids h
#print axioms bounds
end
end ClosedCusp.WheelBank293D64
