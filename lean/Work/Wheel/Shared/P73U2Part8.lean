import Wheel.Shared.P73U2Data
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP73U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem check4800 : Between test 4800 5400 := fromCheck test 4800 600 (by decide +kernel)
theorem check5400 : Between test 5400 6000 := fromCheck test 5400 600 (by decide +kernel)
theorem check6000 : Between test 6000 6600 := fromCheck test 6000 600 (by decide +kernel)
theorem check6600 : Between test 6600 7200 := fromCheck test 6600 600 (by decide +kernel)
theorem check7200 : Between test 7200 7800 := fromCheck test 7200 600 (by decide +kernel)
theorem check7800 : Between test 7800 8182 := fromCheck test 7800 382 (by decide +kernel)
theorem check8182 : Between test 8182 8485 := fromCheck test 8182 303 (by decide +kernel)
theorem check8485 : Between test 8485 8803 := fromCheck test 8485 318 (by decide +kernel)
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP73U2
