import Wheel.Shared.P109U2Data
namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP109U2
open LegendreP2.Skeleton FutureWheel37Sieve SharedBounds
set_option maxRecDepth 350000
set_option maxHeartbeats 0
set_option Elab.async false
theorem check0 : Between test 0 600 := fromCheck test 0 600 (by decide +kernel)
theorem check600 : Between test 600 1200 := fromCheck test 600 600 (by decide +kernel)
theorem check1200 : Between test 1200 1800 := fromCheck test 1200 600 (by decide +kernel)
theorem check1800 : Between test 1800 2400 := fromCheck test 1800 600 (by decide +kernel)
theorem check2400 : Between test 2400 3000 := fromCheck test 2400 600 (by decide +kernel)
theorem check3000 : Between test 3000 3600 := fromCheck test 3000 600 (by decide +kernel)
theorem check3600 : Between test 3600 4200 := fromCheck test 3600 600 (by decide +kernel)
theorem check4200 : Between test 4200 4800 := fromCheck test 4200 600 (by decide +kernel)
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedP109U2
