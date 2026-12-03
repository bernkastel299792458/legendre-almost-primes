import RepriceData
namespace ClosedCusp.Reprice
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem checked : plan.check Block16.row = true := by decide +kernel
#print axioms checked
end ClosedCusp.Reprice
