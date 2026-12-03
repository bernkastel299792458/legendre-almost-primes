import SmoothPrices.MiddleAux.R199Light.Plan
import SmoothPrices.MiddleAux.R199Shared.Mixed0
import SmoothPrices.MiddleAux.R199Shared.Mixed1
import SmoothPrices.MiddleAux.R199Shared.Pure0
import SmoothPrices.MiddleAux.R199Shared.Single0
import SmoothPrices.MiddlePacked.R199.B000
import SmoothPrices.MiddlePacked.R199.B001
namespace ClosedCusp.Aux199LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem block0 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 0 ≤ i) (upper : i < 18) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt0.paid0 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt6.paid1 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt12.paid2 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt18.paid3 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt24.paid4 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt30.paid5 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt36.paid6 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt42.paid7 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt48.paid8 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt54.paid9 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt60.paid10 pe
  · exact Mid199PackedLocalRow21Curve13Over10At199To200Span6MixedAt66.paid11 pe
  · exact Aux199SharedAt72.paid pe
  · exact Aux199SharedAt78.paid pe
  · exact Aux199SharedAt84.paid pe
  · exact Aux199SharedAt90.paid pe
  · exact Aux199SharedAt96.paid pe
  · exact Aux199SharedAt102.paid pe
theorem block18 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 18 ≤ i) (upper : i < 36) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt108.paid pe
  · exact Aux199SharedAt114.paid pe
  · exact Aux199SharedAt120.paid pe
  · exact Aux199SharedAt126.paid pe
  · exact Aux199SharedAt132.paid pe
  · exact Aux199SharedAt138.paid pe
  · exact Aux199SharedAt144.paid pe
  · exact Aux199SharedAt150.paid pe
  · exact Aux199SharedAt156.paid pe
  · exact Aux199SharedAt162.paid pe
  · exact Aux199SharedAt168.paid pe
  · exact Aux199SharedAt174.paid pe
  · exact Aux199SharedAt180.paid pe
  · exact Aux199SharedAt186.paid pe
  · exact Aux199SharedAt192.paid pe
  · exact Aux199SharedAt198.paid pe
  · exact Aux199SharedAt204.paid pe
  · exact Aux199SharedAt210.paid pe
theorem block36 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 36 ≤ i) (upper : i < 54) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt216.paid pe
  · exact Aux199SharedAt222.paid pe
  · exact Aux199SharedAt228.paid pe
  · exact Aux199SharedAt234.paid pe
  · exact Aux199SharedAt240.paid pe
  · exact Aux199SharedAt246.paid pe
  · exact Aux199SharedAt252.paid pe
  · exact Aux199SharedAt258.paid pe
  · exact Aux199SharedAt264.paid pe
  · exact Aux199SharedAt270.paid pe
  · exact Aux199SharedAt276.paid pe
  · exact Aux199SharedAt282.paid pe
  · exact Aux199SharedAt288.paid pe
  · exact Aux199SharedAt294.paid pe
  · exact Aux199SharedAt300.paid pe
  · exact Aux199SharedAt306.paid pe
  · exact Aux199SharedAt312.paid pe
  · exact Aux199SharedAt318.paid pe
theorem block54 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 54 ≤ i) (upper : i < 72) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt324.paid pe
  · exact Aux199SharedAt330.paid pe
  · exact Aux199SharedAt336.paid pe
  · exact Aux199SharedAt342.paid pe
  · exact Aux199SharedAt348.paid pe
  · exact Aux199SharedAt354.paid pe
  · exact Aux199SharedAt360.paid pe
  · exact Aux199SharedAt364.paid pe
  · exact Aux199SharedAt368.paid pe
  · exact Aux199SharedAt372.paid pe
  · exact Aux199SharedAt376.paid pe
  · exact Aux199SharedAt380.paid pe
  · exact Aux199SharedAt384.paid pe
  · exact Aux199SharedAt388.paid pe
  · exact Aux199SharedAt392.paid pe
  · exact Aux199SharedAt396.paid pe
  · exact Aux199SharedAt400.paid pe
  · exact Aux199SharedAt404.paid pe
theorem block72 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 72 ≤ i) (upper : i < 90) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt408.paid pe
  · exact Aux199SharedAt412.paid pe
  · exact Aux199SharedAt416.paid pe
  · exact Aux199SharedAt420.paid pe
  · exact Aux199SharedAt424.paid pe
  · exact Aux199SharedAt428.paid pe
  · exact Aux199SharedAt432.paid pe
  · exact Aux199SharedAt436.paid pe
  · exact Aux199SharedAt440.paid pe
  · exact Aux199SharedAt444.paid pe
  · exact Aux199SharedAt448.paid pe
  · exact Aux199SharedAt452.paid pe
  · exact Aux199SharedAt456.paid pe
  · exact Aux199SharedAt460.paid pe
  · exact Aux199SharedAt464.paid pe
  · exact Aux199SharedAt468.paid pe
  · exact Aux199SharedAt472.paid pe
  · exact Aux199SharedAt476.paid pe
theorem block90 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 90 ≤ i) (upper : i < 108) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt480.paid pe
  · exact Aux199SharedAt484.paid pe
  · exact Aux199SharedAt488.paid pe
  · exact Aux199SharedAt492.paid pe
  · exact Aux199SharedAt496.paid pe
  · exact Aux199SharedAt500.paid pe
  · exact Aux199SharedAt504.paid pe
  · exact Aux199SharedAt508.paid pe
  · exact Aux199SharedAt512.paid pe
  · exact Aux199SharedAt516.paid pe
  · exact Aux199SharedAt520.paid pe
  · exact Aux199SharedAt524.paid pe
  · exact Aux199SharedAt528.paid pe
  · exact Aux199SharedAt532.paid pe
  · exact Aux199SharedAt536.paid pe
  · exact Aux199SharedAt540.paid pe
  · exact Aux199SharedAt544.paid pe
  · exact Aux199SharedAt548.paid pe
theorem block108 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 108 ≤ i) (upper : i < 126) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt552.paid pe
  · exact Aux199SharedAt556.paid pe
  · exact Aux199SharedAt560.paid pe
  · exact Aux199SharedAt564.paid pe
  · exact Aux199SharedAt568.paid pe
  · exact Aux199SharedAt572.paid pe
  · exact Aux199SharedAt576.paid pe
  · exact Aux199SharedAt580.paid pe
  · exact Aux199SharedAt584.paid pe
  · exact Aux199SharedAt588.paid pe
  · exact Aux199SharedAt592.paid pe
  · exact Aux199SharedAt596.paid pe
  · exact Aux199SharedAt600.paid pe
  · exact Aux199SharedAt604.paid pe
  · exact Aux199SharedAt608.paid pe
  · exact Aux199SharedAt612.paid pe
  · exact Aux199SharedAt616.paid pe
  · exact Aux199SharedAt620.paid pe
theorem block126 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 126 ≤ i) (upper : i < 144) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt624.paid pe
  · exact Aux199SharedAt628.paid pe
  · exact Aux199SharedAt632.paid pe
  · exact Aux199SharedAt636.paid pe
  · exact Aux199SharedAt640.paid pe
  · exact Aux199SharedAt644.paid pe
  · exact Aux199SharedAt648.paid pe
  · exact Aux199SharedAt652.paid pe
  · exact Aux199SharedAt656.paid pe
  · exact Aux199SharedAt660.paid pe
  · exact Aux199SharedAt664.paid pe
  · exact Aux199SharedAt668.paid pe
  · exact Aux199SharedAt672.paid pe
  · exact Aux199SharedAt676.paid pe
  · exact Aux199SharedAt680.paid pe
  · exact Aux199SharedAt684.paid pe
  · exact Aux199SharedAt688.paid pe
  · exact Aux199SharedAt692.paid pe
theorem block144 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 144 ≤ i) (upper : i < 162) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt696.paid pe
  · exact Aux199SharedAt700.paid pe
  · exact Aux199SharedAt704.paid pe
  · exact Aux199SharedAt708.paid pe
  · exact Aux199SharedAt712.paid pe
  · exact Aux199SharedAt716.paid pe
  · exact Aux199SharedAt720.paid pe
  · exact Aux199SharedAt724.paid pe
  · exact Aux199SharedAt728.paid pe
  · exact Aux199SharedAt732.paid pe
  · exact Aux199SharedAt736.paid pe
  · exact Aux199SharedAt740.paid pe
  · exact Aux199SharedAt744.paid pe
  · exact Aux199SharedAt748.paid pe
  · exact Aux199SharedAt752.paid pe
  · exact Aux199SharedAt756.paid pe
  · exact Aux199SharedAt760.paid pe
  · exact Aux199SharedAt764.paid pe
theorem block162 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 162 ≤ i) (upper : i < 180) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt768.paid pe
  · exact Aux199SharedAt772.paid pe
  · exact Aux199SharedAt776.paid pe
  · exact Aux199SharedAt780.paid pe
  · exact Aux199SharedAt784.paid pe
  · exact Aux199SharedAt788.paid pe
  · exact Aux199SharedAt792.paid pe
  · exact Aux199SharedAt796.paid pe
  · exact Aux199SharedAt800.paid pe
  · exact Aux199SharedAt804.paid pe
  · exact Aux199SharedAt808.paid pe
  · exact Aux199SharedAt812.paid pe
  · exact Aux199SharedAt816.paid pe
  · exact Aux199SharedAt820.paid pe
  · exact Aux199SharedAt824.paid pe
  · exact Aux199SharedAt828.paid pe
  · exact Aux199SharedAt832.paid pe
  · exact Aux199SharedAt836.paid pe
theorem block180 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 180 ≤ i) (upper : i < 198) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt840.paid pe
  · exact Aux199SharedAt844.paid pe
  · exact Aux199SharedAt848.paid pe
  · exact Aux199SharedAt852.paid pe
  · exact Aux199SharedAt856.paid pe
  · exact Aux199SharedAt860.paid pe
  · exact Aux199SharedAt864.paid pe
  · exact Aux199SharedAt868.paid pe
  · exact Aux199SharedAt872.paid pe
  · exact Aux199SharedAt876.paid pe
  · exact Aux199SharedAt880.paid pe
  · exact Aux199SharedAt884.paid pe
  · exact Aux199SharedAt888.paid pe
  · exact Aux199SharedAt892.paid pe
  · exact Aux199SharedAt896.paid pe
  · exact Aux199SharedAt900.paid pe
  · exact Aux199SharedAt904.paid pe
  · exact Aux199SharedAt908.paid pe
theorem block198 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 198 ≤ i) (upper : i < 216) :
    PrimeHeightJob Aux199Light.row Aux199Light.job (Aux199Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux199SharedAt912.paid pe
  · exact Aux199SharedAt916.paid pe
  · exact Aux199SharedAt920.paid pe
  · exact Aux199SharedAt924.paid pe
  · exact Aux199SharedAt928.paid pe
  · exact Aux199SharedAt932.paid pe
  · exact Aux199SharedAt936.paid pe
  · exact Aux199SharedAt940.paid pe
  · exact Aux199SharedAt944.paid pe
  · exact Aux199SharedAt948.paid pe
  · exact Aux199SharedAt952.paid pe
  · exact Aux199SharedAt956.paid pe
  · exact Aux199SharedTerminal960.paid pe
  · exact Aux199SharedTerminal964.paid pe
  · exact Aux199SharedTerminal968.paid pe
  · exact Aux199SharedAt972.paid pe
  · exact Aux199SharedAt976.paid pe
  · exact Aux199SharedAt980.paid pe
#print axioms block198
end ClosedCusp.Aux199LightFunding
