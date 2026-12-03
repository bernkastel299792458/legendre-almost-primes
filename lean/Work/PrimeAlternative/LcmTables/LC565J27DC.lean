import PrimeAlternative.LcmTables.LC565J27Data
import PrimeAlternative.LcmSharpDC
namespace PrimeAlternative.LcmTables.LC565J27
set_option maxRecDepth 400000
set_option maxHeartbeats 0
theorem dcChecked : PrimeAlternative.SharpDC.check r (job v.idx).block v.rad v.cut fre cap=true := by decide +kernel
#print axioms dcChecked
end PrimeAlternative.LcmTables.LC565J27
