import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import S8.RealRows.CommonWheel237All
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := by
  have src := CommonWheel237All.paid (124,0) (by decide +kernel) ActualS8Row237.job124 (ActualS8Row237.job124.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s124_0_paid pe
#print axioms paid124
end
end ClosedCusp.Dyadic237.Exec
