import SmoothPrices.S8PeriodBank306
import SmoothPrices.S8PeriodCatalog306_0
import SmoothPrices.S8PeriodCatalog306_1
import SmoothPrices.S8PeriodCatalog306_2
namespace K1Next.SmoothPrices.S8Row306
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := Point16Bank :: (Funded306.PeriodOriginalGroup0.group ++ Funded306.PeriodOriginalGroup1.group ++ Funded306.PeriodOriginalGroup2.group)
theorem covered : Covers banks := by unfold Covers;decide +kernel
theorem heights (pe : LegendreInputs.PrimeEstimates) : ∀b∈plan.jobs,∀s∈b.block.steps,PrimeHeightJob r b s := Ledger.assemble (families:=banks) covered pe
theorem rowGoal (pe : LegendreInputs.PrimeEstimates) (sq : Funded306.Squares) : GrantRows.RowGoal r := registered banks covered pe sq
#print axioms rowGoal
end
end K1Next.SmoothPrices.S8Row306
