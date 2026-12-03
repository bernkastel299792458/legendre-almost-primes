import SmoothPrices.S8OrdinalOsc290
import PrimeAlternative.SmoothSquares.Flexible.S8R290Funded
import SmoothPrices.S8Regular290Remaining
import SmoothPrices.S8Funded290Bank0
import SmoothPrices.S8Funded290Bank4
import SmoothPrices.S8Funded290Bank8
import SmoothPrices.S8Funded290Bank16
import SmoothPrices.S8Funded290Bank20
namespace ClosedCusp.Sparse290.Condensed.BeforeWheels
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open Q4 Q7 G28 K1Next.SmoothPrices
def banks [grid : WheelPrices] : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Head32Bank,Head40Bank,Head48Bank,Head56Bank,Head64Bank,Head72Bank,Head80Bank,Head88Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank]
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded290.FusedOsc.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R290Funded.squares pe j b atJob
  have all : Funded290.FusedOsc.squares.all (fun j=>(Funded290.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem registered [grid : WheelPrices] (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) (by rfl) pe) ?_⟩
  apply Ledger.moveOsc Funded290.plan values
  intro j b hb h; exact Funded290.FusedOsc.allOsc pe (squareReceipts pe) b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
#print axioms registered
end
end ClosedCusp.Sparse290.Condensed.BeforeWheels
