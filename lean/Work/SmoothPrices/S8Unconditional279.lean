import SmoothPrices.S8AllSparse279
import PrimeAlternative.SmoothSquares.Flexible.S8R279Funded
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded279.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R279Funded.squares pe j b atJob
  have all : Funded279.squares.all (fun j=>(Funded279.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem paid (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := rowGoal pe (squareReceipts pe)
#print axioms paid
end
end K1Next.SmoothPrices.S8Row279
