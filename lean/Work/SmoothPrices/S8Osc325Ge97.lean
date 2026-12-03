import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.S8Plan325
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.S8Fund325.J97
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job97
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (339/1:ℚ) (4092007707666666666666673970747/148075520000000000000000256000:ℚ) (183157/2000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (339/1:ℚ) (4092007707666666666666673970747/148075520000000000000000256000:ℚ) (183157/2000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J97
namespace PrimeAlternative.SmoothSquares.S8Fund325.J98
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job98
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) (339/1:ℚ) (498638560333333333333334224609/18509440000000000000000032000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) (339/1:ℚ) (498638560333333333333334224609/18509440000000000000000032000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J98
namespace PrimeAlternative.SmoothSquares.S8Fund325.J99
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job99
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (149863335666666666666666934847/962490880000000000000001664000:ℚ) (149863335666666666666666934847/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (149863335666666666666666934847/962490880000000000000001664000:ℚ) (149863335666666666666666934847/962490880000000000000001664000:ℚ) (339/1:ℚ) (1948223363666666666666670153011/74037760000000000000000128000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (149863335666666666666666934847/962490880000000000000001664000:ℚ) (149863335666666666666666934847/962490880000000000000001664000:ℚ) (339/1:ℚ) (1948223363666666666666670153011/74037760000000000000000128000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J99
end
