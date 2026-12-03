import S8.RealRows.Funded236
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.Range
import S8.RealRows.ActualS8Row236
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J17
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job17
abbrev fee : ℚ := (5414631/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (237/1:ℚ) (8338568402166666666666681162829/231368000000000000000000400000:ℚ) (16791959/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (237/1:ℚ) (8338568402166666666666681162829/231368000000000000000000400000:ℚ) (16791959/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J18
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job18
abbrev fee : ℚ := (9224789/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (237/1:ℚ) (4105613815166666666666673806827/115684000000000000000000200000:ℚ) (8280039/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (237/1:ℚ) (4105613815166666666666673806827/115684000000000000000000200000:ℚ) (8280039/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J19
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job19
abbrev fee : ℚ := (88603/80000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (237/1:ℚ) (2712829902166666666666671386293/77122666666666666666666800000:ℚ) (4084387/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (237/1:ℚ) (2712829902166666666666671386293/77122666666666666666666800000:ℚ) (4084387/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J20
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job20
abbrev fee : ℚ := (702637/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (237/1:ℚ) (1004806294833333333333335082113/28921000000000000000000050000:ℚ) (3224751/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (237/1:ℚ) (1004806294833333333333335082113/28921000000000000000000050000:ℚ) (3224751/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J21
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job21
abbrev fee : ℚ := (2868087/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (237/1:ℚ) (7938411010833333333333347154929/231368000000000000000000400000:ℚ) (7959071/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (237/1:ℚ) (7938411010833333333333347154929/231368000000000000000000400000:ℚ) (7959071/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J22
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job22
abbrev fee : ℚ := (4204329/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (237/1:ℚ) (1297294802500000000000002259759/38561333333333333333333400000:ℚ) (7860101/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (237/1:ℚ) (1297294802500000000000002259759/38561333333333333333333400000:ℚ) (7860101/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J23
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job23
abbrev fee : ℚ := (69899/78125000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (237/1:ℚ) (206192611328828828828829188167/6253189189189189189189200000:ℚ) (15529467/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (237/1:ℚ) (206192611328828828828829188167/6253189189189189189189200000:ℚ) (15529467/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J24
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job24
abbrev fee : ℚ := (1230069/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (237/1:ℚ) (1868621105833333333333336591451/57842000000000000000000100000:ℚ) (1918189/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (237/1:ℚ) (1868621105833333333333336591451/57842000000000000000000100000:ℚ) (1918189/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J25
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job25
abbrev fee : ℚ := (178683/156250000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (237/1:ℚ) (90368422561728395061728552709/2856395061728395061728400000:ℚ) (15167943/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (237/1:ℚ) (90368422561728395061728552709/2856395061728395061728400000:ℚ) (15167943/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J26
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job26
abbrev fee : ℚ := (12086819/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (237/1:ℚ) (3582600015833333333333339586527/115684000000000000000000200000:ℚ) (37491/250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (237/1:ℚ) (3582600015833333333333339586527/115684000000000000000000200000:ℚ) (37491/250000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J27
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job27
abbrev fee : ℚ := (8615959/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (55620536099166666666666763824307/1850944000000000000000003200000:ℚ) (17390159/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (55620536099166666666666763824307/1850944000000000000000003200000:ℚ) (17390159/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J28
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job28
abbrev fee : ℚ := (4008453/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (237/1:ℚ) (2014199945648148148148151668641/68553481481481481481481600000:ℚ) (14611237/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (237/1:ℚ) (2014199945648148148148151668641/68553481481481481481481600000:ℚ) (14611237/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J29
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job29
abbrev fee : ℚ := (614199/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (53764829749166666666666760667807/1850944000000000000000003200000:ℚ) (10223539/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (53764829749166666666666760667807/1850944000000000000000003200000:ℚ) (10223539/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J30
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job30
abbrev fee : ℚ := (1723221/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (53146260965833333333333426282307/1850944000000000000000003200000:ℚ) (5085259/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (53146260965833333333333426282307/1850944000000000000000003200000:ℚ) (5085259/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J31
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job31
abbrev fee : ℚ := (784449/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (237/1:ℚ) (17509230727500000000000030632269/616981333333333333333334400000:ℚ) (10118313/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (237/1:ℚ) (17509230727500000000000030632269/616981333333333333333334400000:ℚ) (10118313/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J32
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job32
abbrev fee : ℚ := (4512817/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (51909123399166666666666757511307/1850944000000000000000003200000:ℚ) (2013381/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (237/1:ℚ) (51909123399166666666666757511307/1850944000000000000000003200000:ℚ) (2013381/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J33
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job33
abbrev fee : ℚ := (1047201/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (51290554615833333333333423125807/1850944000000000000000003200000:ℚ) (626017/6250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (51290554615833333333333423125807/1850944000000000000000003200000:ℚ) (626017/6250000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J34
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job34
abbrev fee : ℚ := (2583393/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (50053417049166666666666754354807/1850944000000000000000003200000:ℚ) (7047061/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (237/1:ℚ) (50053417049166666666666754354807/1850944000000000000000003200000:ℚ) (7047061/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J35
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job35
abbrev fee : ℚ := (2834657/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (237/1:ℚ) (49125563874166666666666752776557/1850944000000000000000003200000:ℚ) (604327/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (237/1:ℚ) (49125563874166666666666752776557/1850944000000000000000003200000:ℚ) (604327/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J36
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job36
abbrev fee : ℚ := (1410209/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (237/1:ℚ) (46759703954833333333333415370257/1850944000000000000000003200000:ℚ) (9797521/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (237/1:ℚ) (46759703954833333333333415370257/1850944000000000000000003200000:ℚ) (9797521/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J37
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job37
abbrev fee : ℚ := (3341363/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (237/1:ℚ) (15380378390500000000000026994919/616981333333333333333334400000:ℚ) (9750827/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (237/1:ℚ) (15380378390500000000000026994919/616981333333333333333334400000:ℚ) (9750827/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J38
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job38
abbrev fee : ℚ := (792721/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (237/1:ℚ) (45522566388166666666666746599257/1850944000000000000000003200000:ℚ) (1940959/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (237/1:ℚ) (45522566388166666666666746599257/1850944000000000000000003200000:ℚ) (1940959/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J39
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job39
abbrev fee : ℚ := (189011/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (237/1:ℚ) (15071093998833333333333359802169/616981333333333333333334400000:ℚ) (6830651/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (237/1:ℚ) (15071093998833333333333359802169/616981333333333333333334400000:ℚ) (6830651/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J40
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job40
abbrev fee : ℚ := (5129879/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (237/1:ℚ) (44594713213166666666666745021007/1850944000000000000000003200000:ℚ) (9636953/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (237/1:ℚ) (44594713213166666666666745021007/1850944000000000000000003200000:ℚ) (9636953/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J41
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job41
abbrev fee : ℚ := (3048869/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (237/1:ℚ) (43976144429833333333333410635507/1850944000000000000000003200000:ℚ) (9592507/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (237/1:ℚ) (43976144429833333333333410635507/1850944000000000000000003200000:ℚ) (9592507/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J42
abbrev r := ClosedCusp.ActualS8Row236.row
abbrev job := ClosedCusp.ActualS8Row236.job42
abbrev fee : ℚ := (7252163/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row236.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (237/1:ℚ) (14452525215500000000000025416669/616981333333333333333334400000:ℚ) (9548671/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 39
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (237/1:ℚ) (14452525215500000000000025416669/616981333333333333333334400000:ℚ) (9548671/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R236J42
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R236Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded236.plan
abbrev r:=ClosedCusp.Funded236.r
def slots : List ℕ := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job17.block.oscillation=Inline.S8R236J17.fee from by decide +kernel]
    exact Inline.S8R236J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job18.block.oscillation=Inline.S8R236J18.fee from by decide +kernel]
    exact Inline.S8R236J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job19.block.oscillation=Inline.S8R236J19.fee from by decide +kernel]
    exact Inline.S8R236J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job20.block.oscillation=Inline.S8R236J20.fee from by decide +kernel]
    exact Inline.S8R236J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job21.block.oscillation=Inline.S8R236J21.fee from by decide +kernel]
    exact Inline.S8R236J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job22.block.oscillation=Inline.S8R236J22.fee from by decide +kernel]
    exact Inline.S8R236J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job23.block.oscillation=Inline.S8R236J23.fee from by decide +kernel]
    exact Inline.S8R236J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job24.block.oscillation=Inline.S8R236J24.fee from by decide +kernel]
    exact Inline.S8R236J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job25.block.oscillation=Inline.S8R236J25.fee from by decide +kernel]
    exact Inline.S8R236J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job26.block.oscillation=Inline.S8R236J26.fee from by decide +kernel]
    exact Inline.S8R236J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job27.block.oscillation=Inline.S8R236J27.fee from by decide +kernel]
    exact Inline.S8R236J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job28.block.oscillation=Inline.S8R236J28.fee from by decide +kernel]
    exact Inline.S8R236J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job29.block.oscillation=Inline.S8R236J29.fee from by decide +kernel]
    exact Inline.S8R236J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job30.block.oscillation=Inline.S8R236J30.fee from by decide +kernel]
    exact Inline.S8R236J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job31.block.oscillation=Inline.S8R236J31.fee from by decide +kernel]
    exact Inline.S8R236J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job32.block.oscillation=Inline.S8R236J32.fee from by decide +kernel]
    exact Inline.S8R236J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job33.block.oscillation=Inline.S8R236J33.fee from by decide +kernel]
    exact Inline.S8R236J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job34.block.oscillation=Inline.S8R236J34.fee from by decide +kernel]
    exact Inline.S8R236J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job35.block.oscillation=Inline.S8R236J35.fee from by decide +kernel]
    exact Inline.S8R236J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job36.block.oscillation=Inline.S8R236J36.fee from by decide +kernel]
    exact Inline.S8R236J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job37.block.oscillation=Inline.S8R236J37.fee from by decide +kernel]
    exact Inline.S8R236J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job38.block.oscillation=Inline.S8R236J38.fee from by decide +kernel]
    exact Inline.S8R236J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job39.block.oscillation=Inline.S8R236J39.fee from by decide +kernel]
    exact Inline.S8R236J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job40.block.oscillation=Inline.S8R236J40.fee from by decide +kernel]
    exact Inline.S8R236J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job41.block.oscillation=Inline.S8R236J41.fee from by decide +kernel]
    exact Inline.S8R236J41.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded236.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded236.job42.block.oscillation=Inline.S8R236J42.fee from by decide +kernel]
    exact Inline.S8R236J42.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R236Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R236Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R236Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R236Funded
