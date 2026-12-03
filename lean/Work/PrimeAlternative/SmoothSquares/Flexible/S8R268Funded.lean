import S8.RealRows.Funded268
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.S8R268G54
import PrimeAlternative.SmoothSquares.GEPhysical
import S8.RealRows.ActualS8Row268
import PrimeAlternative.SmoothSquares.Direct
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J55
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job55
abbrev fee : ℚ := (3417071/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[55]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (272/1:ℚ) (5013761397666666666666675388481/115684000000000000000000200000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (272/1:ℚ) (5013761397666666666666675388481/115684000000000000000000200000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J55
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J56
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job56
abbrev fee : ℚ := (166848779539557/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[56]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) (272/1:ℚ) (9881750515666666666666683865187/231368000000000000000000400000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) (272/1:ℚ) (9881750515666666666666683865187/231368000000000000000000400000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J56
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J57
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job57
abbrev fee : ℚ := (6940127/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[57]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (272/1:ℚ) (272166246111111111111111585017/6426888888888888888888900000:ℚ) (536791/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (272/1:ℚ) (272166246111111111111111585017/6426888888888888888888900000:ℚ) (536791/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J57
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J58
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job58
abbrev fee : ℚ := (680534075950011/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[58]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) (272/1:ℚ) (9652212580333333333333350148837/231368000000000000000000400000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) (272/1:ℚ) (9652212580333333333333350148837/231368000000000000000000400000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J58
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J59
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job59
abbrev fee : ℚ := (3531491/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[59]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) (272/1:ℚ) (4784223462333333333333341672131/115684000000000000000000200000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) (272/1:ℚ) (4784223462333333333333341672131/115684000000000000000000200000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J59
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J60
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job60
abbrev fee : ℚ := (695836386878689/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[60]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (272/1:ℚ) (3140891548333333333333338810829/77122666666666666666666800000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (272/1:ℚ) (3140891548333333333333338810829/77122666666666666666666800000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J60
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J61
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job61
abbrev fee : ℚ := (352789581246659/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[61]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (272/1:ℚ) (1155737381666666666666668683389/28921000000000000000000050000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (272/1:ℚ) (1155737381666666666666668683389/28921000000000000000000050000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J61
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J62
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job62
abbrev fee : ℚ := (718087073241551/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[62]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (272/1:ℚ) (9069123461666666666666682501737/231368000000000000000000400000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (272/1:ℚ) (9069123461666666666666682501737/231368000000000000000000400000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J62
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J63
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job63
abbrev fee : ℚ := (184058061763429/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[63]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (272/1:ℚ) (1482057978333333333333335922727/38561333333333333333333400000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (272/1:ℚ) (1482057978333333333333335922727/38561333333333333333333400000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J63
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J64
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job64
abbrev fee : ℚ := (383125849248231/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[64]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (272/1:ℚ) (235556007522522522522522934351/6253189189189189189189200000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (272/1:ℚ) (235556007522522522522522934351/6253189189189189189189200000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J64
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J65
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job65
abbrev fee : ℚ := (138803996190727/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[65]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (272/1:ℚ) (2134699171666666666666670401403/57842000000000000000000100000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (272/1:ℚ) (2134699171666666666666670401403/57842000000000000000000100000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J65
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J66
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job66
abbrev fee : ℚ := (78733169558033/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[66]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (272/1:ℚ) (103234828333333333333333514077/2856395061728395061728400000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (272/1:ℚ) (103234828333333333333333514077/2856395061728395061728400000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J66
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J67
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job67
abbrev fee : ℚ := (32268857207683/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[67]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (272/1:ℚ) (4092622751666666666666673837431/115684000000000000000000200000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (272/1:ℚ) (4092622751666666666666673837431/115684000000000000000000200000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J67
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J68
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job68
abbrev fee : ℚ := (187875026686273/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[68]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (63537432518333333333333444779771/1850944000000000000000003200000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (63537432518333333333333444779771/1850944000000000000000003200000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J68
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J69
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job69
abbrev fee : ℚ := (151591464194507/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[69]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (272/1:ℚ) (2300860288333333333333337372473/68553481481481481481481600000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (272/1:ℚ) (2300860288333333333333337372473/68553481481481481481481600000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J69
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J70
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job70
abbrev fee : ℚ := (40198243356571/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[70]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (61416125418333333333333441195271/1850944000000000000000003200000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (61416125418333333333333441195271/1850944000000000000000003200000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J70
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J71
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job71
abbrev fee : ℚ := (184558824999221/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[71]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (60709023051666666666666773333771/1850944000000000000000003200000:ℚ) (5116261/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (60709023051666666666666773333771/1850944000000000000000003200000:ℚ) (5116261/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J71
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J72
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job72
abbrev fee : ℚ := (430457305853563/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[72]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (272/1:ℚ) (20000640228333333333333368490757/616981333333333333333334400000:ℚ) (10179407/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (272/1:ℚ) (20000640228333333333333368490757/616981333333333333333334400000:ℚ) (10179407/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J72
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J73
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job73
abbrev fee : ℚ := (418257459622109/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[73]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (59294818318333333333333437610771/1850944000000000000000003200000:ℚ) (1265889/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (272/1:ℚ) (59294818318333333333333437610771/1850944000000000000000003200000:ℚ) (1265889/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J73
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J74
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job74
abbrev fee : ℚ := (409995734337691/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[74]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (58587715951666666666666769749271/1850944000000000000000003200000:ℚ) (314863/3125000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (58587715951666666666666769749271/1850944000000000000000003200000:ℚ) (314863/3125000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J74
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J75
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job75
abbrev fee : ℚ := (101114565519073/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[75]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (272/1:ℚ) (19293537861666666666666700629257/616981333333333333333334400000:ℚ) (10024897/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (272/1:ℚ) (19293537861666666666666700629257/616981333333333333333334400000:ℚ) (10024897/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J75
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J76
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job76
abbrev fee : ℚ := (80164217333693/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[76]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (57173511218333333333333434026271/1850944000000000000000003200000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (272/1:ℚ) (57173511218333333333333434026271/1850944000000000000000003200000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J76
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J77
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job77
abbrev fee : ℚ := (21643776847161/40000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[77]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (272/1:ℚ) (56112857668333333333333432234021/1850944000000000000000003200000:ℚ) (12155689/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (272/1:ℚ) (56112857668333333333333432234021/1850944000000000000000003200000:ℚ) (12155689/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J77
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J78
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job78
abbrev fee : ℚ := (296901932763403/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[78]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (272/1:ℚ) (55405755301666666666666764372521/1850944000000000000000003200000:ℚ) (4926617/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (272/1:ℚ) (55405755301666666666666764372521/1850944000000000000000003200000:ℚ) (4926617/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J78
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J79
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job79
abbrev fee : ℚ := (179975713322497/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[79]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272/1:ℚ) (18232884311666666666666698837007/616981333333333333333334400000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272/1:ℚ) (18232884311666666666666698837007/616981333333333333333334400000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J79
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J80
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job80
abbrev fee : ℚ := (8735899848047/20000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[80]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (272/1:ℚ) (53991550568333333333333428649521/1850944000000000000000003200000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (272/1:ℚ) (53991550568333333333333428649521/1850944000000000000000003200000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J80
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J81
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job81
abbrev fee : ℚ := (595742824077689/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[81]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (272/1:ℚ) (52682870522333333333333426428471/1850944000000000000000003200000:ℚ) (9293/78125:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (272/1:ℚ) (52682870522333333333333426428471/1850944000000000000000003200000:ℚ) (9293/78125:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J81
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J82
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job82
abbrev fee : ℚ := (256405085753053/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[82]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (272/1:ℚ) (17089555263000000000000030235157/616981333333333333333334400000:ℚ) (2727729/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (272/1:ℚ) (17089555263000000000000030235157/616981333333333333333334400000:ℚ) (2727729/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J82
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J83
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job83
abbrev fee : ℚ := (147527912548067/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[83]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (272/1:ℚ) (50065510430333333333333421986371/1850944000000000000000003200000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (272/1:ℚ) (50065510430333333333333421986371/1850944000000000000000003200000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J83
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J84
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job84
abbrev fee : ℚ := (61149229430609/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[84]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) (272/1:ℚ) (1320604191126126126126128466683/50025513513513513513513600000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) (272/1:ℚ) (1320604191126126126126128466683/50025513513513513513513600000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J84
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J85
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job85
abbrev fee : ℚ := (335159400705589/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[85]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (272/1:ℚ) (5267908135222222222222231568819/205660444444444444444444800000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (272/1:ℚ) (5267908135222222222222231568819/205660444444444444444444800000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J85
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J86
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job86
abbrev fee : ℚ := (28259487618107/40000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[86]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (272/1:ℚ) (2938959265666666666666671884381/115684000000000000000000200000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (272/1:ℚ) (2938959265666666666666671884381/115684000000000000000000200000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J86
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J87
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job87
abbrev fee : ℚ := (616810714066763/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[87]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (272/1:ℚ) (45643417300333333333333414465621/1850944000000000000000003200000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (272/1:ℚ) (45643417300333333333333414465621/1850944000000000000000003200000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J87
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J88
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job88
abbrev fee : ℚ := (130256199896523/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[88]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) (272/1:ℚ) (11101497039666666666666686426999/462736000000000000000000800000:ℚ) (12335191/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) (272/1:ℚ) (11101497039666666666666686426999/462736000000000000000000800000:ℚ) (12335191/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J88
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J89
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job89
abbrev fee : ℚ := (472287/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[89]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) (272/1:ℚ) (434527852333333333333334108501/19280666666666666666666700000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) (272/1:ℚ) (434527852333333333333334108501/19280666666666666666666700000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J89
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J90
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job90
abbrev fee : ℚ := (1351023/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[90]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) (272/1:ℚ) (2313673681000000000000004129947/102830222222222222222222400000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) (272/1:ℚ) (2313673681000000000000004129947/102830222222222222222222400000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J90
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J96
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job96
abbrev fee : ℚ := (663183/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (11103765666666666666666686681/80207573333333333333333472000:ℚ) (11103765666666666666666686681/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[96]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(35554089/100000000:ℚ)),
  (1,(67543817/50000000:ℚ)),
  (2,(310470401/100000000:ℚ)),
  (2,(610049643/100000000:ℚ)),
  (2,(1124266397/100000000:ℚ)),
  (2,(997628941/50000000:ℚ)),
  (2,(1732450903/50000000:ℚ)),
  (2,(148481529/2500000:ℚ)),
  (4,(9522726199/100000000:ℚ)),
  (4,(14780679439/100000000:ℚ)),
  (4,(5719921273/25000000:ℚ)),
  (4,(8840101977/25000000:ℚ)),
  (4,(54736108069/100000000:ℚ)),
  (4,(84571078933/100000000:ℚ)),
  (4,(8159192563/6250000:ℚ)),
  (4,(100712076771/50000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ)),
  (0,(4275756149/2000000:ℚ))],(4275756149/2000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 5 r adjusted (11103765666666666666666686681/80207573333333333333333472000:ℚ) (11103765666666666666666686681/80207573333333333333333472000:ℚ) (268/1:ℚ) (272/1:ℚ) (743952299666666666666668007627/38561333333333333333333400000:ℚ) (7239477/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  intro n hn hc
  have lower : (((268/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(268/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((272/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 5 pe r row.1 row.2 adjusted (11103765666666666666666686681/80207573333333333333333472000:ℚ) (11103765666666666666666686681/80207573333333333333333472000:ℚ) (268/1:ℚ) (272/1:ℚ) (743952299666666666666668007627/38561333333333333333333400000:ℚ) (7239477/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J96
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J97
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job97
abbrev fee : ℚ := (385198715485251/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(9324957/25000000:ℚ)),
  (1,(70860281/50000000:ℚ)),
  (2,(162857393/50000000:ℚ)),
  (2,(640003649/100000000:ℚ)),
  (2,(47178757/4000000:ℚ)),
  (2,(2093226903/100000000:ℚ)),
  (2,(3635031713/100000000:ℚ)),
  (2,(97357569/1562500:ℚ)),
  (4,(4995150463/50000000:ℚ)),
  (4,(15506424569/100000000:ℚ)),
  (4,(375048421/1562500:ℚ)),
  (4,(9274159219/25000000:ℚ)),
  (4,(2296303967/4000000:ℚ)),
  (4,(88686346847/100000000:ℚ)),
  (4,(68445020433/50000000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ)),
  (0,(24222927537/12500000:ℚ))],(24222927537/12500000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 4 r adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (268/1:ℚ) (272/1:ℚ) (953680077000000000000001724111/51415111111111111111111200000:ℚ) (7126223/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  intro n hn hc
  have lower : (((268/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(268/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((272/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (268/1:ℚ) (272/1:ℚ) (953680077000000000000001724111/51415111111111111111111200000:ℚ) (7126223/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J97
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J98
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job98
abbrev fee : ℚ := (4359051/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(41177531/100000000:ℚ)),
  (1,(156453883/100000000:ℚ)),
  (2,(89894053/25000000:ℚ)),
  (2,(22079333/3125000:ℚ)),
  (2,(651043467/50000000:ℚ)),
  (2,(1155419759/50000000:ℚ)),
  (2,(802586181/20000000:ℚ)),
  (2,(343932469/5000000:ℚ)),
  (4,(1102889617/10000000:ℚ)),
  (4,(17118477993/100000000:ℚ)),
  (4,(26498469663/100000000:ℚ)),
  (4,(8190643293/20000000:ℚ)),
  (4,(63343424307/100000000:ℚ)),
  (4,(6261217/6400:ℚ)),
  (4,(7549339141/5000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ)),
  (0,(159040327787/100000000:ℚ))],(159040327787/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) (268/1:ℚ) (272/1:ℚ) (7919536389666666666666681050249/462736000000000000000000800000:ℚ) (3522343/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  intro n hn hc
  have lower : (((268/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(268/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((272/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) (268/1:ℚ) (272/1:ℚ) (7919536389666666666666681050249/462736000000000000000000800000:ℚ) (3522343/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R268J98
end
namespace PrimeAlternative.SmoothSquares.Flexible.R268Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded268.plan
abbrev r:=ClosedCusp.Funded268.r
def slots : List ℕ := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 96, 97, 98]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job54.block.oscillation=S8R268J54.fee from by decide +kernel]
    exact S8R268J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job55.block.oscillation=Inline.S8R268J55.fee from by decide +kernel]
    exact Inline.S8R268J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job56.block.oscillation=Inline.S8R268J56.fee from by decide +kernel]
    exact Inline.S8R268J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job57.block.oscillation=Inline.S8R268J57.fee from by decide +kernel]
    exact Inline.S8R268J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job58.block.oscillation=Inline.S8R268J58.fee from by decide +kernel]
    exact Inline.S8R268J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job59.block.oscillation=Inline.S8R268J59.fee from by decide +kernel]
    exact Inline.S8R268J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job60.block.oscillation=Inline.S8R268J60.fee from by decide +kernel]
    exact Inline.S8R268J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job61.block.oscillation=Inline.S8R268J61.fee from by decide +kernel]
    exact Inline.S8R268J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job62.block.oscillation=Inline.S8R268J62.fee from by decide +kernel]
    exact Inline.S8R268J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job63.block.oscillation=Inline.S8R268J63.fee from by decide +kernel]
    exact Inline.S8R268J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job64.block.oscillation=Inline.S8R268J64.fee from by decide +kernel]
    exact Inline.S8R268J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job65.block.oscillation=Inline.S8R268J65.fee from by decide +kernel]
    exact Inline.S8R268J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job66.block.oscillation=Inline.S8R268J66.fee from by decide +kernel]
    exact Inline.S8R268J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job67.block.oscillation=Inline.S8R268J67.fee from by decide +kernel]
    exact Inline.S8R268J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job68.block.oscillation=Inline.S8R268J68.fee from by decide +kernel]
    exact Inline.S8R268J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job69.block.oscillation=Inline.S8R268J69.fee from by decide +kernel]
    exact Inline.S8R268J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job70.block.oscillation=Inline.S8R268J70.fee from by decide +kernel]
    exact Inline.S8R268J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job71.block.oscillation=Inline.S8R268J71.fee from by decide +kernel]
    exact Inline.S8R268J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job72.block.oscillation=Inline.S8R268J72.fee from by decide +kernel]
    exact Inline.S8R268J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job73.block.oscillation=Inline.S8R268J73.fee from by decide +kernel]
    exact Inline.S8R268J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job74.block.oscillation=Inline.S8R268J74.fee from by decide +kernel]
    exact Inline.S8R268J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job75.block.oscillation=Inline.S8R268J75.fee from by decide +kernel]
    exact Inline.S8R268J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job76.block.oscillation=Inline.S8R268J76.fee from by decide +kernel]
    exact Inline.S8R268J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job77.block.oscillation=Inline.S8R268J77.fee from by decide +kernel]
    exact Inline.S8R268J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job78.block.oscillation=Inline.S8R268J78.fee from by decide +kernel]
    exact Inline.S8R268J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job79.block.oscillation=Inline.S8R268J79.fee from by decide +kernel]
    exact Inline.S8R268J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job80.block.oscillation=Inline.S8R268J80.fee from by decide +kernel]
    exact Inline.S8R268J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job81.block.oscillation=Inline.S8R268J81.fee from by decide +kernel]
    exact Inline.S8R268J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job82.block.oscillation=Inline.S8R268J82.fee from by decide +kernel]
    exact Inline.S8R268J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job83.block.oscillation=Inline.S8R268J83.fee from by decide +kernel]
    exact Inline.S8R268J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job84.block.oscillation=Inline.S8R268J84.fee from by decide +kernel]
    exact Inline.S8R268J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job85.block.oscillation=Inline.S8R268J85.fee from by decide +kernel]
    exact Inline.S8R268J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job86.block.oscillation=Inline.S8R268J86.fee from by decide +kernel]
    exact Inline.S8R268J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job87.block.oscillation=Inline.S8R268J87.fee from by decide +kernel]
    exact Inline.S8R268J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job88.block.oscillation=Inline.S8R268J88.fee from by decide +kernel]
    exact Inline.S8R268J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job89.block.oscillation=Inline.S8R268J89.fee from by decide +kernel]
    exact Inline.S8R268J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job90.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job90.block.oscillation=Inline.S8R268J90.fee from by decide +kernel]
    exact Inline.S8R268J90.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job96.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job96.block.oscillation=Inline.S8R268J96.fee from by decide +kernel]
    exact Inline.S8R268J96.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job97.block.oscillation=Inline.S8R268J97.fee from by decide +kernel]
    exact Inline.S8R268J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded268.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded268.job98.block.oscillation=Inline.S8R268J98.fee from by decide +kernel]
    exact Inline.S8R268J98.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R268Funded
