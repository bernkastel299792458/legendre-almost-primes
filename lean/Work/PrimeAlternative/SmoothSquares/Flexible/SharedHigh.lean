import S8.RealRows.Funded272
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.Range
import S8.RealRows.ActualS8Row272
import PrimeAlternative.SmoothSquares.GEPhysical
import PrimeAlternative.SmoothSquares.Direct
import S8.RealRows.Funded265
import S8.RealRows.ActualS8Row265
import S8.RealRows.Funded258
import S8.RealRows.ActualS8Row258
import S8.RealRows.Funded254
import PrimeAlternative.SmoothSquares.Flexible.Share
import S8.RealRows.ActualS8Row254
import S8.RealRows.Funded247
import S8.RealRows.ActualS8Row247
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J54
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job54
abbrev fee : ℚ := (839805507952529/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[54]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) (279/1:ℚ) (860427941666666666666668162729/19280666666666666666666700000:ℚ) (17991861/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) (279/1:ℚ) (860427941666666666666668162729/19280666666666666666666700000:ℚ) (17991861/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J54
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J55
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job55
abbrev fee : ℚ := (347275348543661/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[55]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (279/1:ℚ) (1272148414333333333333335546331/28921000000000000000000050000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (279/1:ℚ) (1272148414333333333333335546331/28921000000000000000000050000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J55
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J56
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job56
abbrev fee : ℚ := (140417476925513/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[56]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) (279/1:ℚ) (2515176344333333333333337710737/57842000000000000000000100000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) (279/1:ℚ) (2515176344333333333333337710737/57842000000000000000000100000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J56
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J57
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job57
abbrev fee : ℚ := (710003429384613/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[57]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (279/1:ℚ) (69057107222222222222222342467/1606722222222222222222225000:ℚ) (536791/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (279/1:ℚ) (69057107222222222222222342467/1606722222222222222222225000:ℚ) (536791/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J57
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J58
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job58
abbrev fee : ℚ := (359171463570083/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[58]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) (279/1:ℚ) (2456935375666666666666670946887/57842000000000000000000100000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) (279/1:ℚ) (2456935375666666666666670946887/57842000000000000000000100000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J58
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J59
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job59
abbrev fee : ℚ := (727220522360777/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[59]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) (279/1:ℚ) (1213907445666666666666668782481/28921000000000000000000050000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (71406320333333333333333457793/240622720000000000000000416000:ℚ) (71406320333333333333333457793/240622720000000000000000416000:ℚ) (279/1:ℚ) (1213907445666666666666668782481/28921000000000000000000050000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J59
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J60
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job60
abbrev fee : ℚ := (23033354651391/31250000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[60]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (279/1:ℚ) (796942631666666666666668056479/19280666666666666666666700000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (279/1:ℚ) (796942631666666666666668056479/19280666666666666666666700000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J60
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J61
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job61
abbrev fee : ℚ := (76605906659441/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[61]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (279/1:ℚ) (293246798333333333333333845039/7230250000000000000000012500:ℚ) (3249121/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (279/1:ℚ) (293246798333333333333333845039/7230250000000000000000012500:ℚ) (3249121/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J61
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J62
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job62
abbrev fee : ℚ := (312307764045751/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[62]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (279/1:ℚ) (2301120878333333333333337351187/57842000000000000000000100000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (279/1:ℚ) (2301120878333333333333337351187/57842000000000000000000100000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J62
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J63
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job63
abbrev fee : ℚ := (641173288922739/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[63]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (279/1:ℚ) (376044561666666666666667323677/9640333333333333333333350000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (279/1:ℚ) (376044561666666666666667323677/9640333333333333333333350000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J63
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J64
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job64
abbrev fee : ℚ := (16697422612779/25000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[64]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (279/1:ℚ) (59767942207207207207207311701/1563297297297297297297300000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (279/1:ℚ) (59767942207207207207207311701/1563297297297297297297300000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J64
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J65
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job65
abbrev fee : ℚ := (5598386086509/7812500000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[65]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (279/1:ℚ) (541640088333333333333334280953/14460500000000000000000025000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (279/1:ℚ) (541640088333333333333334280953/14460500000000000000000025000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J65
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J66
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job66
abbrev fee : ℚ := (545668853811829/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[66]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (279/1:ℚ) (26193911666666666666666712527/714098765432098765432100000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (279/1:ℚ) (26193911666666666666666712527/714098765432098765432100000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J66
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J67
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job67
abbrev fee : ℚ := (279125331437893/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[67]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (279/1:ℚ) (1038426668333333333333335152781/28921000000000000000000050000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (279/1:ℚ) (1038426668333333333333335152781/28921000000000000000000050000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J67
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J68
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job68
abbrev fee : ℚ := (96570377243761/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[68]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (16121438101666666666666694944121/462736000000000000000000800000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (16121438101666666666666694944121/462736000000000000000000800000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J68
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J69
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job69
abbrev fee : ℚ := (5241807541199/10000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[69]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (279/1:ℚ) (583800371666666666666667691523/17138370370370370370370400000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (279/1:ℚ) (583800371666666666666667691523/17138370370370370370370400000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J69
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J70
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job70
abbrev fee : ℚ := (67531874081373/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[70]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15583196001666666666666694034621/462736000000000000000000800000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15583196001666666666666694034621/462736000000000000000000800000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J70
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J71
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job71
abbrev fee : ℚ := (319065874984533/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[71]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15403781968333333333333360398121/462736000000000000000000800000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15403781968333333333333360398121/462736000000000000000000800000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J71
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J72
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job72
abbrev fee : ℚ := (373354194091/1000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[72]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (279/1:ℚ) (5074789311666666666666675587207/154245333333333333333333600000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (279/1:ℚ) (5074789311666666666666675587207/154245333333333333333333600000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J72
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J73
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job73
abbrev fee : ℚ := (362906475459737/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[73]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15044953901666666666666693125121/462736000000000000000000800000:ℚ) (1265889/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (279/1:ℚ) (15044953901666666666666693125121/462736000000000000000000800000:ℚ) (1265889/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J73
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J74
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job74
abbrev fee : ℚ := (355861003168637/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[74]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14865539868333333333333359488621/462736000000000000000000800000:ℚ) (314863/3125000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14865539868333333333333359488621/462736000000000000000000800000:ℚ) (314863/3125000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J74
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J75
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job75
abbrev fee : ℚ := (351154713224351/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[75]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4895375278333333333333341950707/154245333333333333333333600000:ℚ) (10024897/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4895375278333333333333341950707/154245333333333333333333600000:ℚ) (10024897/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J75
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J76
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job76
abbrev fee : ℚ := (2784565889113/8000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[76]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14506711801666666666666692215621/462736000000000000000000800000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14506711801666666666666692215621/462736000000000000000000800000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J76
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J77
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job77
abbrev fee : ℚ := (69225212494357/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (853887885666666666666668170913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[77]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (853887885666666666666668170913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (279/1:ℚ) (14327297768333333333333358579121/462736000000000000000000800000:ℚ) (2481429/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (853887885666666666666668170913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (279/1:ℚ) (14327297768333333333333358579121/462736000000000000000000800000:ℚ) (2481429/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J77
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J78
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job78
abbrev fee : ℚ := (469578161402577/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64181180589743589743589856751/296151040000000000000000512000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[78]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (64181180589743589743589856751/296151040000000000000000512000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14058176718333333333333358124371/462736000000000000000000800000:ℚ) (12096287/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (64181180589743589743589856751/296151040000000000000000512000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (279/1:ℚ) (14058176718333333333333358124371/462736000000000000000000800000:ℚ) (12096287/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J78
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J79
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job79
abbrev fee : ℚ := (2438965465703/7812500000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[79]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4626254228333333333333341495957/154245333333333333333333600000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4626254228333333333333341495957/154245333333333333333333600000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J79
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J80
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job80
abbrev fee : ℚ := (379959360820137/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[80]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13699348651666666666666690851371/462736000000000000000000800000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13699348651666666666666690851371/462736000000000000000000800000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J80
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J81
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job81
abbrev fee : ℚ := (103789298063361/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[81]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13367295505666666666666690287821/462736000000000000000000800000:ℚ) (9293/78125:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13367295505666666666666690287821/462736000000000000000000800000:ℚ) (9293/78125:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J81
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J82
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job82
abbrev fee : ℚ := (512004107507857/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[82]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13187881472333333333333356651321/462736000000000000000000800000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (279/1:ℚ) (13187881472333333333333356651321/462736000000000000000000800000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J82
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J83
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job83
abbrev fee : ℚ := (128389804230857/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[83]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4315178447666666666666674302007/154245333333333333333333600000:ℚ) (150007/1562500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (279/1:ℚ) (4315178447666666666666674302007/154245333333333333333333600000:ℚ) (150007/1562500:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J83
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J84
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job84
abbrev fee : ℚ := (515413747328773/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[84]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (279/1:ℚ) (12703189213666666666666689160721/462736000000000000000000800000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (279/1:ℚ) (12703189213666666666666689160721/462736000000000000000000800000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J84
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J85
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job85
abbrev fee : ℚ := (21296731297489/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[85]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) (279/1:ℚ) (335078675360360360360360954233/12506378378378378378378400000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (19710510315315315315315350249/104053068108108108108108288000:ℚ) (19710510315315315315315350249/104053068108108108108108288000:ℚ) (279/1:ℚ) (335078675360360360360360954233/12506378378378378378378400000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J85
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J86
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job86
abbrev fee : ℚ := (72508395855411/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[86]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (279/1:ℚ) (1336633407444444444444446815969/51415111111111111111111200000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (279/1:ℚ) (1336633407444444444444446815969/51415111111111111111111200000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J86
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J87
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job87
abbrev fee : ℚ := (61724897869041/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[87]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (279/1:ℚ) (745706082333333333333334657231/28921000000000000000000050000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (279/1:ℚ) (745706082333333333333334657231/28921000000000000000000050000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J87
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J88
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job88
abbrev fee : ℚ := (107518455677101/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[88]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (279/1:ℚ) (11581165583666666666666687252471/462736000000000000000000800000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (279/1:ℚ) (11581165583666666666666687252471/462736000000000000000000800000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J88
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J89
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job89
abbrev fee : ℚ := (58488866895369/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[89]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (279/1:ℚ) (11401751550333333333333353615971/462736000000000000000000800000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (279/1:ℚ) (11401751550333333333333353615971/462736000000000000000000800000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J89
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J90
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job90
abbrev fee : ℚ := (919669163791281/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[90]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) (279/1:ℚ) (114842134333333333333333537951/4820166666666666666666675000:ℚ) (614097/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) (279/1:ℚ) (114842134333333333333333537951/4820166666666666666666675000:ℚ) (614097/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J90
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J91
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job91
abbrev fee : ℚ := (2939507/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[91]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) (279/1:ℚ) (587051531000000000000001047897/25707555555555555555555600000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (34532443000000000000000061641/213886862222222222222222592000:ℚ) (34532443000000000000000061641/213886862222222222222222592000:ℚ) (279/1:ℚ) (587051531000000000000001047897/25707555555555555555555600000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J91
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J92
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job92
abbrev fee : ℚ := (674551/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (298111327666666666666667199719/1924981760000000000000003328000:ℚ) (298111327666666666666667199719/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[92]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (298111327666666666666667199719/1924981760000000000000003328000:ℚ) (298111327666666666666667199719/1924981760000000000000003328000:ℚ) (279/1:ℚ) (5067892570333333333333342395223/231368000000000000000000400000:ℚ) (183157/2000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (298111327666666666666667199719/1924981760000000000000003328000:ℚ) (298111327666666666666667199719/1924981760000000000000003328000:ℚ) (279/1:ℚ) (5067892570333333333333342395223/231368000000000000000000400000:ℚ) (183157/2000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J92
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J96
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job96
abbrev fee : ℚ := (12478638107083/10000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (67872827666666666666666788811/481245440000000000000000832000:ℚ) (67872827666666666666666788811/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[96]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(17214991/50000000:ℚ)),
  (1,(65408297/50000000:ℚ)),
  (2,(150327159/50000000:ℚ)),
  (2,(590761821/100000000:ℚ)),
  (2,(272180171/25000000:ℚ)),
  (2,(1932174199/100000000:ℚ)),
  (2,(838838169/25000000:ℚ)),
  (2,(359467543/6250000:ℚ)),
  (4,(2305412001/25000000:ℚ)),
  (4,(14313361553/100000000:ℚ)),
  (4,(22156302509/100000000:ℚ)),
  (4,(17121212361/50000000:ℚ)),
  (4,(53019103877/100000000:ℚ)),
  (4,(40964309407/50000000:ℚ)),
  (4,(126476108707/100000000:ℚ)),
  (4,(195149139589/100000000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ)),
  (0,(7466671209/3125000:ℚ))],(7466671209/3125000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 5 r adjusted (67872827666666666666666788811/481245440000000000000000832000:ℚ) (67872827666666666666666788811/481245440000000000000000832000:ℚ) (272/1:ℚ) (279/1:ℚ) (1153838070333333333333335409787/57842000000000000000000100000:ℚ) (3621949/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  intro n hn hc
  have lower : (((272/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(272/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((279/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 5 pe r row.1 row.2 adjusted (67872827666666666666666788811/481245440000000000000000832000:ℚ) (67872827666666666666666788811/481245440000000000000000832000:ℚ) (272/1:ℚ) (279/1:ℚ) (1153838070333333333333335409787/57842000000000000000000100000:ℚ) (3621949/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J96
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J97
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job97
abbrev fee : ℚ := (621633489680493/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10949520333333333333333353081/80207573333333333333333472000:ℚ) (10949520333333333333333353081/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(17907637/50000000:ℚ)),
  (1,(17010001/12500000:ℚ)),
  (2,(312751163/100000000:ℚ)),
  (2,(15363279/2500000:ℚ)),
  (2,(1132525427/100000000:ℚ)),
  (2,(2009915347/100000000:ℚ)),
  (2,(3490355497/100000000:ℚ)),
  (2,(5982891867/100000000:ℚ)),
  (4,(9592681579/100000000:ℚ)),
  (4,(1861157567/12500000:ℚ)),
  (4,(1440485169/6250000:ℚ)),
  (4,(8905042697/25000000:ℚ)),
  (4,(55138545877/100000000:ℚ)),
  (4,(17038626597/20000000:ℚ)),
  (4,(65753753421/50000000:ℚ)),
  (4,(40581234223/20000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ)),
  (0,(220019567617/100000000:ℚ))],(220019567617/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (10949520333333333333333353081/80207573333333333333333472000:ℚ) (10949520333333333333333353081/80207573333333333333333472000:ℚ) (272/1:ℚ) (279/1:ℚ) (186141845666666666666667002377/9640333333333333333333350000:ℚ) (3564393/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  intro n hn hc
  have lower : (((272/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(272/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((279/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (10949520333333333333333353081/80207573333333333333333472000:ℚ) (10949520333333333333333353081/80207573333333333333333472000:ℚ) (272/1:ℚ) (279/1:ℚ) (186141845666666666666667002377/9640333333333333333333350000:ℚ) (3564393/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J97
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J98
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job98
abbrev fee : ℚ := (650676717498463/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(461697/1250000:ℚ)),
  (1,(140337289/100000000:ℚ)),
  (2,(40316953/12500000:ℚ)),
  (2,(39609803/6250000:ℚ)),
  (2,(583978317/50000000:ℚ)),
  (2,(2072795813/100000000:ℚ)),
  (2,(3599551727/100000000:ℚ)),
  (2,(246802697/4000000:ℚ)),
  (4,(4946394941/50000000:ℚ)),
  (4,(7677536503/50000000:ℚ)),
  (4,(11884407493/50000000:ℚ)),
  (4,(36734552507/100000000:ℚ)),
  (4,(11370625569/20000000:ℚ)),
  (4,(43917136311/50000000:ℚ)),
  (4,(8473644061/6250000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ)),
  (0,(206455821359/100000000:ℚ))],(206455821359/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 4 r adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (272/1:ℚ) (279/1:ℚ) (241978527000000000000000437461/12853777777777777777777800000:ℚ) (7073251/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  intro n hn hc
  have lower : (((272/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(272/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((279/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (272/1:ℚ) (279/1:ℚ) (241978527000000000000000437461/12853777777777777777777800000:ℚ) (7073251/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J98
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J99
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job99
abbrev fee : ℚ := (8906791/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(38527209/100000000:ℚ)),
  (1,(29276799/20000000:ℚ)),
  (2,(336432701/100000000:ℚ)),
  (2,(661063499/100000000:ℚ)),
  (2,(609140163/50000000:ℚ)),
  (2,(2162106267/100000000:ℚ)),
  (2,(11733267/312500:ℚ)),
  (2,(3217958413/50000000:ℚ)),
  (4,(644940003/6250000:ℚ)),
  (4,(3203335261/20000000:ℚ)),
  (4,(1549558799/6250000:ℚ)),
  (4,(1915866621/5000000:ℚ)),
  (4,(1852774227/3125000:ℚ)),
  (4,(91586442213/100000000:ℚ)),
  (4,(141361770579/100000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ)),
  (0,(37887067713/20000000:ℚ))],(37887067713/20000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) (272/1:ℚ) (279/1:ℚ) (2103832750333333333333337146099/115684000000000000000000200000:ℚ) (6992329/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  intro n hn hc
  have lower : (((272/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(272/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((279/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) (272/1:ℚ) (279/1:ℚ) (2103832750333333333333337146099/115684000000000000000000200000:ℚ) (6992329/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J99
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J100
abbrev r := ClosedCusp.ActualS8Row272.row
abbrev job := ClosedCusp.ActualS8Row272.job100
abbrev fee : ℚ := (2812681/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (112925152333333333333333539097/962490880000000000000001664000:ℚ) (112925152333333333333333539097/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row272.plan.jobs[100]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(21563891/50000000:ℚ)),
  (1,(10241491/6250000:ℚ)),
  (2,(376606471/100000000:ℚ)),
  (2,(370000881/50000000:ℚ)),
  (2,(10654347/781250:ℚ)),
  (2,(2420285571/100000000:ℚ)),
  (2,(4202991463/100000000:ℚ)),
  (2,(3602218093/50000000:ℚ)),
  (4,(11551247093/100000000:ℚ)),
  (4,(8964621939/50000000:ℚ)),
  (4,(5550698201/20000000:ℚ)),
  (4,(42892843973/100000000:ℚ)),
  (4,(66331906293/100000000:ℚ)),
  (4,(102438200697/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ)),
  (0,(151431191379/100000000:ℚ))],(151431191379/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (112925152333333333333333539097/962490880000000000000001664000:ℚ) (112925152333333333333333539097/962490880000000000000001664000:ℚ) (272/1:ℚ) (279/1:ℚ) (1919727589666666666666670164649/115684000000000000000000200000:ℚ) (69399/1000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 49
  intro n hn hc
  have lower : (((272/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(272/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((279/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (112925152333333333333333539097/962490880000000000000001664000:ℚ) (112925152333333333333333539097/962490880000000000000001664000:ℚ) (272/1:ℚ) (279/1:ℚ) (1919727589666666666666670164649/115684000000000000000000200000:ℚ) (69399/1000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R272J100
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R272Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded272.plan
abbrev r:=ClosedCusp.Funded272.r
def slots : List ℕ := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 96, 97, 98, 99, 100]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job54.block.oscillation=Inline.S8R272J54.fee from by decide +kernel]
    exact Inline.S8R272J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job55.block.oscillation=Inline.S8R272J55.fee from by decide +kernel]
    exact Inline.S8R272J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job56.block.oscillation=Inline.S8R272J56.fee from by decide +kernel]
    exact Inline.S8R272J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job57.block.oscillation=Inline.S8R272J57.fee from by decide +kernel]
    exact Inline.S8R272J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job58.block.oscillation=Inline.S8R272J58.fee from by decide +kernel]
    exact Inline.S8R272J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job59.block.oscillation=Inline.S8R272J59.fee from by decide +kernel]
    exact Inline.S8R272J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job60.block.oscillation=Inline.S8R272J60.fee from by decide +kernel]
    exact Inline.S8R272J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job61.block.oscillation=Inline.S8R272J61.fee from by decide +kernel]
    exact Inline.S8R272J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job62.block.oscillation=Inline.S8R272J62.fee from by decide +kernel]
    exact Inline.S8R272J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job63.block.oscillation=Inline.S8R272J63.fee from by decide +kernel]
    exact Inline.S8R272J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job64.block.oscillation=Inline.S8R272J64.fee from by decide +kernel]
    exact Inline.S8R272J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job65.block.oscillation=Inline.S8R272J65.fee from by decide +kernel]
    exact Inline.S8R272J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job66.block.oscillation=Inline.S8R272J66.fee from by decide +kernel]
    exact Inline.S8R272J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job67.block.oscillation=Inline.S8R272J67.fee from by decide +kernel]
    exact Inline.S8R272J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job68.block.oscillation=Inline.S8R272J68.fee from by decide +kernel]
    exact Inline.S8R272J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job69.block.oscillation=Inline.S8R272J69.fee from by decide +kernel]
    exact Inline.S8R272J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job70.block.oscillation=Inline.S8R272J70.fee from by decide +kernel]
    exact Inline.S8R272J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job71.block.oscillation=Inline.S8R272J71.fee from by decide +kernel]
    exact Inline.S8R272J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job72.block.oscillation=Inline.S8R272J72.fee from by decide +kernel]
    exact Inline.S8R272J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job73.block.oscillation=Inline.S8R272J73.fee from by decide +kernel]
    exact Inline.S8R272J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job74.block.oscillation=Inline.S8R272J74.fee from by decide +kernel]
    exact Inline.S8R272J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job75.block.oscillation=Inline.S8R272J75.fee from by decide +kernel]
    exact Inline.S8R272J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job76.block.oscillation=Inline.S8R272J76.fee from by decide +kernel]
    exact Inline.S8R272J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job77.block.oscillation=Inline.S8R272J77.fee from by decide +kernel]
    exact Inline.S8R272J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job78.block.oscillation=Inline.S8R272J78.fee from by decide +kernel]
    exact Inline.S8R272J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job79.block.oscillation=Inline.S8R272J79.fee from by decide +kernel]
    exact Inline.S8R272J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job80.block.oscillation=Inline.S8R272J80.fee from by decide +kernel]
    exact Inline.S8R272J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job81.block.oscillation=Inline.S8R272J81.fee from by decide +kernel]
    exact Inline.S8R272J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job82.block.oscillation=Inline.S8R272J82.fee from by decide +kernel]
    exact Inline.S8R272J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job83.block.oscillation=Inline.S8R272J83.fee from by decide +kernel]
    exact Inline.S8R272J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job84.block.oscillation=Inline.S8R272J84.fee from by decide +kernel]
    exact Inline.S8R272J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job85.block.oscillation=Inline.S8R272J85.fee from by decide +kernel]
    exact Inline.S8R272J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job86.block.oscillation=Inline.S8R272J86.fee from by decide +kernel]
    exact Inline.S8R272J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job87.block.oscillation=Inline.S8R272J87.fee from by decide +kernel]
    exact Inline.S8R272J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job88.block.oscillation=Inline.S8R272J88.fee from by decide +kernel]
    exact Inline.S8R272J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job89.block.oscillation=Inline.S8R272J89.fee from by decide +kernel]
    exact Inline.S8R272J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job90.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job90.block.oscillation=Inline.S8R272J90.fee from by decide +kernel]
    exact Inline.S8R272J90.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job91.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job91.block.oscillation=Inline.S8R272J91.fee from by decide +kernel]
    exact Inline.S8R272J91.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job92.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job92.block.oscillation=Inline.S8R272J92.fee from by decide +kernel]
    exact Inline.S8R272J92.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job96.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job96.block.oscillation=Inline.S8R272J96.fee from by decide +kernel]
    exact Inline.S8R272J96.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job97.block.oscillation=Inline.S8R272J97.fee from by decide +kernel]
    exact Inline.S8R272J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job98.block.oscillation=Inline.S8R272J98.fee from by decide +kernel]
    exact Inline.S8R272J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job99.block.oscillation=Inline.S8R272J99.fee from by decide +kernel]
    exact Inline.S8R272J99.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded272.job100.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded272.job100.block.oscillation=Inline.S8R272J100.fee from by decide +kernel]
    exact Inline.S8R272J100.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R272Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R272Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R272Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R272Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J54
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job54
abbrev fee : ℚ := (6400961/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[54]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) (268/1:ℚ) (2666160636333333333333337969261/61698133333333333333333440000:ℚ) (4497987/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) (268/1:ℚ) (2666160636333333333333337969261/61698133333333333333333440000:ℚ) (4497987/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J54
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J55
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job55
abbrev fee : ℚ := (7817259/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[55]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (268/1:ℚ) (3966109762333333333333340232679/92547200000000000000000160000:ℚ) (17707589/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (74832259666666666666666796843/240622720000000000000000416000:ℚ) (74832259666666666666666796843/240622720000000000000000416000:ℚ) (268/1:ℚ) (3966109762333333333333340232679/92547200000000000000000160000:ℚ) (17707589/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J55
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J56
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job56
abbrev fee : ℚ := (811573/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[56]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) (268/1:ℚ) (7816907124333333333333346938133/185094400000000000000000320000:ℚ) (17436303/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (147488813666666666666666923361/481245440000000000000000832000:ℚ) (147488813666666666666666923361/481245440000000000000000832000:ℚ) (268/1:ℚ) (7816907124333333333333346938133/185094400000000000000000320000:ℚ) (17436303/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J56
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J57
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job57
abbrev fee : ℚ := (1983831/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[57]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (268/1:ℚ) (215295687222222222222222597103/5141511111111111111111120000:ℚ) (4294279/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4062182777777777777777784851/13367928888888888888888912000:ℚ) (4062182777777777777777784851/13367928888888888888888912000:ℚ) (268/1:ℚ) (215295687222222222222222597103/5141511111111111111111120000:ℚ) (4294279/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J57
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J58
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job58
abbrev fee : ℚ := (3299057/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[58]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) (268/1:ℚ) (7635332339666666666666679968483/185094400000000000000000320000:ℚ) (4232289/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (144062874333333333333333584311/481245440000000000000000832000:ℚ) (144062874333333333333333584311/481245440000000000000000832000:ℚ) (268/1:ℚ) (7635332339666666666666679968483/185094400000000000000000320000:ℚ) (4232289/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J58
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J59
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job59
abbrev fee : ℚ := (5490979/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (70943584333333333333333456993/240622720000000000000000416000:ℚ) (70943584333333333333333456993/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[59]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (70943584333333333333333456993/240622720000000000000000416000:ℚ) (70943584333333333333333456993/240622720000000000000000416000:ℚ) (268/1:ℚ) (3760009969666666666666673220629/92547200000000000000000160000:ℚ) (3338327/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (70943584333333333333333456993/240622720000000000000000416000:ℚ) (70943584333333333333333456993/240622720000000000000000416000:ℚ) (268/1:ℚ) (3760009969666666666666673220629/92547200000000000000000160000:ℚ) (3338327/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J59
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J60
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job60
abbrev fee : ℚ := (3362717/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[60]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (268/1:ℚ) (2484585851666666666666670999611/61698133333333333333333440000:ℚ) (102899/625000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (46878978333333333333333415087/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (268/1:ℚ) (2484585851666666666666670999611/61698133333333333333333440000:ℚ) (102899/625000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J60
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J61
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job61
abbrev fee : ℚ := (6892247/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[61]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (268/1:ℚ) (914240018333333333333334928651/23136800000000000000000040000:ℚ) (4061281/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17365495666666666666666696967/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (268/1:ℚ) (914240018333333333333334928651/23136800000000000000000040000:ℚ) (4061281/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J61
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J62
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job62
abbrev fee : ℚ := (7093103/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[62]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (268/1:ℚ) (7174082738333333333333345859583/185094400000000000000000320000:ℚ) (16034901/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (137210995666666666666666906211/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (268/1:ℚ) (7174082738333333333333345859583/185094400000000000000000320000:ℚ) (16034901/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J62
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J63
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job63
abbrev fee : ℚ := (4945531/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22428759000000000000000039181/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[63]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (22428759000000000000000039181/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (268/1:ℚ) (1172374221666666666666668714993/30849066666666666666666720000:ℚ) (7916317/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (22428759000000000000000039181/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (268/1:ℚ) (1172374221666666666666668714993/30849066666666666666666720000:ℚ) (7916317/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J63
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J64
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job64
abbrev fee : ℚ := (116058684405483/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3590799576576576576576582853/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[64]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3590799576576576576576582853/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (268/1:ℚ) (186335349234234234234234560009/5002551351351351351351360000:ℚ) (3127567/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3590799576576576576576582853/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (268/1:ℚ) (186335349234234234234234560009/5002551351351351351351360000:ℚ) (3127567/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J64
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J65
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job65
abbrev fee : ℚ := (622381405612853/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[65]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (268/1:ℚ) (1688642628333333333333336287677/46273600000000000000000080000:ℚ) (15450053/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (2522050282051282051282055693/9254720000000000000000016000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (268/1:ℚ) (1688642628333333333333336287677/46273600000000000000000080000:ℚ) (15450053/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J65
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J66
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job66
abbrev fee : ℚ := (70585407644337/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[66]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (268/1:ℚ) (81663371666666666666666809643/2285116049382716049382720000:ℚ) (7634439/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1597946234567901234567904031/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (268/1:ℚ) (81663371666666666666666809643/2285116049382716049382720000:ℚ) (7634439/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J66
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J67
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job67
abbrev fee : ℚ := (723846224113977/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[67]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (268/1:ℚ) (3237447848333333333333339005729/92547200000000000000000160000:ℚ) (3773483/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (63628969666666666666666778093/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (268/1:ℚ) (3237447848333333333333339005729/92547200000000000000000160000:ℚ) (3773483/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J67
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J68
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job68
abbrev fee : ℚ := (105360621765621/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[68]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (268/1:ℚ) (50260954081666666666666754825789/1480755200000000000000002560000:ℚ) (17500811/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (989040656333333333333335067113/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (268/1:ℚ) (50260954081666666666666754825789/1480755200000000000000002560000:ℚ) (17500811/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J68
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J69
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job69
abbrev fee : ℚ := (339687569052051/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[69]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (268/1:ℚ) (1820083511666666666666669861807/54842785185185185185185280000:ℚ) (1470141/10000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (35712267962962962962963025619/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (268/1:ℚ) (1820083511666666666666669861807/54842785185185185185185280000:ℚ) (1470141/10000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J69
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J70
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job70
abbrev fee : ℚ := (90277420692933/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[70]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (48582905181666666666666751990289/1480755200000000000000002560000:ℚ) (1028519/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (72790284025641025641025768801/296151040000000000000000512000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (48582905181666666666666751990289/1480755200000000000000002560000:ℚ) (1028519/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J70
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J71
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job71
abbrev fee : ℚ := (17267173863477/25000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[71]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (268/1:ℚ) (15821401971666666666666694477763/493585066666666666666667520000:ℚ) (3617183/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (268/1:ℚ) (15821401971666666666666694477763/493585066666666666666667520000:ℚ) (3617183/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J71
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J72
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job72
abbrev fee : ℚ := (233525994586413/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[72]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (268/1:ℚ) (46904856281666666666666749154789/1480755200000000000000002560000:ℚ) (2025151/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (268/1:ℚ) (46904856281666666666666749154789/1480755200000000000000002560000:ℚ) (2025151/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J72
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J73
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job73
abbrev fee : ℚ := (457680039282153/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[73]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (46345506648333333333333414876289/1480755200000000000000002560000:ℚ) (2518559/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (46345506648333333333333414876289/1480755200000000000000002560000:ℚ) (2518559/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J73
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J74
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job74
abbrev fee : ℚ := (451382968388629/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[74]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (268/1:ℚ) (15262052338333333333333360199263/493585066666666666666667520000:ℚ) (2004699/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (268/1:ℚ) (15262052338333333333333360199263/493585066666666666666667520000:ℚ) (2004699/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J74
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J75
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job75
abbrev fee : ℚ := (447239315043451/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[75]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (45226807381666666666666746319289/1480755200000000000000002560000:ℚ) (9973513/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (268/1:ℚ) (45226807381666666666666746319289/1480755200000000000000002560000:ℚ) (9973513/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J75
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J76
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job76
abbrev fee : ℚ := (120595173714311/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[76]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (268/1:ℚ) (44387782931666666666666744901539/1480755200000000000000002560000:ℚ) (1215451/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (268/1:ℚ) (44387782931666666666666744901539/1480755200000000000000002560000:ℚ) (1215451/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J76
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J77
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job77
abbrev fee : ℚ := (332330742284301/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[77]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (268/1:ℚ) (43828433298333333333333410623039/1480755200000000000000002560000:ℚ) (9851759/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (268/1:ℚ) (43828433298333333333333410623039/1480755200000000000000002560000:ℚ) (9851759/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J77
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J78
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job78
abbrev fee : ℚ := (401993819311761/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[78]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (268/1:ℚ) (14423027888333333333333358781513/493585066666666666666667520000:ℚ) (980429/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (268/1:ℚ) (14423027888333333333333358781513/493585066666666666666667520000:ℚ) (980429/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J78
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J79
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job79
abbrev fee : ℚ := (3802549228837/7812500000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[79]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (268/1:ℚ) (42709734031666666666666742066039/1480755200000000000000002560000:ℚ) (4878751/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (268/1:ℚ) (42709734031666666666666742066039/1480755200000000000000002560000:ℚ) (4878751/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J79
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J80
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job80
abbrev fee : ℚ := (3016011/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[80]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (268/1:ℚ) (41674509517666666666666740309089/1480755200000000000000002560000:ℚ) (11893787/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (786311500333333333333334722813/3849963520000000000000006656000:ℚ) (268/1:ℚ) (41674509517666666666666740309089/1480755200000000000000002560000:ℚ) (11893787/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J80
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J81
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job81
abbrev fee : ℚ := (5188343/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[81]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (268/1:ℚ) (13518603417000000000000023917363/493585066666666666666667520000:ℚ) (681877/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (255067989000000000000000451271/1283321173333333333333335552000:ℚ) (268/1:ℚ) (13518603417000000000000023917363/493585066666666666666667520000:ℚ) (681877/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J81
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J82
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job82
abbrev fee : ℚ := (126976951908891/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (728736984333333333333334624513/3849963520000000000000006656000:ℚ) (728736984333333333333334624513/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[82]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (728736984333333333333334624513/3849963520000000000000006656000:ℚ) (728736984333333333333334624513/3849963520000000000000006656000:ℚ) (268/1:ℚ) (38623060169666666666666735099189/1480755200000000000000002560000:ℚ) (4777473/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (728736984333333333333334624513/3849963520000000000000006656000:ℚ) (728736984333333333333334624513/3849963520000000000000006656000:ℚ) (268/1:ℚ) (38623060169666666666666735099189/1480755200000000000000002560000:ℚ) (4777473/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J82
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J83
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job83
abbrev fee : ℚ := (308530151055961/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19410357234234234234234268649/104053068108108108108108288000:ℚ) (19410357234234234234234268649/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[83]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (19410357234234234234234268649/104053068108108108108108288000:ℚ) (19410357234234234234234268649/104053068108108108108108288000:ℚ) (268/1:ℚ) (1028748933414414414414416238397/40020410810810810810810880000:ℚ) (4755811/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (19410357234234234234234268649/104053068108108108108108288000:ℚ) (19410357234234234234234268649/104053068108108108108108288000:ℚ) (268/1:ℚ) (1028748933414414414414416238397/40020410810810810810810880000:ℚ) (4755811/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J83
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J84
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job84
abbrev fee : ℚ := (374927776337409/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[84]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (268/1:ℚ) (4167151211444444444444451838021/164528355555555555555555840000:ℚ) (4734441/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (78625494555555555555555695057/427773724444444444444445184000:ℚ) (78625494555555555555555695057/427773724444444444444445184000:ℚ) (268/1:ℚ) (4167151211444444444444451838021/164528355555555555555555840000:ℚ) (4734441/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J84
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J85
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job85
abbrev fee : ℚ := (360437/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[85]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (268/1:ℚ) (2324848374333333333333337460779/92547200000000000000000160000:ℚ) (1317413/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (268/1:ℚ) (2324848374333333333333337460779/92547200000000000000000160000:ℚ) (1317413/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J85
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J86
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job86
abbrev fee : ℚ := (137261667387297/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[86]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (268/1:ℚ) (36105986819666666666666730845939/1480755200000000000000002560000:ℚ) (1677/16000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (268/1:ℚ) (36105986819666666666666730845939/1480755200000000000000002560000:ℚ) (1677/16000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J86
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J87
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job87
abbrev fee : ℚ := (5342231/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[87]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) (268/1:ℚ) (8781781240333333333333348964641/370188800000000000000000640000:ℚ) (12333911/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (165693985666666666666666961597/962490880000000000000001664000:ℚ) (165693985666666666666666961597/962490880000000000000001664000:ℚ) (268/1:ℚ) (8781781240333333333333348964641/370188800000000000000000640000:ℚ) (12333911/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J87
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J88
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job88
abbrev fee : ℚ := (215863/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[88]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) (268/1:ℚ) (343730987666666666666667279859/15424533333333333333333360000:ℚ) (9253581/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (6485490333333333333333344903/40103786666666666666666736000:ℚ) (6485490333333333333333344903/40103786666666666666666736000:ℚ) (268/1:ℚ) (343730987666666666666667279859/15424533333333333333333360000:ℚ) (9253581/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J88
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J89
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job89
abbrev fee : ℚ := (5573757/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[89]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) (268/1:ℚ) (8305906359666666666666681486191/370188800000000000000000640000:ℚ) (2303553/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) (268/1:ℚ) (8305906359666666666666681486191/370188800000000000000000640000:ℚ) (2303553/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J89
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J96
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job96
abbrev fee : ℚ := (4036263/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[96]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(35433729/100000000:ℚ)),
  (1,(134630329/100000000:ℚ)),
  (2,(309419381/100000000:ℚ)),
  (2,(607984473/100000000:ℚ)),
  (2,(280115119/25000000:ℚ)),
  (2,(994251719/50000000:ℚ)),
  (2,(3453172251/100000000:ℚ)),
  (2,(5919155283/100000000:ℚ)),
  (4,(47452447/500000:ℚ)),
  (4,(368266079/2500000:ℚ)),
  (4,(22802231663/100000000:ℚ)),
  (4,(17620352063/50000000:ℚ)),
  (4,(13637753133/25000000:ℚ)),
  (4,(21071311753/25000000:ℚ)),
  (4,(16263247289/12500000:ℚ)),
  (4,(50185914217/25000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ)),
  (0,(212149463031/100000000:ℚ))],(212149463031/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) (265/1:ℚ) (268/1:ℚ) (3572734858333333333333339764583/185094400000000000000000320000:ℚ) (145613/2000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  intro n hn hc
  have lower : (((265/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(265/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((268/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) (265/1:ℚ) (268/1:ℚ) (3572734858333333333333339764583/185094400000000000000000320000:ℚ) (145613/2000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J96
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J97
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job97
abbrev fee : ℚ := (8984909/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (129681274333333333333333567447/962490880000000000000001664000:ℚ) (129681274333333333333333567447/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(37153037/100000000:ℚ)),
  (1,(141162833/100000000:ℚ)),
  (2,(162216481/50000000:ℚ)),
  (2,(637484967/100000000:ℚ)),
  (2,(1174827221/100000000:ℚ)),
  (2,(2084989179/100000000:ℚ)),
  (2,(1810363171/50000000:ℚ)),
  (2,(6206363279/100000000:ℚ)),
  (4,(621936557/6250000:ℚ)),
  (4,(154454003/1000000:ℚ)),
  (4,(11954318353/50000000:ℚ)),
  (4,(4618830761/12500000:ℚ)),
  (4,(57182053827/100000000:ℚ)),
  (4,(44169101207/50000000:ℚ)),
  (4,(13635289283/10000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ)),
  (0,(38507697587/20000000:ℚ))],(38507697587/20000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 4 r adjusted (129681274333333333333333567447/962490880000000000000001664000:ℚ) (129681274333333333333333567447/962490880000000000000001664000:ℚ) (265/1:ℚ) (268/1:ℚ) (6873107539666666666666679074691/370188800000000000000000640000:ℚ) (3611511/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  intro n hn hc
  have lower : (((265/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(265/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((268/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (129681274333333333333333567447/962490880000000000000001664000:ℚ) (129681274333333333333333567447/962490880000000000000001664000:ℚ) (265/1:ℚ) (268/1:ℚ) (6873107539666666666666679074691/370188800000000000000000640000:ℚ) (3611511/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J97
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J98
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job98
abbrev fee : ℚ := (2166483/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (14028370555555555555555580933/106943431111111111111111296000:ℚ) (14028370555555555555555580933/106943431111111111111111296000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(19195819/50000000:ℚ)),
  (1,(72934447/50000000:ℚ)),
  (2,(6704977/2000000:ℚ)),
  (2,(26349493/4000000:ℚ)),
  (2,(1213993397/100000000:ℚ)),
  (2,(215449817/10000000:ℚ)),
  (2,(3741433459/100000000:ℚ)),
  (2,(641326989/10000000:ℚ)),
  (4,(5141364519/50000000:ℚ)),
  (4,(15960316247/100000000:ℚ)),
  (4,(2470569849/10000000:ℚ)),
  (4,(3818250001/10000000:ℚ)),
  (4,(59077799141/100000000:ℚ)),
  (4,(11407341423/12500000:ℚ)),
  (4,(70427283051/50000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ)),
  (0,(180204758049/100000000:ℚ))],(180204758049/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (14028370555555555555555580933/106943431111111111111111296000:ℚ) (14028370555555555555555580933/106943431111111111111111296000:ℚ) (265/1:ℚ) (268/1:ℚ) (743503639444444444444445789449/41132088888888888888888960000:ℚ) (713909/10000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  intro n hn hc
  have lower : (((265/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(265/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((268/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (14028370555555555555555580933/106943431111111111111111296000:ℚ) (14028370555555555555555580933/106943431111111111111111296000:ℚ) (265/1:ℚ) (268/1:ℚ) (743503639444444444444445789449/41132088888888888888888960000:ℚ) (713909/10000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J98
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J99
abbrev r := ClosedCusp.ActualS8Row265.row
abbrev job := ClosedCusp.ActualS8Row265.job99
abbrev fee : ℚ := (10231927/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row265.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(41642149/100000000:ℚ)),
  (1,(79109599/50000000:ℚ)),
  (2,(45454177/12500000:ℚ)),
  (2,(35725537/5000000:ℚ)),
  (2,(329194691/25000000:ℚ)),
  (2,(11684567/500000:ℚ)),
  (2,(811641997/20000000:ℚ)),
  (2,(1739065801/25000000:ℚ)),
  (4,(11153338449/100000000:ℚ)),
  (4,(8655815407/50000000:ℚ)),
  (4,(26797459689/100000000:ℚ)),
  (4,(828306073/2000000:ℚ)),
  (4,(2562159331/4000000:ℚ)),
  (4,(19785149171/20000000:ℚ)),
  (4,(76336540799/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ)),
  (0,(76717676789/50000000:ℚ))],(76717676789/50000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) (265/1:ℚ) (268/1:ℚ) (6264707890333333333333344711391/370188800000000000000000640000:ℚ) (1416947/20000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 47
  intro n hn hc
  have lower : (((265/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(265/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((268/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (118202035666666666666666881347/962490880000000000000001664000:ℚ) (118202035666666666666666881347/962490880000000000000001664000:ℚ) (265/1:ℚ) (268/1:ℚ) (6264707890333333333333344711391/370188800000000000000000640000:ℚ) (1416947/20000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R265J99
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R265Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded265.plan
abbrev r:=ClosedCusp.Funded265.r
def slots : List ℕ := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 96, 97, 98, 99]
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
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job54.block.oscillation=Inline.S8R265J54.fee from by decide +kernel]
    exact Inline.S8R265J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job55.block.oscillation=Inline.S8R265J55.fee from by decide +kernel]
    exact Inline.S8R265J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job56.block.oscillation=Inline.S8R265J56.fee from by decide +kernel]
    exact Inline.S8R265J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job57.block.oscillation=Inline.S8R265J57.fee from by decide +kernel]
    exact Inline.S8R265J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job58.block.oscillation=Inline.S8R265J58.fee from by decide +kernel]
    exact Inline.S8R265J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job59.block.oscillation=Inline.S8R265J59.fee from by decide +kernel]
    exact Inline.S8R265J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job60.block.oscillation=Inline.S8R265J60.fee from by decide +kernel]
    exact Inline.S8R265J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job61.block.oscillation=Inline.S8R265J61.fee from by decide +kernel]
    exact Inline.S8R265J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job62.block.oscillation=Inline.S8R265J62.fee from by decide +kernel]
    exact Inline.S8R265J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job63.block.oscillation=Inline.S8R265J63.fee from by decide +kernel]
    exact Inline.S8R265J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job64.block.oscillation=Inline.S8R265J64.fee from by decide +kernel]
    exact Inline.S8R265J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job65.block.oscillation=Inline.S8R265J65.fee from by decide +kernel]
    exact Inline.S8R265J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job66.block.oscillation=Inline.S8R265J66.fee from by decide +kernel]
    exact Inline.S8R265J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job67.block.oscillation=Inline.S8R265J67.fee from by decide +kernel]
    exact Inline.S8R265J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job68.block.oscillation=Inline.S8R265J68.fee from by decide +kernel]
    exact Inline.S8R265J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job69.block.oscillation=Inline.S8R265J69.fee from by decide +kernel]
    exact Inline.S8R265J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job70.block.oscillation=Inline.S8R265J70.fee from by decide +kernel]
    exact Inline.S8R265J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job71.block.oscillation=Inline.S8R265J71.fee from by decide +kernel]
    exact Inline.S8R265J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job72.block.oscillation=Inline.S8R265J72.fee from by decide +kernel]
    exact Inline.S8R265J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job73.block.oscillation=Inline.S8R265J73.fee from by decide +kernel]
    exact Inline.S8R265J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job74.block.oscillation=Inline.S8R265J74.fee from by decide +kernel]
    exact Inline.S8R265J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job75.block.oscillation=Inline.S8R265J75.fee from by decide +kernel]
    exact Inline.S8R265J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job76.block.oscillation=Inline.S8R265J76.fee from by decide +kernel]
    exact Inline.S8R265J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job77.block.oscillation=Inline.S8R265J77.fee from by decide +kernel]
    exact Inline.S8R265J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job78.block.oscillation=Inline.S8R265J78.fee from by decide +kernel]
    exact Inline.S8R265J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job79.block.oscillation=Inline.S8R265J79.fee from by decide +kernel]
    exact Inline.S8R265J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job80.block.oscillation=Inline.S8R265J80.fee from by decide +kernel]
    exact Inline.S8R265J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job81.block.oscillation=Inline.S8R265J81.fee from by decide +kernel]
    exact Inline.S8R265J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job82.block.oscillation=Inline.S8R265J82.fee from by decide +kernel]
    exact Inline.S8R265J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job83.block.oscillation=Inline.S8R265J83.fee from by decide +kernel]
    exact Inline.S8R265J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job84.block.oscillation=Inline.S8R265J84.fee from by decide +kernel]
    exact Inline.S8R265J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job85.block.oscillation=Inline.S8R265J85.fee from by decide +kernel]
    exact Inline.S8R265J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job86.block.oscillation=Inline.S8R265J86.fee from by decide +kernel]
    exact Inline.S8R265J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job87.block.oscillation=Inline.S8R265J87.fee from by decide +kernel]
    exact Inline.S8R265J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job88.block.oscillation=Inline.S8R265J88.fee from by decide +kernel]
    exact Inline.S8R265J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job89.block.oscillation=Inline.S8R265J89.fee from by decide +kernel]
    exact Inline.S8R265J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job96.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job96.block.oscillation=Inline.S8R265J96.fee from by decide +kernel]
    exact Inline.S8R265J96.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job97.block.oscillation=Inline.S8R265J97.fee from by decide +kernel]
    exact Inline.S8R265J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job98.block.oscillation=Inline.S8R265J98.fee from by decide +kernel]
    exact Inline.S8R265J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded265.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded265.job99.block.oscillation=Inline.S8R265J99.fee from by decide +kernel]
    exact Inline.S8R265J99.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R265Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R265Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R265Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R265Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J16
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job16
abbrev fee : ℚ := (102743/312500000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[16]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (265/1:ℚ) (170285391722222222222222518153/4284592592592592592592600000:ℚ) (17033567/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (265/1:ℚ) (170285391722222222222222518153/4284592592592592592592600000:ℚ) (17033567/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J16
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J17
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job17
abbrev fee : ℚ := (4009051/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (265/1:ℚ) (6077261716833333333333343898333/154245333333333333333333600000:ℚ) (16791683/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (265/1:ℚ) (6077261716833333333333343898333/154245333333333333333333600000:ℚ) (16791683/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J18
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job18
abbrev fee : ℚ := (840857/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (265/1:ℚ) (2992227017833333333333338537179/77122666666666666666666800000:ℚ) (16559821/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (265/1:ℚ) (2992227017833333333333338537179/77122666666666666666666800000:ℚ) (16559821/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J19
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job19
abbrev fee : ℚ := (4109671/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (265/1:ℚ) (1977147216833333333333336773061/51415111111111111111111200000:ℚ) (4084327/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (265/1:ℚ) (1977147216833333333333336773061/51415111111111111111111200000:ℚ) (4084327/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J20
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job20
abbrev fee : ℚ := (4174153/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (265/1:ℚ) (732316452166666666666667941201/19280666666666666666666700000:ℚ) (1612353/10000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (265/1:ℚ) (732316452166666666666667941201/19280666666666666666666700000:ℚ) (1612353/10000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J21
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job21
abbrev fee : ℚ := (426019/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (265/1:ℚ) (5785621584166666666666676740033/154245333333333333333333600000:ℚ) (3979483/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (265/1:ℚ) (5785621584166666666666676740033/154245333333333333333333600000:ℚ) (3979483/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J22
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job22
abbrev fee : ℚ := (3020371/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (265/1:ℚ) (945486042500000000000001646943/25707555555555555555555600000:ℚ) (3930001/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (265/1:ℚ) (945486042500000000000001646943/25707555555555555555555600000:ℚ) (3930001/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J23
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job23
abbrev fee : ℚ := (803703/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (265/1:ℚ) (150275970968468468468468730359/4168792792792792792792800000:ℚ) (15529281/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (265/1:ℚ) (150275970968468468468468730359/4168792792792792792792800000:ℚ) (15529281/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J24
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job24
abbrev fee : ℚ := (443563/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (265/1:ℚ) (1361876399166666666666669041227/38561333333333333333333400000:ℚ) (1918167/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (265/1:ℚ) (1361876399166666666666669041227/38561333333333333333333400000:ℚ) (1918167/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J25
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job25
abbrev fee : ℚ := (2087657/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (265/1:ℚ) (197585195092592592592592937279/5712790123456790123456800000:ℚ) (7583889/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (265/1:ℚ) (197585195092592592592592937279/5712790123456790123456800000:ℚ) (7583889/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J26
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job26
abbrev fee : ℚ := (55871/125000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (265/1:ℚ) (2611047469166666666666671224079/77122666666666666666666800000:ℚ) (3749061/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (265/1:ℚ) (2611047469166666666666671224079/77122666666666666666666800000:ℚ) (3749061/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J27
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job27
abbrev fee : ℚ := (1669499/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (40537000885833333333333404143139/1233962666666666666666668800000:ℚ) (17390033/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (40537000885833333333333404143139/1233962666666666666666668800000:ℚ) (17390033/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J28
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job28
abbrev fee : ℚ := (1418527/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (265/1:ℚ) (1467976231574074074074076639857/45702320987654320987654400000:ℚ) (146111/1000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (265/1:ℚ) (1467976231574074074074076639857/45702320987654320987654400000:ℚ) (146111/1000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J29
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job29
abbrev fee : ℚ := (555989/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (39184536935833333333333401842639/1233962666666666666666668800000:ℚ) (2044671/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (39184536935833333333333401842639/1233962666666666666666668800000:ℚ) (2044671/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J30
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job30
abbrev fee : ℚ := (638523/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (38733715619166666666666734409139/1233962666666666666666668800000:ℚ) (10170339/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (38733715619166666666666734409139/1233962666666666666666668800000:ℚ) (10170339/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J31
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job31
abbrev fee : ℚ := (743247/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (265/1:ℚ) (12760964767500000000000022325213/411320888888888888888889600000:ℚ) (5059069/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (265/1:ℚ) (12760964767500000000000022325213/411320888888888888888889600000:ℚ) (5059069/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J32
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job32
abbrev fee : ℚ := (174781/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (37832072985833333333333399542139/1233962666666666666666668800000:ℚ) (5033367/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (265/1:ℚ) (37832072985833333333333399542139/1233962666666666666666668800000:ℚ) (5033367/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J33
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job33
abbrev fee : ℚ := (258791/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (37381251669166666666666732108639/1233962666666666666666668800000:ℚ) (2003221/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (37381251669166666666666732108639/1233962666666666666666668800000:ℚ) (2003221/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J34
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job34
abbrev fee : ℚ := (2123459/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (36479609035833333333333397241639/1233962666666666666666668800000:ℚ) (14094007/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (265/1:ℚ) (36479609035833333333333397241639/1233962666666666666666668800000:ℚ) (14094007/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J35
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job35
abbrev fee : ℚ := (4787513/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (265/1:ℚ) (35803377060833333333333396091389/1233962666666666666666668800000:ℚ) (6043207/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (265/1:ℚ) (35803377060833333333333396091389/1233962666666666666666668800000:ℚ) (6043207/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J36
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job36
abbrev fee : ℚ := (1061507/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (265/1:ℚ) (34079106272166666666666726456289/1233962666666666666666668800000:ℚ) (9797373/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (265/1:ℚ) (34079106272166666666666726456289/1233962666666666666666668800000:ℚ) (9797373/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J37
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job37
abbrev fee : ℚ := (255793/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (265/1:ℚ) (11209428318500000000000019674263/411320888888888888888889600000:ℚ) (4875341/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (265/1:ℚ) (11209428318500000000000019674263/411320888888888888888889600000:ℚ) (4875341/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J38
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job38
abbrev fee : ℚ := (1542429/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (265/1:ℚ) (33177463638833333333333391589289/1233962666666666666666668800000:ℚ) (9704653/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (265/1:ℚ) (33177463638833333333333391589289/1233962666666666666666668800000:ℚ) (9704653/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J39
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job39
abbrev fee : ℚ := (1186483/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (265/1:ℚ) (10984017660166666666666685957513/411320888888888888888889600000:ℚ) (1366091/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (265/1:ℚ) (10984017660166666666666685957513/411320888888888888888889600000:ℚ) (1366091/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J40
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job40
abbrev fee : ℚ := (2045449/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (265/1:ℚ) (32501231663833333333333390439039/1233962666666666666666668800000:ℚ) (1927363/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (265/1:ℚ) (32501231663833333333333390439039/1233962666666666666666668800000:ℚ) (1927363/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J41
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job41
abbrev fee : ℚ := (2470561/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (265/1:ℚ) (32050410347166666666666723005539/1233962666666666666666668800000:ℚ) (9592373/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (265/1:ℚ) (32050410347166666666666723005539/1233962666666666666666668800000:ℚ) (9592373/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J42
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job42
abbrev fee : ℚ := (2985263/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (265/1:ℚ) (10533196343500000000000018524013/411320888888888888888889600000:ℚ) (477427/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (265/1:ℚ) (10533196343500000000000018524013/411320888888888888888889600000:ℚ) (477427/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J42
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J43
abbrev r := ClosedCusp.ActualS8Row258.row
abbrev job := ClosedCusp.ActualS8Row258.job43
abbrev fee : ℚ := (3608469/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row258.plan.jobs[43]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (265/1:ℚ) (31148767713833333333333388138539/1233962666666666666666668800000:ℚ) (4752651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 46
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (265/1:ℚ) (31148767713833333333333388138539/1233962666666666666666668800000:ℚ) (4752651/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R258J43
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R258Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded258.plan
abbrev r:=ClosedCusp.Funded258.r
def slots : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job16.block.oscillation=Inline.S8R258J16.fee from by decide +kernel]
    exact Inline.S8R258J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job17.block.oscillation=Inline.S8R258J17.fee from by decide +kernel]
    exact Inline.S8R258J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job18.block.oscillation=Inline.S8R258J18.fee from by decide +kernel]
    exact Inline.S8R258J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job19.block.oscillation=Inline.S8R258J19.fee from by decide +kernel]
    exact Inline.S8R258J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job20.block.oscillation=Inline.S8R258J20.fee from by decide +kernel]
    exact Inline.S8R258J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job21.block.oscillation=Inline.S8R258J21.fee from by decide +kernel]
    exact Inline.S8R258J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job22.block.oscillation=Inline.S8R258J22.fee from by decide +kernel]
    exact Inline.S8R258J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job23.block.oscillation=Inline.S8R258J23.fee from by decide +kernel]
    exact Inline.S8R258J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job24.block.oscillation=Inline.S8R258J24.fee from by decide +kernel]
    exact Inline.S8R258J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job25.block.oscillation=Inline.S8R258J25.fee from by decide +kernel]
    exact Inline.S8R258J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job26.block.oscillation=Inline.S8R258J26.fee from by decide +kernel]
    exact Inline.S8R258J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job27.block.oscillation=Inline.S8R258J27.fee from by decide +kernel]
    exact Inline.S8R258J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job28.block.oscillation=Inline.S8R258J28.fee from by decide +kernel]
    exact Inline.S8R258J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job29.block.oscillation=Inline.S8R258J29.fee from by decide +kernel]
    exact Inline.S8R258J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job30.block.oscillation=Inline.S8R258J30.fee from by decide +kernel]
    exact Inline.S8R258J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job31.block.oscillation=Inline.S8R258J31.fee from by decide +kernel]
    exact Inline.S8R258J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job32.block.oscillation=Inline.S8R258J32.fee from by decide +kernel]
    exact Inline.S8R258J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job33.block.oscillation=Inline.S8R258J33.fee from by decide +kernel]
    exact Inline.S8R258J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job34.block.oscillation=Inline.S8R258J34.fee from by decide +kernel]
    exact Inline.S8R258J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job35.block.oscillation=Inline.S8R258J35.fee from by decide +kernel]
    exact Inline.S8R258J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job36.block.oscillation=Inline.S8R258J36.fee from by decide +kernel]
    exact Inline.S8R258J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job37.block.oscillation=Inline.S8R258J37.fee from by decide +kernel]
    exact Inline.S8R258J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job38.block.oscillation=Inline.S8R258J38.fee from by decide +kernel]
    exact Inline.S8R258J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job39.block.oscillation=Inline.S8R258J39.fee from by decide +kernel]
    exact Inline.S8R258J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job40.block.oscillation=Inline.S8R258J40.fee from by decide +kernel]
    exact Inline.S8R258J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job41.block.oscillation=Inline.S8R258J41.fee from by decide +kernel]
    exact Inline.S8R258J41.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job42.block.oscillation=Inline.S8R258J42.fee from by decide +kernel]
    exact Inline.S8R258J42.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded258.job43.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded258.job43.block.oscillation=Inline.S8R258J43.fee from by decide +kernel]
    exact Inline.S8R258J43.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R258Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R258Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R258Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R258Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J54
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job54
abbrev fee : ℚ := (8048043/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (73903311166666666666666795003/240622720000000000000000416000:ℚ) (73903311166666666666666795003/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[54]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (73903311166666666666666795003/240622720000000000000000416000:ℚ) (73903311166666666666666795003/240622720000000000000000416000:ℚ) (258/1:ℚ) (9385720518166666666666682965381/231368000000000000000000400000:ℚ) (8775253/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (73903311166666666666666795003/240622720000000000000000416000:ℚ) (73903311166666666666666795003/240622720000000000000000416000:ℚ) (258/1:ℚ) (9385720518166666666666682965381/231368000000000000000000400000:ℚ) (8775253/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J54
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J55
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job55
abbrev fee : ℚ := (977001/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[55]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) (258/1:ℚ) (18614869573166666666666699002687/462736000000000000000000800000:ℚ) (8643133/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) (258/1:ℚ) (18614869573166666666666699002687/462736000000000000000000800000:ℚ) (8643133/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J55
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J56
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job56
abbrev fee : ℚ := (8202827/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[56]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) (258/1:ℚ) (509465643500000000000000885317/12853777777777777777777800000:ℚ) (17033613/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) (258/1:ℚ) (509465643500000000000000885317/12853777777777777777777800000:ℚ) (17033613/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J56
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J57
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job57
abbrev fee : ℚ := (2072097/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[57]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) (258/1:ℚ) (18125424230833333333333364841737/462736000000000000000000800000:ℚ) (8395863/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) (258/1:ℚ) (18125424230833333333333364841737/462736000000000000000000800000:ℚ) (8395863/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J57
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J58
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job58
abbrev fee : ℚ := (8382009/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[58]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) (258/1:ℚ) (8955042647833333333333348906031/231368000000000000000000400000:ℚ) (8279931/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) (258/1:ℚ) (8955042647833333333333348906031/231368000000000000000000400000:ℚ) (8279931/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J58
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J59
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job59
abbrev fee : ℚ := (1697721/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[59]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) (258/1:ℚ) (5898248786833333333333343594129/154245333333333333333333600000:ℚ) (3267469/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) (258/1:ℚ) (5898248786833333333333343594129/154245333333333333333333600000:ℚ) (3267469/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J59
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J60
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job60
abbrev fee : ℚ := (7168633/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[60]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) (258/1:ℚ) (2177579994166666666666670456389/57842000000000000000000100000:ℚ) (3224713/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) (258/1:ℚ) (2177579994166666666666670456389/57842000000000000000000100000:ℚ) (3224713/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J60
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J61
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job61
abbrev fee : ℚ := (7409317/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[61]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (258/1:ℚ) (17087766074166666666666696418237/462736000000000000000000800000:ℚ) (3183593/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (258/1:ℚ) (17087766074166666666666696418237/462736000000000000000000800000:ℚ) (3183593/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J61
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J62
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job62
abbrev fee : ℚ := (1547143/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[62]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (258/1:ℚ) (2792482032500000000000004864227/77122666666666666666666800000:ℚ) (3144007/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (258/1:ℚ) (2792482032500000000000004864227/77122666666666666666666800000:ℚ) (3144007/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J62
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J63
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job63
abbrev fee : ℚ := (2058347/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[63]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (258/1:ℚ) (443838332860360360360361133851/12506378378378378378378400000:ℚ) (1552931/10000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (258/1:ℚ) (443838332860360360360361133851/12506378378378378378378400000:ℚ) (1552931/10000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J63
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J64
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job64
abbrev fee : ℚ := (9082451/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[64]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (258/1:ℚ) (4022286109166666666666673679903/115684000000000000000000200000:ℚ) (3836341/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (258/1:ℚ) (4022286109166666666666673679903/115684000000000000000000200000:ℚ) (3836341/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J64
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J65
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job65
abbrev fee : ℚ := (910569/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[65]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (258/1:ℚ) (194521858734567901234568240577/5712790123456790123456800000:ℚ) (3791951/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (258/1:ℚ) (194521858734567901234568240577/5712790123456790123456800000:ℚ) (3791951/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J65
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J66
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job66
abbrev fee : ℚ := (7779153/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[66]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (258/1:ℚ) (7711698339166666666666680126931/231368000000000000000000400000:ℚ) (3749067/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (258/1:ℚ) (7711698339166666666666680126931/231368000000000000000000400000:ℚ) (3749067/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J66
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J67
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job67
abbrev fee : ℚ := (435537/312500000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[67]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (258/1:ℚ) (119725560755833333333333542469271/3701888000000000000000006400000:ℚ) (17390053/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (258/1:ℚ) (119725560755833333333333542469271/3701888000000000000000006400000:ℚ) (17390053/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J67
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J68
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job68
abbrev fee : ℚ := (1560091/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[68]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (258/1:ℚ) (4335650730462962962962970540973/137106962962962962962963200000:ℚ) (7305561/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (258/1:ℚ) (4335650730462962962962970540973/137106962962962962962963200000:ℚ) (7305561/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J68
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J69
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job69
abbrev fee : ℚ := (3044577/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[69]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (115731074205833333333333535674771/3701888000000000000000006400000:ℚ) (1277923/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (115731074205833333333333535674771/3701888000000000000000006400000:ℚ) (1277923/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J69
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J70
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job70
abbrev fee : ℚ := (2906487/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[70]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (258/1:ℚ) (37689361057500000000000065937257/1233962666666666666666668800000:ℚ) (3595659/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (258/1:ℚ) (37689361057500000000000065937257/1233962666666666666666668800000:ℚ) (3595659/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J70
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J71
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job71
abbrev fee : ℚ := (13285987/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[71]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (110405092139166666666666859948771/3701888000000000000000006400000:ℚ) (14236137/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (110405092139166666666666859948771/3701888000000000000000006400000:ℚ) (14236137/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J71
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J72
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job72
abbrev fee : ℚ := (1442451/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[72]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (258/1:ℚ) (36357865540833333333333397005757/1233962666666666666666668800000:ℚ) (4983129/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (258/1:ℚ) (36357865540833333333333397005757/1233962666666666666666668800000:ℚ) (4983129/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J72
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J73
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job73
abbrev fee : ℚ := (3437393/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[73]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (107742101105833333333333522085771/3701888000000000000000006400000:ℚ) (9917123/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (258/1:ℚ) (107742101105833333333333522085771/3701888000000000000000006400000:ℚ) (9917123/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J73
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J74
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job74
abbrev fee : ℚ := (205381/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[74]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) (258/1:ℚ) (106410605589166666666666853154271/3701888000000000000000006400000:ℚ) (9868707/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) (258/1:ℚ) (106410605589166666666666853154271/3701888000000000000000006400000:ℚ) (9868707/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J74
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J75
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job75
abbrev fee : ℚ := (6659473/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[75]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (258/1:ℚ) (104413362314166666666666849757021/3701888000000000000000006400000:ℚ) (6014001/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (258/1:ℚ) (104413362314166666666666849757021/3701888000000000000000006400000:ℚ) (6014001/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J75
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J76
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job76
abbrev fee : ℚ := (1399289/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[76]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (258/1:ℚ) (101750371280833333333333511894021/3701888000000000000000006400000:ℚ) (13789227/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (258/1:ℚ) (101750371280833333333333511894021/3701888000000000000000006400000:ℚ) (13789227/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J76
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J77
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job77
abbrev fee : ℚ := (10558141/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[77]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (258/1:ℚ) (99282988229833333333333507683971/3701888000000000000000006400000:ℚ) (5914987/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (258/1:ℚ) (99282988229833333333333507683971/3701888000000000000000006400000:ℚ) (5914987/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J77
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J78
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job78
abbrev fee : ℚ := (1444663/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[78]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (258/1:ℚ) (94660514281166666666666833062871/3701888000000000000000006400000:ℚ) (4796197/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (258/1:ℚ) (94660514281166666666666833062871/3701888000000000000000006400000:ℚ) (4796197/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J78
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J79
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job79
abbrev fee : ℚ := (348127/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[79]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (258/1:ℚ) (31109672921500000000000054710457/1233962666666666666666668800000:ℚ) (119357/1250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (258/1:ℚ) (31109672921500000000000054710457/1233962666666666666666668800000:ℚ) (119357/1250000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J79
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J80
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job80
abbrev fee : ℚ := (65563/156250000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[80]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (258/1:ℚ) (91997523247833333333333495199871/3701888000000000000000006400000:ℚ) (4752661/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (258/1:ℚ) (91997523247833333333333495199871/3701888000000000000000006400000:ℚ) (4752661/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J80
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J81
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job81
abbrev fee : ℚ := (252959/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[81]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (258/1:ℚ) (2450433181923423423423427736983/100051027027027027027027200000:ℚ) (4731333/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (258/1:ℚ) (2450433181923423423423427736983/100051027027027027027027200000:ℚ) (4731333/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J81
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J82
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job82
abbrev fee : ℚ := (3050833/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[82]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (258/1:ℚ) (9926059134944444444444461926319/411320888888888888888889600000:ℚ) (471029/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (258/1:ℚ) (9926059134944444444444461926319/411320888888888888888889600000:ℚ) (471029/5000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J82
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J83
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job83
abbrev fee : ℚ := (6050911/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (115926391833333333333333537583/641660586666666666666667776000:ℚ) (115926391833333333333333537583/641660586666666666666667776000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[83]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (115926391833333333333333537583/641660586666666666666667776000:ℚ) (115926391833333333333333537583/641660586666666666666667776000:ℚ) (258/1:ℚ) (14722651762833333333333359273041/616981333333333333333334400000:ℚ) (4061307/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (115926391833333333333333537583/641660586666666666666667776000:ℚ) (115926391833333333333333537583/641660586666666666666667776000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (115926391833333333333333537583/641660586666666666666667776000:ℚ) (115926391833333333333333537583/641660586666666666666667776000:ℚ) (258/1:ℚ) (14722651762833333333333359273041/616981333333333333333334400000:ℚ) (4061307/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J83
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J84
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job84
abbrev fee : ℚ := (1279011/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[84]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) (258/1:ℚ) (5244315288166666666666675916881/231368000000000000000000400000:ℚ) (6610503/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) (258/1:ℚ) (5244315288166666666666675916881/231368000000000000000000400000:ℚ) (6610503/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J84
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J97
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job97
abbrev fee : ℚ := (16656999/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(9885709/25000000:ℚ)),
  (1,(30048573/20000000:ℚ)),
  (2,(345301499/100000000:ℚ)),
  (2,(678489981/100000000:ℚ)),
  (2,(625197879/50000000:ℚ)),
  (2,(2219102163/100000000:ℚ)),
  (2,(481702839/12500000:ℚ)),
  (2,(1651393963/25000000:ℚ)),
  (4,(2118212637/20000000:ℚ)),
  (4,(3287779289/20000000:ℚ)),
  (4,(25446514517/100000000:ℚ)),
  (4,(39327426471/100000000:ℚ)),
  (4,(6084102119/10000000:ℚ)),
  (4,(93976066887/100000000:ℚ)),
  (4,(145043786241/100000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ)),
  (0,(43214909329/25000000:ℚ))],(43214909329/25000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 4 r adjusted (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) (254/1:ℚ) (258/1:ℚ) (16376219702833333333333362537449/925472000000000000000001600000:ℚ) (115161/1562500:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  intro n hn hc
  have lower : (((254/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(254/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((258/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) (254/1:ℚ) (258/1:ℚ) (16376219702833333333333362537449/925472000000000000000001600000:ℚ) (115161/1562500:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J97
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J98
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job98
abbrev fee : ℚ := (104957/80000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(42009441/100000000:ℚ)),
  (1,(159614721/100000000:ℚ)),
  (2,(366840731/100000000:ℚ)),
  (2,(36040643/5000000:ℚ)),
  (2,(664196501/50000000:ℚ)),
  (2,(2357525419/100000000:ℚ)),
  (2,(4094004167/100000000:ℚ)),
  (2,(3508809383/50000000:ℚ)),
  (4,(11251713011/100000000:ℚ)),
  (4,(8732161341/50000000:ℚ)),
  (4,(105600853/390625:ℚ)),
  (4,(20890297243/50000000:ℚ)),
  (4,(64617333681/100000000:ℚ)),
  (4,(24948636759/25000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ)),
  (0,(153421830299/100000000:ℚ))],(153421830299/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) (254/1:ℚ) (258/1:ℚ) (1732548555611111111111114207611/102830222222222222222222400000:ℚ) (910673/12500000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  intro n hn hc
  have lower : (((254/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(254/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((258/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) (254/1:ℚ) (258/1:ℚ) (1732548555611111111111114207611/102830222222222222222222400000:ℚ) (910673/12500000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J98
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J99
abbrev r := ClosedCusp.ActualS8Row254.row
abbrev job := ClosedCusp.ActualS8Row254.job99
abbrev fee : ℚ := (20661971/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (117536923166666666666666877187/962490880000000000000001664000:ℚ) (117536923166666666666666877187/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row254.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5543853/12500000:ℚ)),
  (1,(168510797/100000000:ℚ)),
  (2,(387286483/100000000:ℚ)),
  (2,(152197427/20000000:ℚ)),
  (2,(350607641/25000000:ℚ)),
  (2,(622230337/25000000:ℚ)),
  (2,(2161091093/50000000:ℚ)),
  (2,(1481748703/20000000:ℚ)),
  (4,(2375764731/20000000:ℚ)),
  (4,(368753823/2000000:ℚ)),
  (4,(28540539633/100000000:ℚ)),
  (4,(22054611313/50000000:ℚ)),
  (4,(2728105131/4000000:ℚ)),
  (4,(13164905761/12500000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ)),
  (0,(138162176707/100000000:ℚ))],(138162176707/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (117536923166666666666666877187/962490880000000000000001664000:ℚ) (117536923166666666666666877187/962490880000000000000001664000:ℚ) (254/1:ℚ) (258/1:ℚ) (14927189242166666666666693402749/925472000000000000000001600000:ℚ) (57843/800000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 45
  intro n hn hc
  have lower : (((254/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(254/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((258/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (117536923166666666666666877187/962490880000000000000001664000:ℚ) (117536923166666666666666877187/962490880000000000000001664000:ℚ) (254/1:ℚ) (258/1:ℚ) (14927189242166666666666693402749/925472000000000000000001600000:ℚ) (57843/800000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R254J99
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R254Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded254.plan
abbrev r:=ClosedCusp.Funded254.r
def slots : List ℕ := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 97, 98, 99]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job54.block.oscillation=Inline.S8R254J54.fee from by decide +kernel]
    exact Inline.S8R254J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job55.block.oscillation=Inline.S8R254J55.fee from by decide +kernel]
    exact Inline.S8R254J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job56.block.oscillation=Inline.S8R254J56.fee from by decide +kernel]
    exact Inline.S8R254J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job57.block.oscillation=Inline.S8R254J57.fee from by decide +kernel]
    exact Inline.S8R254J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job58.block.oscillation=Inline.S8R254J58.fee from by decide +kernel]
    exact Inline.S8R254J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job59.block.oscillation=Inline.S8R254J59.fee from by decide +kernel]
    exact Inline.S8R254J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job60.block.oscillation=Inline.S8R254J60.fee from by decide +kernel]
    exact Inline.S8R254J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job61.block.oscillation=Inline.S8R254J61.fee from by decide +kernel]
    exact Inline.S8R254J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job62.block.oscillation=Inline.S8R254J62.fee from by decide +kernel]
    exact Inline.S8R254J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job63.block.oscillation=Inline.S8R254J63.fee from by decide +kernel]
    exact Inline.S8R254J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job64.block.oscillation=Inline.S8R254J64.fee from by decide +kernel]
    exact Inline.S8R254J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job65.block.oscillation=Inline.S8R254J65.fee from by decide +kernel]
    exact Inline.S8R254J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job66.block.oscillation=Inline.S8R254J66.fee from by decide +kernel]
    exact Inline.S8R254J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job67.block.oscillation=Inline.S8R254J67.fee from by decide +kernel]
    exact Inline.S8R254J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job68.block.oscillation=Inline.S8R254J68.fee from by decide +kernel]
    exact Inline.S8R254J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job69.block.oscillation=Inline.S8R254J69.fee from by decide +kernel]
    exact Inline.S8R254J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job70.block.oscillation=Inline.S8R254J70.fee from by decide +kernel]
    exact Inline.S8R254J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job71.block.oscillation=Inline.S8R254J71.fee from by decide +kernel]
    exact Inline.S8R254J71.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job72.block.oscillation=Inline.S8R254J72.fee from by decide +kernel]
    exact Inline.S8R254J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job73.block.oscillation=Inline.S8R254J73.fee from by decide +kernel]
    exact Inline.S8R254J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job74.block.oscillation=Inline.S8R254J74.fee from by decide +kernel]
    exact Inline.S8R254J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job75.block.oscillation=Inline.S8R254J75.fee from by decide +kernel]
    exact Inline.S8R254J75.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job76.block.oscillation=Inline.S8R254J76.fee from by decide +kernel]
    exact Inline.S8R254J76.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job77.block.oscillation=Inline.S8R254J77.fee from by decide +kernel]
    exact Inline.S8R254J77.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job78.block.oscillation=Inline.S8R254J78.fee from by decide +kernel]
    exact Inline.S8R254J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job79.block.oscillation=Inline.S8R254J79.fee from by decide +kernel]
    exact Inline.S8R254J79.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job80.block.oscillation=Inline.S8R254J80.fee from by decide +kernel]
    exact Inline.S8R254J80.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job81.block.oscillation=Inline.S8R254J81.fee from by decide +kernel]
    exact Inline.S8R254J81.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job82.block.oscillation=Inline.S8R254J82.fee from by decide +kernel]
    exact Inline.S8R254J82.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job83.block.oscillation=Inline.S8R254J83.fee from by decide +kernel]
    exact Inline.S8R254J83.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job84.block.oscillation=Inline.S8R254J84.fee from by decide +kernel]
    exact Inline.S8R254J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job97.block.oscillation=Inline.S8R254J97.fee from by decide +kernel]
    exact Inline.S8R254J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job98.block.oscillation=Inline.S8R254J98.fee from by decide +kernel]
    exact Inline.S8R254J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded254.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded254.job99.block.oscillation=Inline.S8R254J99.fee from by decide +kernel]
    exact Inline.S8R254J99.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R254Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R254Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R254Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R254Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J16
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job16
abbrev fee : ℚ := (5428367/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[16]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (250/1:ℚ) (978150971055555555555557255437/25707555555555555555555600000:ℚ) (8516851/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (250/1:ℚ) (978150971055555555555557255437/25707555555555555555555600000:ℚ) (8516851/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J16
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J17
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job17
abbrev fee : ℚ := (6559833/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (250/1:ℚ) (34908921954833333333333394020657/925472000000000000000001600000:ℚ) (16791809/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (250/1:ℚ) (34908921954833333333333394020657/925472000000000000000001600000:ℚ) (16791809/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J18
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job18
abbrev fee : ℚ := (2772707/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (250/1:ℚ) (17187908683833333333333363225191/462736000000000000000000800000:ℚ) (8279969/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (250/1:ℚ) (17187908683833333333333363225191/462736000000000000000000800000:ℚ) (8279969/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J19
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job19
abbrev fee : ℚ := (1679103/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (250/1:ℚ) (11357101454833333333333353091769/308490666666666666666667200000:ℚ) (16337417/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (250/1:ℚ) (11357101454833333333333353091769/308490666666666666666667200000:ℚ) (16337417/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J20
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job20
abbrev fee : ℚ := (426219/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (250/1:ℚ) (4206561946166666666666673987829/115684000000000000000000200000:ℚ) (1007727/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (250/1:ℚ) (4206561946166666666666673987829/115684000000000000000000200000:ℚ) (1007727/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J21
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job21
abbrev fee : ℚ := (6959437/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (250/1:ℚ) (33233686774166666666666724529957/925472000000000000000001600000:ℚ) (3979507/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (250/1:ℚ) (33233686774166666666666724529957/925472000000000000000001600000:ℚ) (3979507/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J22
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job22
abbrev fee : ℚ := (313549/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (250/1:ℚ) (5431047732500000000000009460347/154245333333333333333333600000:ℚ) (7860047/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (250/1:ℚ) (5431047732500000000000009460347/154245333333333333333333600000:ℚ) (7860047/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J23
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job23
abbrev fee : ℚ := (266953/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (250/1:ℚ) (863213135563063063063064567411/25012756756756756756756800000:ℚ) (7764683/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (250/1:ℚ) (863213135563063063063064567411/25012756756756756756756800000:ℚ) (7764683/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J24
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job24
abbrev fee : ℚ := (5883117/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (250/1:ℚ) (7822871409166666666666680306583/231368000000000000000000400000:ℚ) (1918177/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (250/1:ℚ) (7822871409166666666666680306583/231368000000000000000000400000:ℚ) (1918177/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J25
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job25
abbrev fee : ℚ := (6879517/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (250/1:ℚ) (378322040216049382716050042697/11425580246913580246913600000:ℚ) (15167853/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (250/1:ℚ) (378322040216049382716050042697/11425580246913580246913600000:ℚ) (15167853/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J26
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job26
abbrev fee : ℚ := (7316287/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (250/1:ℚ) (14998342439166666666666692845291/462736000000000000000000800000:ℚ) (2999263/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (250/1:ℚ) (14998342439166666666666692845291/462736000000000000000000800000:ℚ) (2999263/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J27
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job27
abbrev fee : ℚ := (10671239/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (232852074855833333333333740078031/7403776000000000000000012800000:ℚ) (1739009/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (232852074855833333333333740078031/7403776000000000000000012800000:ℚ) (1739009/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J28
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job28
abbrev fee : ℚ := (2371289/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (250/1:ℚ) (8432328586018518518518533256853/274213925925925925925926400000:ℚ) (14611163/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (250/1:ℚ) (8432328586018518518518533256853/274213925925925925925926400000:ℚ) (14611163/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J29
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job29
abbrev fee : ℚ := (918783/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (225083270305833333333333726863531/7403776000000000000000012800000:ℚ) (10223439/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (225083270305833333333333726863531/7403776000000000000000012800000:ℚ) (10223439/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J30
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job30
abbrev fee : ℚ := (521549/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (222493668789166666666667055792031/7403776000000000000000012800000:ℚ) (508521/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (222493668789166666666667055792031/7403776000000000000000012800000:ℚ) (508521/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J31
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job31
abbrev fee : ℚ := (2401323/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (250/1:ℚ) (73301355757500000000000128240177/2467925333333333333333337600000:ℚ) (5059109/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (250/1:ℚ) (73301355757500000000000128240177/2467925333333333333333337600000:ℚ) (5059109/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J32
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job32
abbrev fee : ℚ := (558667/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (217314465755833333333333713649031/7403776000000000000000012800000:ℚ) (2516703/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (250/1:ℚ) (217314465755833333333333713649031/7403776000000000000000012800000:ℚ) (2516703/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J33
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job33
abbrev fee : ℚ := (327513/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (214724864239166666666667042577531/7403776000000000000000012800000:ℚ) (10016181/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (214724864239166666666667042577531/7403776000000000000000012800000:ℚ) (10016181/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J34
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job34
abbrev fee : ℚ := (6591467/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (209545661205833333333333700434531/7403776000000000000000012800000:ℚ) (704703/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (250/1:ℚ) (209545661205833333333333700434531/7403776000000000000000012800000:ℚ) (704703/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J35
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job35
abbrev fee : ℚ := (1833009/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (250/1:ℚ) (205661258930833333333333693827281/7403776000000000000000012800000:ℚ) (12086471/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (250/1:ℚ) (205661258930833333333333693827281/7403776000000000000000012800000:ℚ) (12086471/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J36
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job36
abbrev fee : ℚ := (26907/156250000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (250/1:ℚ) (195756726726166666666667010109381/7403776000000000000000012800000:ℚ) (30617/312500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (250/1:ℚ) (195756726726166666666667010109381/7403776000000000000000012800000:ℚ) (30617/312500:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J37
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job37
abbrev fee : ℚ := (41151/200000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (250/1:ℚ) (64389041736500000000000113012627/2467925333333333333333337600000:ℚ) (2437687/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (250/1:ℚ) (64389041736500000000000113012627/2467925333333333333333337600000:ℚ) (2437687/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J38
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job38
abbrev fee : ℚ := (1230561/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (250/1:ℚ) (190577523692833333333333667966381/7403776000000000000000012800000:ℚ) (4852359/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (250/1:ℚ) (190577523692833333333333667966381/7403776000000000000000012800000:ℚ) (4852359/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J39
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job39
abbrev fee : ℚ := (1885517/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (250/1:ℚ) (63094240978166666666666777476877/2467925333333333333333337600000:ℚ) (426909/6250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (250/1:ℚ) (63094240978166666666666777476877/2467925333333333333333337600000:ℚ) (426909/6250000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J40
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job40
abbrev fee : ℚ := (3224507/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (250/1:ℚ) (186693121417833333333333661359131/7403776000000000000000012800000:ℚ) (4818439/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (250/1:ℚ) (186693121417833333333333661359131/7403776000000000000000012800000:ℚ) (4818439/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J41
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job41
abbrev fee : ℚ := (3863783/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (250/1:ℚ) (184103519901166666666666990287631/7403776000000000000000012800000:ℚ) (4796217/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (250/1:ℚ) (184103519901166666666666990287631/7403776000000000000000012800000:ℚ) (4796217/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J42
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job42
abbrev fee : ℚ := (463199/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (250/1:ℚ) (60504639461500000000000106405377/2467925333333333333333337600000:ℚ) (9548599/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (250/1:ℚ) (60504639461500000000000106405377/2467925333333333333333337600000:ℚ) (9548599/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J42
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J43
abbrev r := ClosedCusp.ActualS8Row247.row
abbrev job := ClosedCusp.ActualS8Row247.job43
abbrev fee : ℚ := (2777569/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row247.plan.jobs[43]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (250/1:ℚ) (178924316867833333333333648144631/7403776000000000000000012800000:ℚ) (9505361/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (250/1:ℚ) (178924316867833333333333648144631/7403776000000000000000012800000:ℚ) (9505361/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 43
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R247J43
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R247Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded247.plan
abbrev r:=ClosedCusp.Funded247.r
def slots : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job16.block.oscillation=Inline.S8R247J16.fee from by decide +kernel]
    exact Inline.S8R247J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job17.block.oscillation=Inline.S8R247J17.fee from by decide +kernel]
    exact Inline.S8R247J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job18.block.oscillation=Inline.S8R247J18.fee from by decide +kernel]
    exact Inline.S8R247J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job19.block.oscillation=Inline.S8R247J19.fee from by decide +kernel]
    exact Inline.S8R247J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job20.block.oscillation=Inline.S8R247J20.fee from by decide +kernel]
    exact Inline.S8R247J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job21.block.oscillation=Inline.S8R247J21.fee from by decide +kernel]
    exact Inline.S8R247J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job22.block.oscillation=Inline.S8R247J22.fee from by decide +kernel]
    exact Inline.S8R247J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job23.block.oscillation=Inline.S8R247J23.fee from by decide +kernel]
    exact Inline.S8R247J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job24.block.oscillation=Inline.S8R247J24.fee from by decide +kernel]
    exact Inline.S8R247J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job25.block.oscillation=Inline.S8R247J25.fee from by decide +kernel]
    exact Inline.S8R247J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job26.block.oscillation=Inline.S8R247J26.fee from by decide +kernel]
    exact Inline.S8R247J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job27.block.oscillation=Inline.S8R247J27.fee from by decide +kernel]
    exact Inline.S8R247J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job28.block.oscillation=Inline.S8R247J28.fee from by decide +kernel]
    exact Inline.S8R247J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job29.block.oscillation=Inline.S8R247J29.fee from by decide +kernel]
    exact Inline.S8R247J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job30.block.oscillation=Inline.S8R247J30.fee from by decide +kernel]
    exact Inline.S8R247J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job31.block.oscillation=Inline.S8R247J31.fee from by decide +kernel]
    exact Inline.S8R247J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job32.block.oscillation=Inline.S8R247J32.fee from by decide +kernel]
    exact Inline.S8R247J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job33.block.oscillation=Inline.S8R247J33.fee from by decide +kernel]
    exact Inline.S8R247J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job34.block.oscillation=Inline.S8R247J34.fee from by decide +kernel]
    exact Inline.S8R247J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job35.block.oscillation=Inline.S8R247J35.fee from by decide +kernel]
    exact Inline.S8R247J35.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job36.block.oscillation=Inline.S8R247J36.fee from by decide +kernel]
    exact Inline.S8R247J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job37.block.oscillation=Inline.S8R247J37.fee from by decide +kernel]
    exact Inline.S8R247J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job38.block.oscillation=Inline.S8R247J38.fee from by decide +kernel]
    exact Inline.S8R247J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job39.block.oscillation=Inline.S8R247J39.fee from by decide +kernel]
    exact Inline.S8R247J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job40.block.oscillation=Inline.S8R247J40.fee from by decide +kernel]
    exact Inline.S8R247J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job41.block.oscillation=Inline.S8R247J41.fee from by decide +kernel]
    exact Inline.S8R247J41.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job42.block.oscillation=Inline.S8R247J42.fee from by decide +kernel]
    exact Inline.S8R247J42.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded247.job43.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded247.job43.block.oscillation=Inline.S8R247J43.fee from by decide +kernel]
    exact Inline.S8R247J43.full pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R247Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R247Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R247Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R247Funded
