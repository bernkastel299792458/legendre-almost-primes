import S8.RealRows.Funded279
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.Range
import S8.RealRows.ActualS8Row279
import PrimeAlternative.SmoothSquares.GEPhysical
import PrimeAlternative.SmoothSquares.Direct
import PrimeAlternative.SmoothSquares.FinitePhysical
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J54
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job54
abbrev fee : ℚ := (318954337744479/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4798537333333333333333341673/15038920000000000000000026000:ℚ) (4798537333333333333333341673/15038920000000000000000026000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[54]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4798537333333333333333341673/15038920000000000000000026000:ℚ) (4798537333333333333333341673/15038920000000000000000026000:ℚ) (290/1:ℚ) (148754657333333333333333591863/3213444444444444444444450000:ℚ) (3658057/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4798537333333333333333341673/15038920000000000000000026000:ℚ) (4798537333333333333333341673/15038920000000000000000026000:ℚ) (290/1:ℚ) (148754657333333333333333591863/3213444444444444444444450000:ℚ) (3658057/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J54
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J55
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job55
abbrev fee : ℚ := (322924955873141/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[55]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) (290/1:ℚ) (1569015658333333333333336061447/34276740740740740740740800000:ℚ) (1124491/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (50613408333333333333333421337/160415146666666666666666944000:ℚ) (50613408333333333333333421337/160415146666666666666666944000:ℚ) (290/1:ℚ) (1569015658333333333333336061447/34276740740740740740740800000:ℚ) (1124491/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J55
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J56
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job56
abbrev fee : ℚ := (654173852271641/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (75063627666666666666666797243/240622720000000000000000416000:ℚ) (75063627666666666666666797243/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[56]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (75063627666666666666666797243/240622720000000000000000416000:ℚ) (75063627666666666666666797243/240622720000000000000000416000:ℚ) (290/1:ℚ) (2326972457666666666666670714533/51415111111111111111111200000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (75063627666666666666666797243/240622720000000000000000416000:ℚ) (75063627666666666666666797243/240622720000000000000000416000:ℚ) (290/1:ℚ) (2326972457666666666666670714533/51415111111111111111111200000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J56
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J57
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job57
abbrev fee : ℚ := (134813224916699/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[57]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) (290/1:ℚ) (4586498039666666666666674648991/102830222222222222222222400000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (147951549666666666666666924161/481245440000000000000000832000:ℚ) (147951549666666666666666924161/481245440000000000000000832000:ℚ) (290/1:ℚ) (4586498039666666666666674648991/102830222222222222222222400000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J57
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J58
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job58
abbrev fee : ℚ := (671970226106969/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4075036555555555555555562651/13367928888888888888888912000:ℚ) (4075036555555555555555562651/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[58]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4075036555555555555555562651/13367928888888888888888912000:ℚ) (4075036555555555555555562651/13367928888888888888888912000:ℚ) (290/1:ℚ) (126326133222222222222222442181/2856395061728395061728400000:ℚ) (536791/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4075036555555555555555562651/13367928888888888888888912000:ℚ) (4075036555555555555555562651/13367928888888888888888912000:ℚ) (290/1:ℚ) (126326133222222222222222442181/2856395061728395061728400000:ℚ) (536791/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J58
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J59
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job59
abbrev fee : ℚ := (277235731596553/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[59]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) (290/1:ℚ) (4480293920333333333333341138441/102830222222222222222222400000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (144525610333333333333333585111/481245440000000000000000832000:ℚ) (144525610333333333333333585111/481245440000000000000000832000:ℚ) (290/1:ℚ) (4480293920333333333333341138441/102830222222222222222222400000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J59
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J60
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job60
abbrev fee : ℚ := (691535747447681/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (71637688333333333333333458193/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[60]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (71637688333333333333333458193/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (290/1:ℚ) (2220768338333333333333337203983/51415111111111111111111200000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (71637688333333333333333458193/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (290/1:ℚ) (2220768338333333333333337203983/51415111111111111111111200000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J60
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J61
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job61
abbrev fee : ℚ := (11432885002167/20000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[61]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (290/1:ℚ) (1453248328333333333333335867697/34276740740740740740740800000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (47033223666666666666666748687/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (290/1:ℚ) (1453248328333333333333335867697/34276740740740740740740800000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J61
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J62
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job62
abbrev fee : ℚ := (357579549887347/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[62]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (290/1:ℚ) (534744161666666666666667599777/12853777777777777777777800000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (290/1:ℚ) (534744161666666666666667599777/12853777777777777777777800000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J62
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J63
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job63
abbrev fee : ℚ := (365139501414069/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[63]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (290/1:ℚ) (4196161601666666666666673993341/102830222222222222222222400000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (290/1:ℚ) (4196161601666666666666673993341/102830222222222222222222400000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J63
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J64
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job64
abbrev fee : ℚ := (497074098429447/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[64]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (290/1:ℚ) (685728318333333333333334531411/17138370370370370370370400000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (22583004333333333333333372781/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (290/1:ℚ) (685728318333333333333334531411/17138370370370370370370400000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J64
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J65
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job65
abbrev fee : ℚ := (405003825663/781250000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[65]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (290/1:ℚ) (108988600495495495495495686043/2779195195195195195195200000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (3615812333333333333333339653/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (290/1:ℚ) (108988600495495495495495686043/2779195195195195195195200000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J65
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J66
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job66
abbrev fee : ℚ := (556666484476343/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[66]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (290/1:ℚ) (987696631666666666666668394679/25707555555555555555555600000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (33018021666666666666666724409/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (290/1:ℚ) (987696631666666666666668394679/25707555555555555555555600000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J66
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J67
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job67
abbrev fee : ℚ := (632549853189199/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1609371814814814814814817631/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[67]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1609371814814814814814817631/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (290/1:ℚ) (429888315000000000000000752649/11425580246913580246913600000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1609371814814814814814817631/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (290/1:ℚ) (429888315000000000000000752649/11425580246913580246913600000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J67
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J68
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job68
abbrev fee : ℚ := (25819297228781/40000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64091705666666666666666778893/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[68]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (64091705666666666666666778893/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (290/1:ℚ) (1893601571666666666666669984483/51415111111111111111111200000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (64091705666666666666666778893/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (290/1:ℚ) (1893601571666666666666669984483/51415111111111111111111200000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J68
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J69
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job69
abbrev fee : ℚ := (749620054697261/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[69]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (29397916538333333333333384898103/822641777777777777777779200000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (996444432333333333333335079913/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (29397916538333333333333384898103/822641777777777777777779200000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J69
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J70
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job70
abbrev fee : ℚ := (121237569899651/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35986481888888888888888952019/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[70]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (35986481888888888888888952019/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (290/1:ℚ) (3193731445000000000000005606567/91404641975308641975308800000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (35986481888888888888888952019/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (290/1:ℚ) (3193731445000000000000005606567/91404641975308641975308800000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J70
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J71
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job71
abbrev fee : ℚ := (259987504783913/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[71]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (28416416238333333333333383239603/822641777777777777777779200000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (949975580333333333333335000813/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (28416416238333333333333383239603/822641777777777777777779200000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J71
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J72
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job72
abbrev fee : ℚ := (122931166759001/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[72]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (28089249471666666666666716020103/822641777777777777777779200000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (935719925666666666666668309913/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (28089249471666666666666716020103/822641777777777777777779200000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J72
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J73
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job73
abbrev fee : ℚ := (144750142573273/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[73]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (290/1:ℚ) (9254027568333333333333349600201/274213925925925925925926400000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (308388719666666666666667208471/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (290/1:ℚ) (9254027568333333333333349600201/274213925925925925925926400000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J73
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J74
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job74
abbrev fee : ℚ := (140823087335269/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[74]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (27434915938333333333333381581103/822641777777777777777779200000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (910910504333333333333334934513/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (290/1:ℚ) (27434915938333333333333381581103/822641777777777777777779200000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J74
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J75
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job75
abbrev fee : ℚ := (276384692622057/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[75]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (27107749171666666666666714361603/822641777777777777777779200000:ℚ) (314863/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (896654849666666666666668243613/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (27107749171666666666666714361603/822641777777777777777779200000:ℚ) (314863/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J75
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J76
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job76
abbrev fee : ℚ := (136443822934643/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[76]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (290/1:ℚ) (8926860801666666666666682380701/274213925925925925925926400000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (294133065000000000000000517571/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (290/1:ℚ) (8926860801666666666666682380701/274213925925925925925926400000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J76
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J77
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job77
abbrev fee : ℚ := (54120554162367/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[77]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (26453415638333333333333379922603/822641777777777777777779200000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (868143540333333333333334861813/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (26453415638333333333333379922603/822641777777777777777779200000:ℚ) (9974937/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J77
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J78
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job78
abbrev fee : ℚ := (183506217535789/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[78]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (290/1:ℚ) (25962665488333333333333379093353/822641777777777777777779200000:ℚ) (12155689/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (848611002333333333333334828663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (290/1:ℚ) (25962665488333333333333379093353/822641777777777777777779200000:ℚ) (12155689/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J78
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J79
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job79
abbrev fee : ℚ := (362786952247041/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (838057235666666666666668144163/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[79]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (838057235666666666666668144163/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (290/1:ℚ) (25635498721666666666666711873853/822641777777777777777779200000:ℚ) (4926617/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (838057235666666666666668144163/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (290/1:ℚ) (25635498721666666666666711873853/822641777777777777777779200000:ℚ) (4926617/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J79
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J80
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job80
abbrev fee : ℚ := (74059087330749/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (273366564333333333333333815621/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[80]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (273366564333333333333333815621/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (290/1:ℚ) (8436110651666666666666681551451/274213925925925925925926400000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (273366564333333333333333815621/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (290/1:ℚ) (8436110651666666666666681551451/274213925925925925925926400000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J80
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J81
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job81
abbrev fee : ℚ := (296280316018343/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[81]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24981165188333333333333377434853/822641777777777777777779200000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24981165188333333333333377434853/822641777777777777777779200000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J81
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J82
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job82
abbrev fee : ℚ := (24791179975379/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[82]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24490415038333333333333376605603/822641777777777777777779200000:ℚ) (9293/78125:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24490415038333333333333376605603/822641777777777777777779200000:ℚ) (9293/78125:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J82
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J83
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job83
abbrev fee : ℚ := (201123769768613/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[83]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24048489743666666666666709187703/822641777777777777777779200000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (775757733666666666666668038313/3849963520000000000000006656000:ℚ) (290/1:ℚ) (24048489743666666666666709187703/822641777777777777777779200000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J83
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J84
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job84
abbrev fee : ℚ := (403387049039291/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[84]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (290/1:ℚ) (7868854816333333333333347256601/274213925925925925925926400000:ℚ) (150007/1562500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (253834026333333333333333782471/1283321173333333333333335552000:ℚ) (290/1:ℚ) (7868854816333333333333347256601/274213925925925925925926400000:ℚ) (150007/1562500:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J84
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J85
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job85
abbrev fee : ℚ := (202377193393627/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[85]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (290/1:ℚ) (23164639154333333333333374351903/822641777777777777777779200000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (747246424333333333333334656513/3849963520000000000000006656000:ℚ) (290/1:ℚ) (23164639154333333333333374351903/822641777777777777777779200000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J85
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J86
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job86
abbrev fee : ℚ := (81268568578459/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19810561342342342342342377449/104053068108108108108108288000:ℚ) (19810561342342342342342377449/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[86]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (19810561342342342342342377449/104053068108108108108108288000:ℚ) (19810561342342342342342377449/104053068108108108108108288000:ℚ) (290/1:ℚ) (614127401612612612612613700919/22233561561561561561561600000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (19810561342342342342342377449/104053068108108108108108288000:ℚ) (19810561342342342342342377449/104053068108108108108108288000:ℚ) (290/1:ℚ) (614127401612612612612613700919/22233561561561561561561600000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J86
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J87
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job87
abbrev fee : ℚ := (102037864250413/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (79859457222222222222222363857/427773724444444444444445184000:ℚ) (79859457222222222222222363857/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[87]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (79859457222222222222222363857/427773724444444444444445184000:ℚ) (79859457222222222222222363857/427773724444444444444445184000:ℚ) (290/1:ℚ) (2475643173888888888888893279567/91404641975308641975308800000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (79859457222222222222222363857/427773724444444444444445184000:ℚ) (79859457222222222222222363857/427773724444444444444445184000:ℚ) (290/1:ℚ) (2475643173888888888888893279567/91404641975308641975308800000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J87
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J88
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job88
abbrev fee : ℚ := (484982212132909/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[88]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (290/1:ℚ) (1359816973666666666666669080833/51415111111111111111111200000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (290/1:ℚ) (1359816973666666666666669080833/51415111111111111111111200000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J88
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J89
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job89
abbrev fee : ℚ := (84120353469293/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[89]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (290/1:ℚ) (21118596064333333333333370872153/822641777777777777777779200000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (681245034333333333333334544263/3849963520000000000000006656000:ℚ) (290/1:ℚ) (21118596064333333333333370872153/822641777777777777777779200000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J89
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J90
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job90
abbrev fee : ℚ := (11497419115989/25000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[90]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (290/1:ℚ) (20791429297666666666666703652653/822641777777777777777779200000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (290/1:ℚ) (20791429297666666666666703652653/822641777777777777777779200000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J90
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J91
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job91
abbrev fee : ℚ := (29026419852379/40000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[91]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) (290/1:ℚ) (209418009666666666666667039793/8569185185185185185185200000:ℚ) (614097/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6755419666666666666666678703/40103786666666666666666736000:ℚ) (6755419666666666666666678703/40103786666666666666666736000:ℚ) (290/1:ℚ) (209418009666666666666667039793/8569185185185185185185200000:ℚ) (614097/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J91
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J92
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job92
abbrev fee : ℚ := (3337423/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[92]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) (290/1:ℚ) (4858171644333333333333342001357/205660444444444444444444800000:ℚ) (9215949/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (156715214333333333333333612947/962490880000000000000001664000:ℚ) (156715214333333333333333612947/962490880000000000000001664000:ℚ) (290/1:ℚ) (4858171644333333333333342001357/205660444444444444444444800000:ℚ) (9215949/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J92
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J93
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job93
abbrev fee : ℚ := (345451749821287/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[93]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) (290/1:ℚ) (9528347477666666666666683687289/411320888888888888888889600000:ℚ) (5619377/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) (290/1:ℚ) (9528347477666666666666683687289/411320888888888888888889600000:ℚ) (5619377/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J93
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J94
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job94
abbrev fee : ℚ := (3519503/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (36274500333333333333333398293/240622720000000000000000416000:ℚ) (36274500333333333333333398293/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[94]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (36274500333333333333333398293/240622720000000000000000416000:ℚ) (36274500333333333333333398293/240622720000000000000000416000:ℚ) (290/1:ℚ) (1124509510333333333333335347083/51415111111111111111111200000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (36274500333333333333333398293/240622720000000000000000416000:ℚ) (36274500333333333333333398293/240622720000000000000000416000:ℚ) (290/1:ℚ) (1124509510333333333333335347083/51415111111111111111111200000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J94
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J97
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job97
abbrev fee : ℚ := (66242533517089/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (540023916666666666666667637/3759730000000000000000006500:ℚ) (540023916666666666666667637/3759730000000000000000006500:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(33014499/100000000:ℚ)),
  (1,(125438471/100000000:ℚ)),
  (2,(72073459/25000000:ℚ)),
  (2,(283237229/50000000:ℚ)),
  (2,(1043961267/100000000:ℚ)),
  (2,(926369387/50000000:ℚ)),
  (2,(25739261/800000:ℚ)),
  (2,(1378756543/25000000:ℚ)),
  (4,(1768505637/20000000:ℚ)),
  (4,(13724911523/100000000:ℚ)),
  (4,(10622706989/50000000:ℚ)),
  (4,(32834652287/100000000:ℚ)),
  (4,(50857766419/100000000:ℚ)),
  (4,(78602894773/100000000:ℚ)),
  (4,(121352935163/100000000:ℚ)),
  (4,(18725259373/10000000:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ)),
  (0,(4319626893/1562500:ℚ))],(4319626893/1562500:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (540023916666666666666667637/3759730000000000000000006500:ℚ) (540023916666666666666667637/3759730000000000000000006500:ℚ) (279/1:ℚ) (290/1:ℚ) (16740741416666666666666696747/803361111111111111111112500:ℚ) (1787943/25000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (540023916666666666666667637/3759730000000000000000006500:ℚ) (540023916666666666666667637/3759730000000000000000006500:ℚ) (279/1:ℚ) (290/1:ℚ) (16740741416666666666666696747/803361111111111111111112500:ℚ) (1787943/25000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J97
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J98
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job98
abbrev fee : ℚ := (132127468446589/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(34024469/100000000:ℚ)),
  (1,(129275849/100000000:ℚ)),
  (2,(297113241/100000000:ℚ)),
  (2,(583803887/100000000:ℚ)),
  (2,(1075897839/100000000:ℚ)),
  (2,(954708621/50000000:ℚ)),
  (2,(1657916831/50000000:ℚ)),
  (2,(1136748063/20000000:ℚ)),
  (4,(9113036343/100000000:ℚ)),
  (4,(14144780191/100000000:ℚ)),
  (4,(273691847/1250000:ℚ)),
  (4,(33839120817/100000000:ℚ)),
  (4,(52402504441/100000000:ℚ)),
  (4,(202454603/250000:ℚ)),
  (4,(25003835423/20000000:ℚ)),
  (4,(96452355377/50000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ)),
  (0,(259165816697/100000000:ℚ))],(259165816697/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) (279/1:ℚ) (290/1:ℚ) (2089712841666666666666670428341/102830222222222222222222400000:ℚ) (1773569/25000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (67410091666666666666666788011/481245440000000000000000832000:ℚ) (67410091666666666666666788011/481245440000000000000000832000:ℚ) (279/1:ℚ) (290/1:ℚ) (2089712841666666666666670428341/102830222222222222222222400000:ℚ) (1773569/25000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J98
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J99
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job99
abbrev fee : ℚ := (585701514521851/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848203307692307692307693837/6169813333333333333333344000:ℚ) (848203307692307692307693837/6169813333333333333333344000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(34800321/100000000:ℚ)),
  (1,(132223697/100000000:ℚ)),
  (2,(37986031/12500000:ℚ)),
  (2,(149279059/25000000:ℚ)),
  (2,(17194239/1562500:ℚ)),
  (2,(244119657/12500000:ℚ)),
  (2,(27131551/800000:ℚ)),
  (2,(1453336343/25000000:ℚ)),
  (4,(932083887/10000000:ℚ)),
  (4,(7233660223/50000000:ℚ)),
  (4,(2799327809/12500000:ℚ)),
  (4,(34610746711/100000000:ℚ)),
  (4,(10717865793/20000000:ℚ)),
  (4,(82809718639/100000000:ℚ)),
  (4,(127836255509/100000000:ℚ)),
  (4,(197247779091/100000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ)),
  (0,(49409108623/20000000:ℚ))],(49409108623/20000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (848203307692307692307693837/6169813333333333333333344000:ℚ) (848203307692307692307693837/6169813333333333333333344000:ℚ) (279/1:ℚ) (290/1:ℚ) (341825933000000000000000616311/17138370370370370370370400000:ℚ) (3519073/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (848203307692307692307693837/6169813333333333333333344000:ℚ) (848203307692307692307693837/6169813333333333333333344000:ℚ) (279/1:ℚ) (290/1:ℚ) (341825933000000000000000616311/17138370370370370370370400000:ℚ) (3519073/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J99
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J100
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job100
abbrev fee : ℚ := (478603958621739/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[100]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(18094159/50000000:ℚ)),
  (1,(17187173/12500000:ℚ)),
  (2,(316008703/100000000:ℚ)),
  (2,(310465983/50000000:ℚ)),
  (2,(4470006/390625:ℚ)),
  (2,(406170027/20000000:ℚ)),
  (2,(3526710187/100000000:ℚ)),
  (2,(377825513/6250000:ℚ)),
  (4,(75723411/781250:ℚ)),
  (4,(7522171719/50000000:ℚ)),
  (4,(5821955643/25000000:ℚ)),
  (4,(35991181789/100000000:ℚ)),
  (4,(27856441747/50000000:ℚ)),
  (4,(43040274299/50000000:ℚ)),
  (4,(132877373409/100000000:ℚ)),
  (4,(25627473091/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ)),
  (0,(28443466657/12500000:ℚ))],(28443466657/12500000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 4 r adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (279/1:ℚ) (290/1:ℚ) (441254961000000000000000797723/22851160493827160493827200000:ℚ) (6983327/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (1094925461538461538461540441/8226417777777777777777792000:ℚ) (1094925461538461538461540441/8226417777777777777777792000:ℚ) (279/1:ℚ) (290/1:ℚ) (441254961000000000000000797723/22851160493827160493827200000:ℚ) (6983327/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J100
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J101
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job101
abbrev fee : ℚ := (6559929/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[101]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(37738981/100000000:ℚ)),
  (1,(35847281/25000000:ℚ)),
  (2,(329549623/100000000:ℚ)),
  (2,(647538797/100000000:ℚ)),
  (2,(596677761/50000000:ℚ)),
  (2,(2117871723/100000000:ℚ)),
  (2,(3677829129/100000000:ℚ)),
  (2,(394015273/6250000:ℚ)),
  (4,(10107922751/100000000:ℚ)),
  (4,(7844495519/50000000:ℚ)),
  (4,(12142850937/50000000:ℚ)),
  (4,(9383349477/25000000:ℚ)),
  (4,(58085762733/100000000:ℚ)),
  (4,(89735754291/100000000:ℚ)),
  (4,(138511175219/100000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ)),
  (0,(41718368139/20000000:ℚ))],(41718368139/20000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (3836400897666666666666673619357/205660444444444444444444800000:ℚ) (862931/12500000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (123754867666666666666666890947/962490880000000000000001664000:ℚ) (123754867666666666666666890947/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (3836400897666666666666673619357/205660444444444444444444800000:ℚ) (862931/12500000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J101
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J17
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job17
abbrev fee : ℚ := (26671/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1419928004333333333333335791013/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[17]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14991797/50000000:ℚ)),
  (1,(56961279/50000000:ℚ)),
  (2,(130913471/50000000:ℚ)),
  (2,(128617279/25000000:ℚ)),
  (2,(474060059/50000000:ℚ)),
  (2,(841323793/50000000:ℚ)),
  (2,(1461016321/50000000:ℚ)),
  (2,(1252179423/25000000:ℚ)),
  (4,(8030737477/100000000:ℚ)),
  (4,(12464892283/100000000:ℚ)),
  (4,(9647486481/50000000:ℚ)),
  (4,(7455064523/25000000:ℚ)),
  (4,(2905314343/6250000:ℚ)),
  (4,(1441442209/2000000:ℚ)),
  (4,(11144525561/10000000:ℚ)),
  (4,(172099452923/100000000:ℚ)),
  (4,(265588968113/100000000:ℚ)),
  (4,(204864689347/50000000:ℚ)),
  (4,(315996667209/50000000:ℚ)),
  (4,(24368683763/2500000:ℚ)),
  (4,(1503327904089/100000000:ℚ)),
  (4,(2318496367169/100000000:ℚ)),
  (4,(3575647054449/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ)),
  (0,(4234547955349/100000000:ℚ))],(4234547955349/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1419928004333333333333335791013/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (279/1:ℚ) (290/1:ℚ) (2251536871666666666666670545087/68553481481481481481481600000:ℚ) (7788687/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1419928004333333333333335791013/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (279/1:ℚ) (290/1:ℚ) (2251536871666666666666670545087/68553481481481481481481600000:ℚ) (7788687/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J17
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J18
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job18
abbrev fee : ℚ := (52723/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (88580597666666666666666819993/240622720000000000000000416000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[18]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14786799/50000000:ℚ)),
  (1,(112364781/100000000:ℚ)),
  (2,(129123361/50000000:ℚ)),
  (2,(126858567/25000000:ℚ)),
  (2,(935155529/100000000:ℚ)),
  (2,(51863721/3125000:ℚ)),
  (2,(2882076783/100000000:ℚ)),
  (2,(4940228513/100000000:ℚ)),
  (4,(247528913/3125000:ℚ)),
  (4,(12294447413/100000000:ℚ)),
  (4,(9515566803/50000000:ℚ)),
  (4,(7353124011/25000000:ℚ)),
  (4,(22927667091/50000000:ℚ)),
  (4,(35550169801/50000000:ℚ)),
  (4,(109946080467/100000000:ℚ)),
  (4,(84893511763/50000000:ℚ)),
  (4,(131011208693/50000000:ℚ)),
  (4,(101057194119/25000000:ℚ)),
  (4,(623510069489/100000000:ℚ)),
  (4,(9616642313/1000000:ℚ)),
  (4,(741575435483/50000000:ℚ)),
  (4,(228737904727/10000000:ℚ)),
  (4,(3527657524391/100000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ)),
  (0,(2104783017041/50000000:ℚ))],(2104783017041/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (88580597666666666666666819993/240622720000000000000000416000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (13591012921666666666666690075397/411320888888888888888889600000:ℚ) (1941281/25000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (88580597666666666666666819993/240622720000000000000000416000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (13591012921666666666666690075397/411320888888888888888889600000:ℚ) (1941281/25000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J18
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J20
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job20
abbrev fee : ℚ := (257149/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (707857283666666666666667892019/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[20]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(28845089/100000000:ℚ)),
  (1,(109596813/100000000:ℚ)),
  (2,(251885131/100000000:ℚ)),
  (2,(494934249/100000000:ℚ)),
  (2,(456059561/50000000:ℚ)),
  (2,(1618755903/100000000:ℚ)),
  (2,(702770091/25000000:ℚ)),
  (2,(963706411/20000000:ℚ)),
  (4,(3862901479/50000000:ℚ)),
  (4,(11991588811/100000000:ℚ)),
  (4,(18562325019/100000000:ℚ)),
  (4,(28687955351/100000000:ℚ)),
  (4,(8947487619/20000000:ℚ)),
  (4,(69375921379/100000000:ℚ)),
  (4,(107286365771/100000000:ℚ)),
  (4,(165684952751/100000000:ℚ)),
  (4,(255695982093/100000000:ℚ)),
  (4,(197235971367/50000000:ℚ)),
  (4,(24338514777/4000000:ℚ)),
  (4,(23461454879/2500000:ℚ)),
  (4,(1447362208117/100000000:ℚ)),
  (4,(44643706713/2000000:ℚ)),
  (4,(860634286889/25000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ)),
  (0,(2097352689967/50000000:ℚ))],(2097352689967/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (707857283666666666666667892019/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (279/1:ℚ) (290/1:ℚ) (4584865435000000000000007895049/137106962962962962962963200000:ℚ) (3859317/50000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (707857283666666666666667892019/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (279/1:ℚ) (290/1:ℚ) (4584865435000000000000007895049/137106962962962962962963200000:ℚ) (3859317/50000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J20
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J21
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job21
abbrev fee : ℚ := (129893/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1413076125666666666666669112913/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[21]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(88927/312500:ℚ)),
  (1,(108120903/100000000:ℚ)),
  (2,(49698613/20000000:ℚ)),
  (2,(488269107/100000000:ℚ)),
  (2,(224958967/25000000:ℚ)),
  (2,(159695657/10000000:ℚ)),
  (2,(2773224329/100000000:ℚ)),
  (2,(4753642229/100000000:ℚ)),
  (4,(3810880863/50000000:ℚ)),
  (4,(1478762679/12500000:ℚ)),
  (4,(18312351369/100000000:ℚ)),
  (4,(3537702833/12500000:ℚ)),
  (4,(22070395691/50000000:ℚ)),
  (4,(68455118429/100000000:ℚ)),
  (4,(10586579387/10000000:ℚ)),
  (4,(163493746127/100000000:ℚ)),
  (4,(252316382439/100000000:ℚ)),
  (4,(97314914621/25000000:ℚ)),
  (4,(300212125793/50000000:ℚ)),
  (4,(926060815497/100000000:ℚ)),
  (4,(714121364981/50000000:ℚ)),
  (4,(275337373559/12500000:ℚ)),
  (4,(849265730321/25000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ)),
  (0,(4169897769271/100000000:ℚ))],(4169897769271/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1413076125666666666666669112913/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (6918193998333333333333345245011/205660444444444444444444800000:ℚ) (7695701/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1413076125666666666666669112913/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (6918193998333333333333345245011/205660444444444444444444800000:ℚ) (7695701/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J21
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J22
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job22
abbrev fee : ℚ := (16547/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (39178824555555555555555623383/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[22]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(28075303/100000000:ℚ)),
  (1,(21334403/20000000:ℚ)),
  (2,(122581551/50000000:ℚ)),
  (2,(96345199/20000000:ℚ)),
  (2,(443888751/50000000:ℚ)),
  (2,(1575556349/100000000:ℚ)),
  (2,(1368030691/50000000:ℚ)),
  (2,(2344970219/50000000:ℚ)),
  (4,(7519625333/100000000:ℚ)),
  (4,(11671570643/100000000:ℚ)),
  (4,(18066954361/100000000:ℚ)),
  (4,(27922363147/100000000:ℚ)),
  (4,(10888763247/25000000:ℚ)),
  (4,(67551138407/100000000:ℚ)),
  (4,(104471166473/100000000:ℚ)),
  (4,(32268510279/20000000:ℚ)),
  (4,(124499244779/50000000:ℚ)),
  (4,(384142539089/100000000:ℚ)),
  (4,(9258318719/1562500:ℚ)),
  (4,(913889777279/100000000:ℚ)),
  (4,(1409472318033/100000000:ℚ)),
  (4,(1086875487503/50000000:ℚ)),
  (4,(3352418919089/100000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ)),
  (0,(165807956141/4000000:ℚ))],(165807956141/4000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (39178824555555555555555623383/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (13918179688333333333333357294897/411320888888888888888889600000:ℚ) (1918243/25000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (39178824555555555555555623383/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (13918179688333333333333357294897/411320888888888888888889600000:ℚ) (1918243/25000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J22
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J23
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job23
abbrev fee : ℚ := (2543/78125000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[23]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(27767281/100000000:ℚ)),
  (1,(21100337/20000000:ℚ)),
  (2,(48494669/20000000:ℚ)),
  (2,(476440837/100000000:ℚ)),
  (2,(175607487/20000000:ℚ)),
  (2,(1558270457/100000000:ℚ)),
  (2,(169127703/6250000:ℚ)),
  (2,(4638485723/100000000:ℚ)),
  (4,(7437125313/100000000:ℚ)),
  (4,(11543518411/100000000:ℚ)),
  (4,(8934368247/50000000:ℚ)),
  (4,(27616018693/100000000:ℚ)),
  (4,(4308294393/10000000:ℚ)),
  (4,(3341165393/5000000:ℚ)),
  (4,(103348899701/100000000:ℚ)),
  (4,(159611934713/100000000:ℚ)),
  (4,(246329633517/100000000:ℚ)),
  (4,(190013346371/50000000:ℚ)),
  (4,(293092483211/50000000:ℚ)),
  (4,(452050377231/50000000:ℚ)),
  (4,(1394375623409/100000000:ℚ)),
  (4,(2150468721773/100000000:ℚ)),
  (4,(1658256400643/50000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ)),
  (0,(4155140929187/100000000:ℚ))],(4155140929187/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (279/1:ℚ) (290/1:ℚ) (388888093888888888888889558327/11425580246913580246913600000:ℚ) (7650443/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (279/1:ℚ) (290/1:ℚ) (388888093888888888888889558327/11425580246913580246913600000:ℚ) (7650443/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J23
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J24
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job24
abbrev fee : ℚ := (167611/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[24]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(27398897/100000000:ℚ)),
  (1,(26025503/25000000:ℚ)),
  (2,(239256491/100000000:ℚ)),
  (2,(58764997/12500000:ℚ)),
  (2,(433194329/50000000:ℚ)),
  (2,(1537597141/100000000:ℚ)),
  (2,(2670142621/100000000:ℚ)),
  (2,(4576947703/100000000:ℚ)),
  (4,(3669229103/50000000:ℚ)),
  (4,(2847593117/25000000:ℚ)),
  (4,(17631674933/100000000:ℚ)),
  (4,(13624820779/50000000:ℚ)),
  (4,(10629268221/25000000:ℚ)),
  (4,(65949967477/100000000:ℚ)),
  (4,(20400305017/20000000:ℚ)),
  (4,(157533613733/100000000:ℚ)),
  (4,(121562063663/50000000:ℚ)),
  (4,(93770724329/25000000:ℚ)),
  (4,(289280207477/50000000:ℚ)),
  (4,(892341952437/100000000:ℚ)),
  (4,(6881204833/500000:ℚ)),
  (4,(2122501176737/100000000:ℚ)),
  (4,(3273380888117/100000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ)),
  (0,(826101365661/20000000:ℚ))],(826101365661/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (14081763071666666666666690904647/411320888888888888888889600000:ℚ) (476757/6250000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (279/1:ℚ) (290/1:ℚ) (14081763071666666666666690904647/411320888888888888888889600000:ℚ) (476757/6250000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J24
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J25
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job25
abbrev fee : ℚ := (347719/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[25]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(13518573/50000000:ℚ)),
  (1,(5136377/5000000:ℚ)),
  (2,(118048779/50000000:ℚ)),
  (2,(463912923/100000000:ℚ)),
  (2,(854949619/100000000:ℚ)),
  (2,(1517296053/100000000:ℚ)),
  (2,(329361049/12500000:ℚ)),
  (2,(2258258843/50000000:ℚ)),
  (4,(3620783809/50000000:ℚ)),
  (4,(5619991973/50000000:ℚ)),
  (4,(4349720427/25000000:ℚ)),
  (4,(26889861109/100000000:ℚ)),
  (4,(41961375319/100000000:ℚ)),
  (4,(16273079187/25000000:ℚ)),
  (4,(12584793403/12500000:ℚ)),
  (4,(621970437/400000:ℚ)),
  (4,(1499851069/625000:ℚ)),
  (4,(46278481997/12500000:ℚ)),
  (4,(571072740999/100000000:ℚ)),
  (4,(220198561099/25000000:ℚ)),
  (4,(679215930609/50000000:ℚ)),
  (4,(1047517850317/50000000:ℚ)),
  (4,(1615511635547/50000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ)),
  (0,(410598097179/10000000:ℚ))],(410598097179/10000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (7081777381666666666666678854761/205660444444444444444444800000:ℚ) (950747/12500000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (279/1:ℚ) (290/1:ℚ) (7081777381666666666666678854761/205660444444444444444444800000:ℚ) (950747/12500000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J25
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J26
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job26
abbrev fee : ℚ := (181507/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[26]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(26681873/100000000:ℚ)),
  (1,(1267221/1250000:ℚ)),
  (2,(232995191/100000000:ℚ)),
  (2,(228908509/50000000:ℚ)),
  (2,(421857709/50000000:ℚ)),
  (2,(748679247/50000000:ℚ)),
  (2,(2600265457/100000000:ℚ)),
  (2,(557146223/12500000:ℚ)),
  (4,(7146412041/100000000:ℚ)),
  (4,(11092288417/100000000:ℚ)),
  (4,(17170257089/100000000:ℚ)),
  (4,(26536523213/100000000:ℚ)),
  (4,(41415613531/100000000:ℚ)),
  (4,(64249989079/100000000:ℚ)),
  (4,(6211175047/6250000:ℚ)),
  (4,(153488049353/100000000:ℚ)),
  (4,(236884419989/100000000:ℚ)),
  (4,(365459494957/100000000:ℚ)),
  (4,(563718746373/100000000:ℚ)),
  (4,(54340793629/6250000:ℚ)),
  (4,(268188140131/20000000:ℚ)),
  (4,(1034030281237/50000000:ℚ)),
  (4,(1594710929277/50000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ)),
  (0,(4081563046777/100000000:ℚ))],(4081563046777/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (279/1:ℚ) (290/1:ℚ) (4748448818333333333333341504799/137106962962962962962963200000:ℚ) (237001/3125000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (279/1:ℚ) (290/1:ℚ) (4748448818333333333333341504799/137106962962962962962963200000:ℚ) (237001/3125000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J26
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J27
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job27
abbrev fee : ℚ := (381151/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[27]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(26332927/100000000:ℚ)),
  (1,(50025931/50000000:ℚ)),
  (2,(229948077/100000000:ℚ)),
  (2,(451829681/100000000:ℚ)),
  (2,(52042581/6250000:ℚ)),
  (2,(1477776017/100000000:ℚ)),
  (2,(2566259147/100000000:ℚ)),
  (2,(1099719713/25000000:ℚ)),
  (4,(176323779/2500000:ℚ)),
  (4,(2736805827/25000000:ℚ)),
  (4,(8472852109/50000000:ℚ)),
  (4,(26189478177/100000000:ℚ)),
  (4,(20439778329/50000000:ℚ)),
  (4,(63422628437/100000000:ℚ)),
  (4,(98102336591/100000000:ℚ)),
  (4,(151519087243/100000000:ℚ)),
  (4,(233847568231/100000000:ℚ)),
  (4,(360775800223/100000000:ℚ)),
  (4,(34780957813/6250000:ℚ)),
  (4,(214578130807/25000000:ℚ)),
  (4,(661880048697/50000000:ℚ)),
  (4,(1020782184573/50000000:ℚ)),
  (4,(3148559079919/100000000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ)),
  (0,(253578296303/6250000:ℚ))],(253578296303/6250000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (279/1:ℚ) (290/1:ℚ) (1790892268333333333333336414909/51415111111111111111111200000:ℚ) (7562277/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (279/1:ℚ) (290/1:ℚ) (1790892268333333333333336414909/51415111111111111111111200000:ℚ) (7562277/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J27
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J28
abbrev r := ClosedCusp.ActualS8Row279.row
abbrev job := ClosedCusp.ActualS8Row279.job28
abbrev fee : ℚ := (402201/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row279.plan.jobs[28]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(12995081/50000000:ℚ)),
  (1,(12343691/12500000:ℚ)),
  (2,(113477469/50000000:ℚ)),
  (2,(445948401/100000000:ℚ)),
  (2,(205460657/25000000:ℚ)),
  (2,(1458540419/100000000:ℚ)),
  (2,(158303451/6250000:ℚ)),
  (2,(4341620469/100000000:ℚ)),
  (4,(3480572909/50000000:ℚ)),
  (4,(10804727839/100000000:ℚ)),
  (4,(16725129009/100000000:ℚ)),
  (4,(25848580593/100000000:ℚ)),
  (4,(40352980453/100000000:ℚ)),
  (4,(62609888983/100000000:ℚ)),
  (4,(12106052673/12500000:ℚ)),
  (4,(18698112547/12500000:ℚ)),
  (4,(230864347229/100000000:ℚ)),
  (4,(178087407711/50000000:ℚ)),
  (4,(549399459797/100000000:ℚ)),
  (4,(423684533437/50000000:ℚ)),
  (4,(1306882875503/100000000:ℚ)),
  (4,(2015536053853/100000000:ℚ)),
  (4,(1554208933927/50000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ)),
  (0,(4033049742027/100000000:ℚ))],(4033049742027/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (279/1:ℚ) (290/1:ℚ) (14408929838333333333333358124147/411320888888888888888889600000:ℚ) (7540709/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 50
  intro n hn hc
  have lower : (((279/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(279/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((290/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (279/1:ℚ) (290/1:ℚ) (14408929838333333333333358124147/411320888888888888888889600000:ℚ) (7540709/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R279J28
end
namespace PrimeAlternative.SmoothSquares.Flexible.R279Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded279.plan
abbrev r:=ClosedCusp.Funded279.r
def slots : List ℕ := [17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job17.block.oscillation=Inline.S8R279J17.fee from by decide +kernel]
    exact Inline.S8R279J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job18.block.oscillation=Inline.S8R279J18.fee from by decide +kernel]
    exact Inline.S8R279J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job20.block.oscillation=Inline.S8R279J20.fee from by decide +kernel]
    exact Inline.S8R279J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job21.block.oscillation=Inline.S8R279J21.fee from by decide +kernel]
    exact Inline.S8R279J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job22.block.oscillation=Inline.S8R279J22.fee from by decide +kernel]
    exact Inline.S8R279J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job23.block.oscillation=Inline.S8R279J23.fee from by decide +kernel]
    exact Inline.S8R279J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job24.block.oscillation=Inline.S8R279J24.fee from by decide +kernel]
    exact Inline.S8R279J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job25.block.oscillation=Inline.S8R279J25.fee from by decide +kernel]
    exact Inline.S8R279J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job26.block.oscillation=Inline.S8R279J26.fee from by decide +kernel]
    exact Inline.S8R279J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job27.block.oscillation=Inline.S8R279J27.fee from by decide +kernel]
    exact Inline.S8R279J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job28.block.oscillation=Inline.S8R279J28.fee from by decide +kernel]
    exact Inline.S8R279J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job54.block.oscillation=Inline.S8R279J54.fee from by decide +kernel]
    exact Inline.S8R279J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job55.block.oscillation=Inline.S8R279J55.fee from by decide +kernel]
    exact Inline.S8R279J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job56.block.oscillation=Inline.S8R279J56.fee from by decide +kernel]
    exact Inline.S8R279J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job57.block.oscillation=Inline.S8R279J57.fee from by decide +kernel]
    exact Inline.S8R279J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job58.block.oscillation=Inline.S8R279J58.fee from by decide +kernel]
    exact Inline.S8R279J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job59.block.oscillation=Inline.S8R279J59.fee from by decide +kernel]
    exact Inline.S8R279J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job60.block.oscillation=Inline.S8R279J60.fee from by decide +kernel]
    exact Inline.S8R279J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job61.block.oscillation=Inline.S8R279J61.fee from by decide +kernel]
    exact Inline.S8R279J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job62.block.oscillation=Inline.S8R279J62.fee from by decide +kernel]
    exact Inline.S8R279J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job63.block.oscillation=Inline.S8R279J63.fee from by decide +kernel]
    exact Inline.S8R279J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job64.block.oscillation=Inline.S8R279J64.fee from by decide +kernel]
    exact Inline.S8R279J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job65.block.oscillation=Inline.S8R279J65.fee from by decide +kernel]
    exact Inline.S8R279J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job66.block.oscillation=Inline.S8R279J66.fee from by decide +kernel]
    exact Inline.S8R279J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job67.block.oscillation=Inline.S8R279J67.fee from by decide +kernel]
    exact Inline.S8R279J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job68.block.oscillation=Inline.S8R279J68.fee from by decide +kernel]
    exact Inline.S8R279J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job69.block.oscillation=Inline.S8R279J69.fee from by decide +kernel]
    exact Inline.S8R279J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job70.block.oscillation=Inline.S8R279J70.fee from by decide +kernel]
    exact Inline.S8R279J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job71.block.oscillation=Inline.S8R279J71.fee from by decide +kernel]
    exact Inline.S8R279J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job72.block.oscillation=Inline.S8R279J72.fee from by decide +kernel]
    exact Inline.S8R279J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job73.block.oscillation=Inline.S8R279J73.fee from by decide +kernel]
    exact Inline.S8R279J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job74.block.oscillation=Inline.S8R279J74.fee from by decide +kernel]
    exact Inline.S8R279J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job75.block.oscillation=Inline.S8R279J75.fee from by decide +kernel]
    exact Inline.S8R279J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job76.block.oscillation=Inline.S8R279J76.fee from by decide +kernel]
    exact Inline.S8R279J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job77.block.oscillation=Inline.S8R279J77.fee from by decide +kernel]
    exact Inline.S8R279J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job78.block.oscillation=Inline.S8R279J78.fee from by decide +kernel]
    exact Inline.S8R279J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job79.block.oscillation=Inline.S8R279J79.fee from by decide +kernel]
    exact Inline.S8R279J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job80.block.oscillation=Inline.S8R279J80.fee from by decide +kernel]
    exact Inline.S8R279J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job81.block.oscillation=Inline.S8R279J81.fee from by decide +kernel]
    exact Inline.S8R279J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job82.block.oscillation=Inline.S8R279J82.fee from by decide +kernel]
    exact Inline.S8R279J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job83.block.oscillation=Inline.S8R279J83.fee from by decide +kernel]
    exact Inline.S8R279J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job84.block.oscillation=Inline.S8R279J84.fee from by decide +kernel]
    exact Inline.S8R279J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job85.block.oscillation=Inline.S8R279J85.fee from by decide +kernel]
    exact Inline.S8R279J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job86.block.oscillation=Inline.S8R279J86.fee from by decide +kernel]
    exact Inline.S8R279J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job87.block.oscillation=Inline.S8R279J87.fee from by decide +kernel]
    exact Inline.S8R279J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job88.block.oscillation=Inline.S8R279J88.fee from by decide +kernel]
    exact Inline.S8R279J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job89.block.oscillation=Inline.S8R279J89.fee from by decide +kernel]
    exact Inline.S8R279J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job90.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job90.block.oscillation=Inline.S8R279J90.fee from by decide +kernel]
    exact Inline.S8R279J90.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job91.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job91.block.oscillation=Inline.S8R279J91.fee from by decide +kernel]
    exact Inline.S8R279J91.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job92.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job92.block.oscillation=Inline.S8R279J92.fee from by decide +kernel]
    exact Inline.S8R279J92.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job93.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job93.block.oscillation=Inline.S8R279J93.fee from by decide +kernel]
    exact Inline.S8R279J93.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job94.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job94.block.oscillation=Inline.S8R279J94.fee from by decide +kernel]
    exact Inline.S8R279J94.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job97.block.oscillation=Inline.S8R279J97.fee from by decide +kernel]
    exact Inline.S8R279J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job98.block.oscillation=Inline.S8R279J98.fee from by decide +kernel]
    exact Inline.S8R279J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job99.block.oscillation=Inline.S8R279J99.fee from by decide +kernel]
    exact Inline.S8R279J99.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job100.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job100.block.oscillation=Inline.S8R279J100.fee from by decide +kernel]
    exact Inline.S8R279J100.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded279.job101.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded279.job101.block.oscillation=Inline.S8R279J101.fee from by decide +kernel]
    exact Inline.S8R279J101.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R279Funded
