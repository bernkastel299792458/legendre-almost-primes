import S8.RealRows.Funded290
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.Range
import S8.RealRows.ActualS8Row290
import PrimeAlternative.SmoothSquares.GEPhysical
import PrimeAlternative.SmoothSquares.Direct
import PrimeAlternative.SmoothSquares.FinitePhysical
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J53
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job53
abbrev fee : ℚ := (12696481606919/20000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (156191636333333333333333604661/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[53]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (156191636333333333333333604661/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (306/1:ℚ) (368492415000000000000000631301/7712266666666666666666680000:ℚ) (18604029/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (156191636333333333333333604661/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (306/1:ℚ) (368492415000000000000000631301/7712266666666666666666680000:ℚ) (18604029/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J53
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J54
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job54
abbrev fee : ℚ := (643293281173643/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4827458333333333333333341723/15038920000000000000000026000:ℚ) (4827458333333333333333341723/15038920000000000000000026000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[54]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4827458333333333333333341723/15038920000000000000000026000:ℚ) (4827458333333333333333341723/15038920000000000000000026000:ℚ) (306/1:ℚ) (139996291666666666666666909967/2892100000000000000000005000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4827458333333333333333341723/15038920000000000000000026000:ℚ) (4827458333333333333333341723/15038920000000000000000026000:ℚ) (306/1:ℚ) (139996291666666666666666909967/2892100000000000000000005000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J54
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J55
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job55
abbrev fee : ℚ := (163340012641599/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[55]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) (306/1:ℚ) (1476735071000000000000002567573/30849066666666666666666720000:ℚ) (1124491/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) (306/1:ℚ) (1476735071000000000000002567573/30849066666666666666666720000:ℚ) (1124491/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J55
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J56
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job56
abbrev fee : ℚ := (106978739076147/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[56]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) (306/1:ℚ) (2183554874333333333333337131647/46273600000000000000000080000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) (306/1:ℚ) (2183554874333333333333337131647/46273600000000000000000080000:ℚ) (8853801/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J56
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J57
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job57
abbrev fee : ℚ := (108750265204899/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (148877021666666666666666925761/481245440000000000000000832000:ℚ) (148877021666666666666666925761/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[57]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (148877021666666666666666925761/481245440000000000000000832000:ℚ) (148877021666666666666666925761/481245440000000000000000832000:ℚ) (306/1:ℚ) (4317433628333333333333340847069/92547200000000000000000160000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (148877021666666666666666925761/481245440000000000000000832000:ℚ) (148877021666666666666666925761/481245440000000000000000832000:ℚ) (306/1:ℚ) (4317433628333333333333340847069/92547200000000000000000160000:ℚ) (17436411/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J57
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J58
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job58
abbrev fee : ℚ := (552972971900199/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4087890333333333333333340451/13367928888888888888888912000:ℚ) (4087890333333333333333340451/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[58]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4087890333333333333333340451/13367928888888888888888912000:ℚ) (4087890333333333333333340451/13367928888888888888888912000:ℚ) (306/1:ℚ) (118548819666666666666666873079/2570755555555555555555560000:ℚ) (536791/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4087890333333333333333340451/13367928888888888888888912000:ℚ) (4087890333333333333333340451/13367928888888888888888912000:ℚ) (306/1:ℚ) (118548819666666666666666873079/2570755555555555555555560000:ℚ) (536791/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J58
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J59
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job59
abbrev fee : ℚ := (112517040543051/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (145451082333333333333333586711/481245440000000000000000832000:ℚ) (145451082333333333333333586711/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[59]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (145451082333333333333333586711/481245440000000000000000832000:ℚ) (145451082333333333333333586711/481245440000000000000000832000:ℚ) (306/1:ℚ) (4218081387666666666666674014619/92547200000000000000000160000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (145451082333333333333333586711/481245440000000000000000832000:ℚ) (145451082333333333333333586711/481245440000000000000000832000:ℚ) (306/1:ℚ) (4218081387666666666666674014619/92547200000000000000000160000:ℚ) (2116179/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J59
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J60
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job60
abbrev fee : ℚ := (114554476037049/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[60]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (306/1:ℚ) (2077492961666666666666670287597/46273600000000000000000080000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (306/1:ℚ) (2077492961666666666666670287597/46273600000000000000000080000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J60
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J61
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job61
abbrev fee : ℚ := (583754601649567/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[61]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (306/1:ℚ) (1359490371666666666666669037523/30849066666666666666666720000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (306/1:ℚ) (1359490371666666666666669037523/30849066666666666666666720000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J61
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J62
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job62
abbrev fee : ℚ := (60020817628867/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[62]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (306/1:ℚ) (500244538333333333333334206243/11568400000000000000000020000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (17481179666666666666666697167/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (306/1:ℚ) (500244538333333333333334206243/11568400000000000000000020000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J62
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J63
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job63
abbrev fee : ℚ := (491592429705073/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[63]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (306/1:ℚ) (3925441498333333333333340187319/92547200000000000000000160000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (138136467666666666666666907811/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (306/1:ℚ) (3925441498333333333333340187319/92547200000000000000000160000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J63
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J64
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job64
abbrev fee : ℚ := (253229426877937/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[64]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (306/1:ℚ) (641487781666666666666667787449/15424533333333333333333360000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (306/1:ℚ) (641487781666666666666667787449/15424533333333333333333360000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J64
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J65
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job65
abbrev fee : ℚ := (528871500474683/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[65]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (306/1:ℚ) (101957077882882882882883061137/2501275675675675675675680000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (306/1:ℚ) (101957077882882882882883061137/2501275675675675675675680000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J65
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J66
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job66
abbrev fee : ℚ := (888010381881/1562500000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[66]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (306/1:ℚ) (923974268333333333333334949861/23136800000000000000000040000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (306/1:ℚ) (923974268333333333333334949861/23136800000000000000000040000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J66
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J67
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job67
abbrev fee : ℚ := (646797154278561/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[67]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (306/1:ℚ) (44683731666666666666666744899/1142558024691358024691360000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (306/1:ℚ) (44683731666666666666666744899/1142558024691358024691360000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J67
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J68
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job68
abbrev fee : ℚ := (32895778750959/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[68]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (306/1:ℚ) (1771433728333333333333336437097/46273600000000000000000080000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (306/1:ℚ) (1771433728333333333333336437097/46273600000000000000000080000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J68
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J69
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job69
abbrev fee : ℚ := (76416234370359/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1003848208333333333333335092713/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[69]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1003848208333333333333335092713/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (27501276761666666666666714904677/740377600000000000000001280000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1003848208333333333333335092713/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (27501276761666666666666714904677/740377600000000000000001280000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J69
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J70
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job70
abbrev fee : ℚ := (62071380059611/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (36260695814814814814814878419/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[70]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (36260695814814814814814878419/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (306/1:ℚ) (995894751666666666666668414951/27421392592592592592592640000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (36260695814814814814814878419/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (306/1:ℚ) (995894751666666666666668414951/27421392592592592592592640000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J70
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J71
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job71
abbrev fee : ℚ := (261823834825913/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (957379356333333333333335013613/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[71]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (957379356333333333333335013613/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (26583099061666666666666713353177/740377600000000000000001280000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (957379356333333333333335013613/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (26583099061666666666666713353177/740377600000000000000001280000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J71
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J72
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job72
abbrev fee : ℚ := (61970966335141/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (943123701666666666666668322713/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[72]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (943123701666666666666668322713/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (26277039828333333333333379502677/740377600000000000000001280000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (943123701666666666666668322713/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (26277039828333333333333379502677/740377600000000000000001280000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J72
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J73
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job73
abbrev fee : ℚ := (58945467372583/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (310856645000000000000000546071/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[73]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (310856645000000000000000546071/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (306/1:ℚ) (8656993531666666666666681884059/246792533333333333333333760000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (310856645000000000000000546071/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (306/1:ℚ) (8656993531666666666666681884059/246792533333333333333333760000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J73
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J74
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job74
abbrev fee : ℚ := (287053157330137/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (918314280333333333333334947313/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[74]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (918314280333333333333334947313/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (25664921361666666666666711801677/740377600000000000000001280000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (918314280333333333333334947313/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (25664921361666666666666711801677/740377600000000000000001280000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J74
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J75
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job75
abbrev fee : ℚ := (140966352819297/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (904058625666666666666668256413/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[75]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (904058625666666666666668256413/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (25358862128333333333333377951177/740377600000000000000001280000:ℚ) (314863/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (904058625666666666666668256413/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (25358862128333333333333377951177/740377600000000000000001280000:ℚ) (314863/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J75
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J76
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job76
abbrev fee : ℚ := (278522086432009/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296600990333333333333333855171/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[76]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (296600990333333333333333855171/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (306/1:ℚ) (8350934298333333333333348033559/246792533333333333333333760000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (296600990333333333333333855171/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (306/1:ℚ) (8350934298333333333333348033559/246792533333333333333333760000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J76
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J77
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job77
abbrev fee : ℚ := (269793209539/976562500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (875547316333333333333334874613/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[77]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (875547316333333333333334874613/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (24746743661666666666666710250177/740377600000000000000001280000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (875547316333333333333334874613/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (24746743661666666666666710250177/740377600000000000000001280000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J77
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J78
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job78
abbrev fee : ℚ := (274809052213657/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (861291661666666666666668183713/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[78]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (861291661666666666666668183713/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (306/1:ℚ) (24440684428333333333333376399677/740377600000000000000001280000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (861291661666666666666668183713/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (306/1:ℚ) (24440684428333333333333376399677/740377600000000000000001280000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J78
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J79
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job79
abbrev fee : ℚ := (285690740376353/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (849162899666666666666668163363/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[79]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (849162899666666666666668163363/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (306/1:ℚ) (23981595578333333333333375623927/740377600000000000000001280000:ℚ) (12096287/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (849162899666666666666668163363/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (306/1:ℚ) (23981595578333333333333375623927/740377600000000000000001280000:ℚ) (12096287/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J79
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J80
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job80
abbrev fee : ℚ := (303517126884353/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (275834489666666666666667153221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[80]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (275834489666666666666667153221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7891845448333333333333347257809/246792533333333333333333760000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (275834489666666666666667153221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7891845448333333333333347257809/246792533333333333333333760000:ℚ) (4902893/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J80
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J81
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job81
abbrev fee : ℚ := (151708000060363/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (813247814333333333333334768763/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[81]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (813247814333333333333334768763/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (306/1:ℚ) (23369477111666666666666707922927/740377600000000000000001280000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (813247814333333333333334768763/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (306/1:ℚ) (23369477111666666666666707922927/740377600000000000000001280000:ℚ) (9759017/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J81
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J82
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job82
abbrev fee : ℚ := (155352289904693/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[82]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7738815831666666666666680332559/246792533333333333333333760000:ℚ) (858681/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7738815831666666666666680332559/246792533333333333333333760000:ℚ) (858681/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J82
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J83
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job83
abbrev fee : ℚ := (34188108930933/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[83]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (22910388261666666666666707147177/740377600000000000000001280000:ℚ) (9690103/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (306/1:ℚ) (22910388261666666666666707147177/740377600000000000000001280000:ℚ) (9690103/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J83
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J84
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job84
abbrev fee : ℚ := (33769260800801/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[84]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (22604329028333333333333373296677/740377600000000000000001280000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (306/1:ℚ) (22604329028333333333333373296677/740377600000000000000001280000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J84
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J85
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job85
abbrev fee : ℚ := (417061135896791/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[85]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7432756598333333333333346482059/246792533333333333333333760000:ℚ) (150007/1562500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (306/1:ℚ) (7432756598333333333333346482059/246792533333333333333333760000:ℚ) (150007/1562500:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J85
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J86
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job86
abbrev fee : ℚ := (209091264973441/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (754650200333333333333334669313/3849963520000000000000006656000:ℚ) (754650200333333333333334669313/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[86]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (754650200333333333333334669313/3849963520000000000000006656000:ℚ) (754650200333333333333334669313/3849963520000000000000006656000:ℚ) (306/1:ℚ) (21884855809666666666666705410077/740377600000000000000001280000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (754650200333333333333334669313/3849963520000000000000006656000:ℚ) (754650200333333333333334669313/3849963520000000000000006656000:ℚ) (306/1:ℚ) (21884855809666666666666705410077/740377600000000000000001280000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J86
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J87
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job87
abbrev fee : ℚ := (170294869946401/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19910612369369369369369404649/104053068108108108108108288000:ℚ) (19910612369369369369369404649/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[87]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (19910612369369369369369404649/104053068108108108108108288000:ℚ) (19910612369369369369369404649/104053068108108108108108288000:ℚ) (306/1:ℚ) (577407758711711711711712734821/20010205405405405405405440000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (19910612369369369369369404649/104053068108108108108108288000:ℚ) (19910612369369369369369404649/104053068108108108108108288000:ℚ) (306/1:ℚ) (577407758711711711711712734821/20010205405405405405405440000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J87
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J88
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job88
abbrev fee : ℚ := (85477634741001/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6174675239316239316239327189/32905671111111111111111168000:ℚ) (6174675239316239316239327189/32905671111111111111111168000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[88]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6174675239316239316239327189/32905671111111111111111168000:ℚ) (6174675239316239316239327189/32905671111111111111111168000:ℚ) (306/1:ℚ) (2327852565222222222222226350253/82264177777777777777777920000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6174675239316239316239327189/32905671111111111111111168000:ℚ) (6174675239316239316239327189/32905671111111111111111168000:ℚ) (306/1:ℚ) (2327852565222222222222226350253/82264177777777777777777920000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J88
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J89
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job89
abbrev fee : ℚ := (330428095355987/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[89]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (306/1:ℚ) (1272086846333333333333335591747/46273600000000000000000080000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (43865063666666666666666744543/240622720000000000000000416000:ℚ) (43865063666666666666666744543/240622720000000000000000416000:ℚ) (306/1:ℚ) (1272086846333333333333335591747/46273600000000000000000080000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J89
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J90
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job90
abbrev fee : ℚ := (107813988476163/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (688648810333333333333334557063/3849963520000000000000006656000:ℚ) (688648810333333333333334557063/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[90]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (688648810333333333333334557063/3849963520000000000000006656000:ℚ) (688648810333333333333334557063/3849963520000000000000006656000:ℚ) (306/1:ℚ) (19970815499666666666666702154827/740377600000000000000001280000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (688648810333333333333334557063/3849963520000000000000006656000:ℚ) (688648810333333333333334557063/3849963520000000000000006656000:ℚ) (306/1:ℚ) (19970815499666666666666702154827/740377600000000000000001280000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J90
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J91
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job91
abbrev fee : ℚ := (78424639461137/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[91]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (306/1:ℚ) (19450046762333333333333367933127/740377600000000000000001280000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (51591635974358974358974450751/296151040000000000000000512000:ℚ) (51591635974358974358974450751/296151040000000000000000512000:ℚ) (306/1:ℚ) (19450046762333333333333367933127/740377600000000000000001280000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J91
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J92
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job92
abbrev fee : ℚ := (128951435640667/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (164768513666666666666666959997/962490880000000000000001664000:ℚ) (164768513666666666666666959997/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[92]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (164768513666666666666666959997/962490880000000000000001664000:ℚ) (164768513666666666666666959997/962490880000000000000001664000:ℚ) (306/1:ℚ) (4778286896333333333333341839913/185094400000000000000000320000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (164768513666666666666666959997/962490880000000000000001664000:ℚ) (164768513666666666666666959997/962490880000000000000001664000:ℚ) (306/1:ℚ) (4778286896333333333333341839913/185094400000000000000000320000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J92
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J93
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job93
abbrev fee : ℚ := (456018582429029/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6793981000000000000000012103/40103786666666666666666736000:ℚ) (6793981000000000000000012103/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[93]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6793981000000000000000012103/40103786666666666666666736000:ℚ) (6793981000000000000000012103/40103786666666666666666736000:ℚ) (306/1:ℚ) (197025449000000000000000350987/7712266666666666666666680000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6793981000000000000000012103/40103786666666666666666736000:ℚ) (6793981000000000000000012103/40103786666666666666666736000:ℚ) (306/1:ℚ) (197025449000000000000000350987/7712266666666666666666680000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J93
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J94
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job94
abbrev fee : ℚ := (93344644335949/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (158566158333333333333333616147/962490880000000000000001664000:ℚ) (158566158333333333333333616147/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[94]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (158566158333333333333333616147/962490880000000000000001664000:ℚ) (158566158333333333333333616147/962490880000000000000001664000:ℚ) (306/1:ℚ) (4598418591666666666666674868263/185094400000000000000000320000:ℚ) (9215949/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (158566158333333333333333616147/962490880000000000000001664000:ℚ) (158566158333333333333333616147/962490880000000000000001664000:ℚ) (306/1:ℚ) (4598418591666666666666674868263/185094400000000000000000320000:ℚ) (9215949/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J94
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J95
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job95
abbrev fee : ℚ := (490709316129503/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[95]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) (306/1:ℚ) (8913615382333333333333349255851/370188800000000000000000640000:ℚ) (5619377/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (23643542128205128205128247363/148075520000000000000000256000:ℚ) (23643542128205128205128247363/148075520000000000000000256000:ℚ) (306/1:ℚ) (8913615382333333333333349255851/370188800000000000000000640000:ℚ) (5619377/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J95
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J96
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job96
abbrev fee : ℚ := (135560902453739/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (37431340333333333333333400293/240622720000000000000000416000:ℚ) (37431340333333333333333400293/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[96]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (37431340333333333333333400293/240622720000000000000000416000:ℚ) (37431340333333333333333400293/240622720000000000000000416000:ℚ) (306/1:ℚ) (1085508869666666666666668608497/46273600000000000000000080000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (37431340333333333333333400293/240622720000000000000000416000:ℚ) (37431340333333333333333400293/240622720000000000000000416000:ℚ) (306/1:ℚ) (1085508869666666666666668608497/46273600000000000000000080000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J96
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J97
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job97
abbrev fee : ℚ := (235089/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (142459559666666666666666922047/962490880000000000000001664000:ℚ) (142459559666666666666666922047/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[97]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (142459559666666666666666922047/962490880000000000000001664000:ℚ) (142459559666666666666666922047/962490880000000000000001664000:ℚ) (306/1:ℚ) (4131327230333333333333340739363/185094400000000000000000320000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (142459559666666666666666922047/962490880000000000000001664000:ℚ) (142459559666666666666666922047/962490880000000000000001664000:ℚ) (306/1:ℚ) (4131327230333333333333340739363/185094400000000000000000320000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J97
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J98
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job98
abbrev fee : ℚ := (427246988096009/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1094508333333333333333335299/7519460000000000000000013000:ℚ) (1094508333333333333333335299/7519460000000000000000013000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(3925927/12500000:ℚ)),
  (1,(29833091/25000000:ℚ)),
  (2,(274260239/100000000:ℚ)),
  (2,(134724889/25000000:ℚ)),
  (2,(248285803/25000000:ℚ)),
  (2,(352510193/20000000:ℚ)),
  (2,(122431613/4000000:ℚ)),
  (2,(5246565159/100000000:ℚ)),
  (4,(4206045343/50000000:ℚ)),
  (4,(408025277/3125000:ℚ)),
  (4,(808449101/4000000:ℚ)),
  (4,(1952270231/6250000:ℚ)),
  (4,(12101252761/25000000:ℚ)),
  (4,(74829639667/100000000:ℚ)),
  (4,(115541036999/100000000:ℚ)),
  (4,(178295017153/100000000:ℚ)),
  (4,(275050535081/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ)),
  (0,(329195054089/100000000:ℚ))],(329195054089/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 4 r adjusted (1094508333333333333333335299/7519460000000000000000013000:ℚ) (1094508333333333333333335299/7519460000000000000000013000:ℚ) (290/1:ℚ) (306/1:ℚ) (31740741666666666666666723671/1446050000000000000000002500:ℚ) (7042553/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (1094508333333333333333335299/7519460000000000000000013000:ℚ) (1094508333333333333333335299/7519460000000000000000013000:ℚ) (290/1:ℚ) (306/1:ℚ) (31740741666666666666666723671/1446050000000000000000002500:ℚ) (7042553/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J98
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J99
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job99
abbrev fee : ℚ := (28199874319113/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (68335563666666666666666789611/481245440000000000000000832000:ℚ) (68335563666666666666666789611/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(8086679/25000000:ℚ)),
  (1,(61450617/50000000:ℚ)),
  (2,(141231267/50000000:ℚ)),
  (2,(555016413/100000000:ℚ)),
  (2,(255711281/25000000:ℚ)),
  (2,(1815263537/100000000:ℚ)),
  (2,(3152329313/100000000:ℚ)),
  (2,(5403474067/100000000:ℚ)),
  (4,(541479431/6250000:ℚ)),
  (4,(13447298557/100000000:ℚ)),
  (4,(20815684259/100000000:ℚ)),
  (4,(4021313467/12500000:ℚ)),
  (4,(2492055739/5000000:ℚ)),
  (4,(77040863453/100000000:ℚ)),
  (4,(29737118027/25000000:ℚ)),
  (4,(183547889061/100000000:ℚ)),
  (4,(283149942887/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ)),
  (0,(308515822679/100000000:ℚ))],(308515822679/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (68335563666666666666666789611/481245440000000000000000832000:ℚ) (68335563666666666666666789611/481245440000000000000000832000:ℚ) (290/1:ℚ) (306/1:ℚ) (1981731346333333333333336898719/92547200000000000000000160000:ℚ) (6957477/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (68335563666666666666666789611/481245440000000000000000832000:ℚ) (68335563666666666666666789611/481245440000000000000000832000:ℚ) (290/1:ℚ) (306/1:ℚ) (1981731346333333333333336898719/92547200000000000000000160000:ℚ) (6957477/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J99
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J100
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job100
abbrev fee : ℚ := (893499794238643/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[100]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(33301089/100000000:ℚ)),
  (1,(126527369/100000000:ℚ)),
  (2,(290796439/100000000:ℚ)),
  (2,(571391873/100000000:ℚ)),
  (2,(526511809/50000000:ℚ)),
  (2,(467205477/25000000:ℚ)),
  (2,(3245337087/100000000:ℚ)),
  (2,(5562900651/100000000:ℚ)),
  (4,(8919287827/100000000:ℚ)),
  (4,(173050673/1250000:ℚ)),
  (4,(10714919891/50000000:ℚ)),
  (4,(6623936239/20000000:ℚ)),
  (4,(51300520819/100000000:ℚ)),
  (4,(79288167311/100000000:ℚ)),
  (4,(122411660569/100000000:ℚ)),
  (4,(188886829427/100000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ)),
  (0,(144781925001/50000000:ℚ))],(144781925001/50000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 4 r adjusted (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (3868111707666666666666673641563/185094400000000000000000320000:ℚ) (1725611/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (3868111707666666666666673641563/185094400000000000000000320000:ℚ) (1725611/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J100
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J101
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job101
abbrev fee : ℚ := (400967970410809/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (14439691444444444444444470533/106943431111111111111111296000:ℚ) (14439691444444444444444470533/106943431111111111111111296000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[101]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(34355559/100000000:ℚ)),
  (1,(2039591/1562500:ℚ)),
  (2,(300004429/100000000:ℚ)),
  (2,(294742421/50000000:ℚ)),
  (2,(1086367327/100000000:ℚ)),
  (2,(38559953/2000000:ℚ)),
  (2,(837024953/25000000:ℚ)),
  (2,(5739048401/100000000:ℚ)),
  (4,(9201714673/100000000:ℚ)),
  (4,(7141211037/50000000:ℚ)),
  (4,(5527102471/25000000:ℚ)),
  (4,(17084203487/50000000:ℚ)),
  (4,(26456636033/50000000:ℚ)),
  (4,(204429547/250000:ℚ)),
  (4,(126239236631/100000000:ℚ)),
  (4,(97393823631/50000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ)),
  (0,(270721266873/100000000:ℚ))],(270721266873/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (14439691444444444444444470533/106943431111111111111111296000:ℚ) (14439691444444444444444470533/106943431111111111111111296000:ℚ) (290/1:ℚ) (306/1:ℚ) (418751051888888888888889645457/20566044444444444444444480000:ℚ) (682229/10000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (14439691444444444444444470533/106943431111111111111111296000:ℚ) (14439691444444444444444470533/106943431111111111111111296000:ℚ) (290/1:ℚ) (306/1:ℚ) (418751051888888888888889645457/20566044444444444444444480000:ℚ) (682229/10000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J101
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J102
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job102
abbrev fee : ℚ := (5549293/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (125605811666666666666666894147/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[102]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(17896089/50000000:ℚ)),
  (1,(33998063/25000000:ℚ)),
  (2,(312549473/100000000:ℚ)),
  (2,(76766857/12500000:ℚ)),
  (2,(282948769/25000000:ℚ)),
  (2,(1004309589/50000000:ℚ)),
  (2,(348810461/10000000:ℚ)),
  (2,(2989516787/50000000:ℚ)),
  (4,(9586495377/100000000:ℚ)),
  (4,(2975931727/20000000:ℚ)),
  (4,(4606579897/20000000:ℚ)),
  (4,(17798599889/50000000:ℚ)),
  (4,(13777730703/25000000:ℚ)),
  (4,(85156549387/100000000:ℚ)),
  (4,(131455726957/100000000:ℚ)),
  (4,(101414946671/50000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ)),
  (0,(248076526929/100000000:ℚ))],(248076526929/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (125605811666666666666666894147/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (3642568538333333333333339930263/185094400000000000000000320000:ℚ) (6770379/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (125605811666666666666666894147/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (3642568538333333333333339930263/185094400000000000000000320000:ℚ) (6770379/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J102
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J13
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job13
abbrev fee : ℚ := (374493/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[13]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(31804403/100000000:ℚ)),
  (1,(120840717/100000000:ℚ)),
  (2,(27772687/10000000:ℚ)),
  (2,(54571121/10000000:ℚ)),
  (2,(251424119/25000000:ℚ)),
  (2,(1784829491/100000000:ℚ)),
  (2,(3099478509/100000000:ℚ)),
  (2,(5312881391/100000000:ℚ)),
  (4,(8518418949/100000000:ℚ)),
  (4,(13221846053/100000000:ℚ)),
  (4,(20466696087/100000000:ℚ)),
  (4,(15815574367/50000000:ℚ)),
  (4,(49309674819/100000000:ℚ)),
  (4,(3058115373/4000000:ℚ)),
  (4,(59110141313/50000000:ℚ)),
  (4,(18256258547/10000000:ℚ)),
  (4,(70434148051/25000000:ℚ)),
  (4,(217320554021/50000000:ℚ)),
  (4,(670419172977/100000000:ℚ)),
  (4,(206802652207/20000000:ℚ)),
  (4,(318946483327/20000000:ℚ)),
  (4,(2459464467817/100000000:ℚ)),
  (4,(3793051954071/100000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ)),
  (0,(1053174088603/20000000:ℚ))],(1053174088603/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) (290/1:ℚ) (306/1:ℚ) (507440405000000000000000874727/15424533333333333333333360000:ℚ) (43808/390625:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) (290/1:ℚ) (306/1:ℚ) (507440405000000000000000874727/15424533333333333333333360000:ℚ) (43808/390625:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J13
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J14
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job14
abbrev fee : ℚ := (167383/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[14]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(15457861/50000000:ℚ)),
  (1,(7341511/6250000:ℚ)),
  (2,(67491651/25000000:ℚ)),
  (2,(106092581/20000000:ℚ)),
  (2,(488797613/50000000:ℚ)),
  (2,(433739411/25000000:ℚ)),
  (2,(753218159/25000000:ℚ)),
  (2,(129110711/2500000:ℚ)),
  (4,(4140198307/50000000:ℚ)),
  (4,(12852400187/100000000:ℚ)),
  (4,(19894814049/100000000:ℚ)),
  (4,(768682717/2500000:ℚ)),
  (4,(23972416939/50000000:ℚ)),
  (4,(14869328899/20000000:ℚ)),
  (4,(7185685149/6250000:ℚ)),
  (4,(177550635583/100000000:ℚ)),
  (4,(274006481897/100000000:ℚ)),
  (4,(42271916481/10000000:ℚ)),
  (4,(40752040643/6250000:ℚ)),
  (4,(1005657079251/100000000:ℚ)),
  (4,(775500492233/50000000:ℚ)),
  (4,(478404241759/20000000:ℚ)),
  (4,(3689040098109/100000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ)),
  (0,(52040489863/1000000:ℚ))],(52040489863/1000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6165799668333333333333343959349/185094400000000000000000320000:ℚ) (2786229/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6165799668333333333333343959349/185094400000000000000000320000:ℚ) (2786229/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J14
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J15
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job15
abbrev fee : ℚ := (38379/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1417801111666666666666669120463/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[15]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(3728287/12500000:ℚ)),
  (1,(113324907/100000000:ℚ)),
  (2,(32556671/12500000:ℚ)),
  (2,(63971269/12500000:ℚ)),
  (2,(94314617/10000000:ℚ)),
  (2,(836910111/50000000:ℚ)),
  (2,(72667583/2500000:ℚ)),
  (2,(4982441379/100000000:ℚ)),
  (4,(3994303649/50000000:ℚ)),
  (4,(6199750007/50000000:ℚ)),
  (4,(19193749299/100000000:ℚ)),
  (4,(7415954391/25000000:ℚ)),
  (4,(5783499951/12500000:ℚ)),
  (4,(71756091893/100000000:ℚ)),
  (4,(27743074557/25000000:ℚ)),
  (4,(5355661389/3125000:ℚ)),
  (4,(264489784003/100000000:ℚ)),
  (4,(40804081201/10000000:ℚ)),
  (4,(629394303253/100000000:ℚ)),
  (4,(242685756259/25000000:ℚ)),
  (4,(18714442741/1250000:ℚ)),
  (4,(461795886037/20000000:ℚ)),
  (4,(89024293311/2500000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ)),
  (0,(5003482997863/100000000:ℚ))],(5003482997863/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1417801111666666666666669120463/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) (290/1:ℚ) (306/1:ℚ) (3121157238333333333333338710987/92547200000000000000000160000:ℚ) (1567121/20000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1417801111666666666666669120463/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) (290/1:ℚ) (306/1:ℚ) (3121157238333333333333338710987/92547200000000000000000160000:ℚ) (1567121/20000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J15
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J16
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job16
abbrev fee : ℚ := (186851/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[16]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(92799/312500:ℚ)),
  (1,(14103579/12500000:ℚ)),
  (2,(51862557/20000000:ℚ)),
  (2,(509528997/100000000:ℚ)),
  (2,(234753981/25000000:ℚ)),
  (2,(104155637/6250000:ℚ)),
  (2,(2893974221/100000000:ℚ)),
  (2,(4960622161/100000000:ℚ)),
  (4,(1988405853/25000000:ℚ)),
  (4,(12345199849/100000000:ℚ)),
  (4,(19109695607/100000000:ℚ)),
  (4,(29533913117/100000000:ℚ)),
  (4,(179967769/390625:ℚ)),
  (4,(35728292577/50000000:ℚ)),
  (4,(55256413603/50000000:ℚ)),
  (4,(170674438217/100000000:ℚ)),
  (4,(52680261789/20000000:ℚ)),
  (4,(203181634423/50000000:ℚ)),
  (4,(125361607539/20000000:ℚ)),
  (4,(966755121191/100000000:ℚ)),
  (4,(745502870981/50000000:ℚ)),
  (4,(2299495725413/100000000:ℚ)),
  (4,(709269232843/20000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ)),
  (0,(514276698107/10000000:ℚ))],(514276698107/10000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (12561143761666666666666688306573/370188800000000000000000640000:ℚ) (390581/5000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (12561143761666666666666688306573/370188800000000000000000640000:ℚ) (390581/5000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J16
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J17
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job17
abbrev fee : ℚ := (35979/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[17]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14643783/50000000:ℚ)),
  (1,(55639001/50000000:ℚ)),
  (2,(25574899/10000000:ℚ)),
  (2,(502526423/100000000:ℚ)),
  (2,(926110813/100000000:ℚ)),
  (2,(410896809/25000000:ℚ)),
  (2,(356775209/12500000:ℚ)),
  (2,(4892447197/100000000:ℚ)),
  (4,(1961078737/25000000:ℚ)),
  (4,(12175536947/100000000:ℚ)),
  (4,(9423533347/50000000:ℚ)),
  (4,(145640109/500000:ℚ)),
  (4,(22722446131/50000000:ℚ)),
  (4,(70489156437/100000000:ℚ)),
  (4,(109020320979/100000000:ℚ)),
  (4,(168372272439/100000000:ℚ)),
  (4,(259850570493/100000000:ℚ)),
  (4,(400887039851/100000000:ℚ)),
  (4,(154590587917/25000000:ℚ)),
  (4,(476864974523/50000000:ℚ)),
  (4,(29418361393/2000000:ℚ)),
  (4,(141782263391/6250000:ℚ)),
  (4,(874642290211/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ)),
  (0,(1278081825481/25000000:ℚ))],(1278081825481/25000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (290/1:ℚ) (306/1:ℚ) (2106276428333333333333336961533/61698133333333333333333440000:ℚ) (7787853/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (290/1:ℚ) (306/1:ℚ) (2106276428333333333333336961533/61698133333333333333333440000:ℚ) (7787853/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J17
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J18
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job18
abbrev fee : ℚ := (87511/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[18]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5777419/20000000:ℚ)),
  (1,(21951283/20000000:ℚ)),
  (2,(126125971/50000000:ℚ)),
  (2,(495655003/100000000:ℚ)),
  (2,(913447407/100000000:ℚ)),
  (2,(1621113237/100000000:ℚ)),
  (2,(563034807/20000000:ℚ)),
  (2,(4825549103/100000000:ℚ)),
  (4,(1547410751/20000000:ℚ)),
  (4,(187641433/1562500:ℚ)),
  (4,(18589356637/100000000:ℚ)),
  (4,(5745946509/20000000:ℚ)),
  (4,(1120743991/2500000:ℚ)),
  (4,(17384952143/25000000:ℚ)),
  (4,(26888924809/25000000:ℚ)),
  (4,(33222622083/20000000:ℚ)),
  (4,(51273230579/20000000:ℚ)),
  (4,(395513091593/100000000:ℚ)),
  (4,(6100744041/1000000:ℚ)),
  (4,(470474021431/50000000:ℚ)),
  (4,(22675086949/1562500:ℚ)),
  (4,(1119057645161/50000000:ℚ)),
  (4,(431460557619/12500000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ)),
  (0,(5082021321749/100000000:ℚ))],(5082021321749/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (12714173378333333333333355231823/370188800000000000000000640000:ℚ) (7764303/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (12714173378333333333333355231823/370188800000000000000000640000:ℚ) (7764303/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J18
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J19
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job19
abbrev fee : ℚ := (34421/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[19]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14247041/50000000:ℚ)),
  (1,(108263163/100000000:ℚ)),
  (2,(248820019/100000000:ℚ)),
  (2,(244455773/50000000:ℚ)),
  (2,(36040793/4000000:ℚ)),
  (2,(799528881/50000000:ℚ)),
  (2,(2776873193/100000000:ℚ)),
  (2,(4759896823/100000000:ℚ)),
  (4,(3815895021/50000000:ℚ)),
  (4,(11845666861/100000000:ℚ)),
  (4,(4584111451/25000000:ℚ)),
  (4,(1416943023/5000000:ℚ)),
  (4,(44226065859/100000000:ℚ)),
  (4,(68608101809/100000000:ℚ)),
  (4,(106118283793/100000000:ℚ)),
  (4,(163895906241/100000000:ℚ)),
  (4,(252946443149/100000000:ℚ)),
  (4,(390238936487/100000000:ℚ)),
  (4,(601940358611/100000000:ℚ)),
  (4,(928403486129/100000000:ℚ)),
  (4,(715929551357/50000000:ℚ)),
  (4,(1104139440849/50000000:ℚ)),
  (4,(851417590671/25000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ)),
  (0,(5051848653727/100000000:ℚ))],(5051848653727/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) (290/1:ℚ) (306/1:ℚ) (799418011666666666666668043403/23136800000000000000000040000:ℚ) (1548193/20000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) (290/1:ℚ) (306/1:ℚ) (799418011666666666666668043403/23136800000000000000000040000:ℚ) (1548193/20000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J19
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J20
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job20
abbrev fee : ℚ := (85521/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[20]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14054173/50000000:ℚ)),
  (1,(53398781/50000000:ℚ)),
  (2,(49090329/20000000:ℚ)),
  (2,(482292959/100000000:ℚ)),
  (2,(888822367/100000000:ℚ)),
  (2,(157741069/10000000:ℚ)),
  (2,(684820393/25000000:ℚ)),
  (2,(2347730117/50000000:ℚ)),
  (4,(7528475509/100000000:ℚ)),
  (4,(5842653713/50000000:ℚ)),
  (4,(361764363/2000000:ℚ)),
  (4,(27955226199/100000000:ℚ)),
  (4,(43633534327/100000000:ℚ)),
  (4,(67693609589/100000000:ℚ)),
  (4,(104707416803/100000000:ℚ)),
  (4,(80859822689/50000000:ℚ)),
  (4,(249589876619/100000000:ℚ)),
  (4,(96265540383/25000000:ℚ)),
  (4,(296978246923/50000000:ℚ)),
  (4,(916090539733/100000000:ℚ)),
  (4,(706434916331/50000000:ℚ)),
  (4,(2178993338399/100000000:ℚ)),
  (4,(3360505814881/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ)),
  (0,(5021808911593/100000000:ℚ))],(5021808911593/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (290/1:ℚ) (306/1:ℚ) (4289067665000000000000007385691/123396266666666666666666880000:ℚ) (7717837/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (290/1:ℚ) (306/1:ℚ) (4289067665000000000000007385691/123396266666666666666666880000:ℚ) (7717837/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J20
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J21
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job21
abbrev fee : ℚ := (171753/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[21]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(27729713/100000000:ℚ)),
  (1,(105358947/100000000:ℚ)),
  (2,(60536323/25000000:ℚ)),
  (2,(475796239/100000000:ℚ)),
  (2,(876849499/100000000:ℚ)),
  (2,(389040551/25000000:ℚ)),
  (2,(1351191061/50000000:ℚ)),
  (2,(463221011/10000000:ℚ)),
  (4,(7427063297/100000000:ℚ)),
  (4,(5763950337/50000000:ℚ)),
  (4,(17844561089/100000000:ℚ)),
  (4,(27578655759/100000000:ℚ)),
  (4,(21525948349/50000000:ℚ)),
  (4,(33397959031/50000000:ℚ)),
  (4,(51661230013/50000000:ℚ)),
  (4,(79791671763/50000000:ℚ)),
  (4,(246294935309/100000000:ℚ)),
  (4,(189990212829/50000000:ℚ)),
  (4,(29305959969/5000000:ℚ)),
  (4,(904003635641/100000000:ℚ)),
  (4,(697114583749/50000000:ℚ)),
  (4,(215024541733/10000000:ℚ)),
  (4,(1658085196951/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ)),
  (0,(2495950854817/50000000:ℚ))],(2495950854817/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6471858901666666666666677809849/185094400000000000000000320000:ℚ) (1923729/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6471858901666666666666677809849/185094400000000000000000320000:ℚ) (1923729/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J21
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J22
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job22
abbrev fee : ℚ := (174181/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[22]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(27358013/100000000:ℚ)),
  (1,(103946673/100000000:ℚ)),
  (2,(238899479/100000000:ℚ)),
  (2,(234709237/50000000:ℚ)),
  (2,(865095853/100000000:ℚ)),
  (2,(191912847/12500000:ℚ)),
  (2,(2666158299/100000000:ℚ)),
  (2,(4570118091/100000000:ℚ)),
  (4,(1465501587/20000000:ℚ)),
  (4,(2843344007/25000000:ℚ)),
  (4,(17605365371/100000000:ℚ)),
  (4,(27208980297/100000000:ℚ)),
  (4,(21240446289/50000000:ℚ)),
  (4,(65914625649/100000000:ℚ)),
  (4,(50981397069/50000000:ℚ)),
  (4,(78743022779/50000000:ℚ)),
  (4,(243060146211/100000000:ℚ)),
  (4,(46873932147/12500000:ℚ)),
  (4,(578424971791/100000000:ℚ)),
  (4,(178427474167/20000000:ℚ)),
  (4,(1375928774629/100000000:ℚ)),
  (4,(2122022267879/100000000:ℚ)),
  (4,(3272644281393/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ)),
  (0,(4962126662687/100000000:ℚ))],(4962126662687/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13020232611666666666666689082323/370188800000000000000000640000:ℚ) (3836099/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13020232611666666666666689082323/370188800000000000000000640000:ℚ) (3836099/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J22
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J23
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job23
abbrev fee : ℚ := (178289/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[23]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(26993081/100000000:ℚ)),
  (1,(51280057/50000000:ℚ)),
  (2,(47142553/20000000:ℚ)),
  (2,(115789209/25000000:ℚ)),
  (2,(42677811/5000000:ℚ)),
  (2,(37870579/2500000:ℚ)),
  (2,(657648511/25000000:ℚ)),
  (2,(2254578327/50000000:ℚ)),
  (4,(1807441323/25000000:ℚ)),
  (4,(11221664991/100000000:ℚ)),
  (4,(8685262483/50000000:ℚ)),
  (4,(26846035943/100000000:ℚ)),
  (4,(41920269247/100000000:ℚ)),
  (4,(65049342601/100000000:ℚ)),
  (4,(50313909033/50000000:ℚ)),
  (4,(15542682449/10000000:ℚ)),
  (4,(239884079721/100000000:ℚ)),
  (4,(46261631417/12500000:ℚ)),
  (4,(71358801361/12500000:ℚ)),
  (4,(880486501503/100000000:ℚ)),
  (4,(1357960566993/100000000:ℚ)),
  (4,(2094311418089/100000000:ℚ)),
  (4,(3229908242967/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ)),
  (0,(4932483386143/100000000:ℚ))],(4932483386143/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (290/1:ℚ) (306/1:ℚ) (363798539444444444444445070693/10283022222222222222222240000:ℚ) (7649681/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (290/1:ℚ) (306/1:ℚ) (363798539444444444444445070693/10283022222222222222222240000:ℚ) (7649681/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J23
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J24
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job24
abbrev fee : ℚ := (92029/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[24]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(26634757/100000000:ℚ)),
  (1,(50599331/50000000:ℚ)),
  (2,(58145939/25000000:ℚ)),
  (2,(457008581/100000000:ℚ)),
  (2,(842225541/100000000:ℚ)),
  (2,(74735719/5000000:ℚ)),
  (2,(648918443/25000000:ℚ)),
  (2,(111232477/2500000:ℚ)),
  (4,(1783448133/25000000:ℚ)),
  (4,(11072701073/100000000:ℚ)),
  (4,(342798739/2000000:ℚ)),
  (4,(2648966363/10000000:ℚ)),
  (4,(41369781387/100000000:ℚ)),
  (4,(64199690587/100000000:ℚ)),
  (4,(12414618543/12500000:ℚ)),
  (4,(153404780497/100000000:ℚ)),
  (4,(118382674059/50000000:ℚ)),
  (4,(18264153399/5000000:ℚ)),
  (4,(563452216097/100000000:ℚ)),
  (4,(434522968733/50000000:ℚ)),
  (4,(670158347229/50000000:ℚ)),
  (4,(516775190351/25000000:ℚ)),
  (4,(1593971803881/50000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ)),
  (0,(980594299189/20000000:ℚ))],(980594299189/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13173262228333333333333356007573/370188800000000000000000640000:ℚ) (7627361/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (704431344333333333333334552969/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13173262228333333333333356007573/370188800000000000000000640000:ℚ) (7627361/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J24
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J25
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job25
abbrev fee : ℚ := (95717/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[25]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5256577/20000000:ℚ)),
  (1,(3120679/3125000:ℚ)),
  (2,(114755547/50000000:ℚ)),
  (2,(90194209/20000000:ℚ)),
  (2,(831098907/100000000:ℚ)),
  (2,(1474967721/100000000:ℚ)),
  (2,(2561382349/100000000:ℚ)),
  (2,(439051943/10000000:ℚ)),
  (4,(7039548063/100000000:ℚ)),
  (4,(10926419719/100000000:ℚ)),
  (4,(8456750699/50000000:ℚ)),
  (4,(26139708923/100000000:ℚ)),
  (4,(40829190829/100000000:ℚ)),
  (4,(31682651149/50000000:ℚ)),
  (4,(19605923701/20000000:ℚ)),
  (4,(151419039967/100000000:ℚ)),
  (4,(233702604107/100000000:ℚ)),
  (4,(72111885859/20000000:ℚ)),
  (4,(556167182993/100000000:ℚ)),
  (4,(107226342103/12500000:ℚ)),
  (4,(52919581423/4000000:ℚ)),
  (4,(1020189271971/50000000:ℚ)),
  (4,(629346449763/20000000:ℚ)),
  (4,(4852954126419/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ)),
  (0,(4873590608587/100000000:ℚ))],(4873590608587/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6624888518333333333333344735099/185094400000000000000000320000:ℚ) (1521047/20000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (468741415666666666666667478271/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6624888518333333333333344735099/185094400000000000000000320000:ℚ) (1521047/20000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J25
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J26
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job26
abbrev fee : ℚ := (200441/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[26]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5187463/20000000:ℚ)),
  (1,(49274369/50000000:ℚ)),
  (2,(226493463/100000000:ℚ)),
  (2,(11126041/2500000:ℚ)),
  (2,(16403431/2000000:ℚ)),
  (2,(1455574723/100000000:ℚ)),
  (2,(1263852541/50000000:ℚ)),
  (2,(1083198129/25000000:ℚ)),
  (4,(6946991501/100000000:ℚ)),
  (4,(5391379123/50000000:ℚ)),
  (4,(8345560639/50000000:ℚ)),
  (4,(25796021861/100000000:ℚ)),
  (4,(40298266301/100000000:ℚ)),
  (4,(31272910533/50000000:ℚ)),
  (4,(96765278491/100000000:ℚ)),
  (4,(4670898581/3125000:ℚ)),
  (4,(115347269711/50000000:ℚ)),
  (4,(355920117657/100000000:ℚ)),
  (4,(549012199973/100000000:ℚ)),
  (4,(84677610083/10000000:ℚ)),
  (4,(1305971689663/100000000:ℚ)),
  (4,(201413335229/10000000:ℚ)),
  (4,(776564141059/25000000:ℚ)),
  (4,(2395266018341/50000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ)),
  (0,(968868068223/20000000:ℚ))],(968868068223/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (290/1:ℚ) (306/1:ℚ) (4442097281666666666666674310941/123396266666666666666666880000:ℚ) (3791651/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (175448225666666666666666970461/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (290/1:ℚ) (306/1:ℚ) (4442097281666666666666674310941/123396266666666666666666880000:ℚ) (3791651/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J26
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J27
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job27
abbrev fee : ℚ := (26393/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[27]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25597901/100000000:ℚ)),
  (1,(19451827/20000000:ℚ)),
  (2,(13970599/6250000:ℚ)),
  (2,(219608927/50000000:ℚ)),
  (2,(809438839/100000000:ℚ)),
  (2,(22445737/1562500:ℚ)),
  (2,(1247313849/50000000:ℚ)),
  (2,(1069023469/25000000:ℚ)),
  (4,(857010453/12500000:ℚ)),
  (4,(332551743/3125000:ℚ)),
  (4,(3294540471/20000000:ℚ)),
  (4,(25458456803/100000000:ℚ)),
  (4,(19888391597/50000000:ℚ)),
  (4,(12348180099/20000000:ℚ)),
  (4,(19104678817/20000000:ℚ)),
  (4,(295106201/200000:ℚ)),
  (4,(9109595339/4000000:ℚ)),
  (4,(175681586777/50000000:ℚ)),
  (4,(541984245059/100000000:ℚ)),
  (4,(417968684477/50000000:ℚ)),
  (4,(1289255969203/100000000:ℚ)),
  (4,(1988354101783/100000000:ℚ)),
  (4,(47914054049/1562500:ℚ)),
  (4,(2364609073997/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ)),
  (0,(2407610155563/50000000:ℚ))],(2407610155563/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (290/1:ℚ) (306/1:ℚ) (1675350831666666666666669549431/46273600000000000000000080000:ℚ) (7561557/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1400947363666666666666669092563/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (290/1:ℚ) (306/1:ℚ) (1675350831666666666666669549431/46273600000000000000000080000:ℚ) (7561557/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J27
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J28
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job28
abbrev fee : ℚ := (22359/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[28]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25264501/100000000:ℚ)),
  (1,(4799619/5000000:ℚ)),
  (2,(27577277/12500000:ℚ)),
  (2,(433497247/100000000:ℚ)),
  (2,(31955851/4000000:ℚ)),
  (2,(1417817071/100000000:ℚ)),
  (2,(153883521/6250000:ℚ)),
  (2,(1055099937/25000000:ℚ)),
  (4,(6766786333/100000000:ℚ)),
  (4,(10503053173/100000000:ℚ)),
  (4,(1625815309/10000000:ℚ)),
  (4,(25126872279/100000000:ℚ)),
  (4,(39264523331/100000000:ℚ)),
  (4,(60950204111/100000000:ℚ)),
  (4,(94303446373/100000000:ℚ)),
  (4,(18208909677/12500000:ℚ)),
  (4,(56209350519/25000000:ℚ)),
  (4,(346886693603/100000000:ℚ)),
  (4,(535080382829/100000000:ℚ)),
  (4,(10316125177/1250000:ℚ)),
  (4,(1272835392551/100000000:ℚ)),
  (4,(1963030025251/100000000:ℚ)),
  (4,(605488865653/20000000:ℚ)),
  (4,(4668986851563/100000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ)),
  (0,(1196557534193/25000000:ℚ))],(1196557534193/25000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (290/1:ℚ) (306/1:ℚ) (13479321461666666666666689858073/370188800000000000000000640000:ℚ) (7539999/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (233051487000000000000000403573/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (290/1:ℚ) (306/1:ℚ) (13479321461666666666666689858073/370188800000000000000000640000:ℚ) (7539999/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J28
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J29
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job29
abbrev fee : ℚ := (47569/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1395670480333333333333335750313/3849963520000000000000006656000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[29]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(997479/4000000:ℚ)),
  (1,(23686987/25000000:ℚ)),
  (2,(217758151/100000000:ℚ)),
  (2,(213938723/50000000:ℚ)),
  (2,(78853949/10000000:ℚ)),
  (2,(1399436679/100000000:ℚ)),
  (2,(303777191/12500000:ℚ)),
  (2,(4165687047/100000000:ℚ)),
  (4,(1335812523/20000000:ℚ)),
  (4,(2591723247/25000000:ℚ)),
  (4,(4011846139/25000000:ℚ)),
  (4,(24801130849/100000000:ℚ)),
  (4,(155045099/400000:ℚ)),
  (4,(60173405023/100000000:ℚ)),
  (4,(93104931223/100000000:ℚ)),
  (4,(7191125393/5000000:ℚ)),
  (4,(44397179237/20000000:ℚ)),
  (4,(42811103579/12500000:ℚ)),
  (4,(264148880737/50000000:ℚ)),
  (4,(814829638357/100000000:ℚ)),
  (4,(1256703176921/100000000:ℚ)),
  (4,(1938150662209/100000000:ℚ)),
  (4,(1494537519677/50000000:ℚ)),
  (4,(4609813268027/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ)),
  (0,(4757369436753/100000000:ℚ))],(4757369436753/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1395670480333333333333335750313/3849963520000000000000006656000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) (290/1:ℚ) (306/1:ℚ) (2259306045000000000000003886783/61698133333333333333333440000:ℚ) (60149/800000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1395670480333333333333335750313/3849963520000000000000006656000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) (290/1:ℚ) (306/1:ℚ) (2259306045000000000000003886783/61698133333333333333333440000:ℚ) (60149/800000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J29
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J30
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job30
abbrev fee : ℚ := (25399/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (348258009666666666666667269797/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[30]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(2461519/10000000:ℚ)),
  (1,(5845333/6250000:ℚ)),
  (2,(26868527/12500000:ℚ)),
  (2,(105589037/25000000:ℚ)),
  (2,(778364237/100000000:ℚ)),
  (2,(172672307/12500000:ℚ)),
  (2,(599714547/25000000:ℚ)),
  (2,(2055966671/50000000:ℚ)),
  (4,(1318575301/20000000:ℚ)),
  (4,(10233119399/100000000:ℚ)),
  (4,(792015517/5000000:ℚ)),
  (4,(6120274741/25000000:ℚ)),
  (4,(9566707873/25000000:ℚ)),
  (4,(59410185601/100000000:ℚ)),
  (4,(91927358781/100000000:ℚ)),
  (4,(71003018187/50000000:ℚ)),
  (4,(219184200729/100000000:ℚ)),
  (4,(169083890927/50000000:ℚ)),
  (4,(260816804983/50000000:ℚ)),
  (4,(804551968033/100000000:ℚ)),
  (4,(1240852731661/100000000:ℚ)),
  (4,(1913705848481/100000000:ℚ)),
  (4,(29513759171/1000000:ℚ)),
  (4,(1137918305691/25000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ)),
  (0,(4728637830323/100000000:ℚ))],(4728637830323/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (348258009666666666666667269797/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13632351078333333333333356783323/370188800000000000000000640000:ℚ) (937179/12500000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (348258009666666666666667269797/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13632351078333333333333356783323/370188800000000000000000640000:ℚ) (937179/12500000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J30
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J31
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job31
abbrev fee : ℚ := (68031/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (11883705957264957264957285539/32905671111111111111111168000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[31]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(3037377/12500000:ℚ)),
  (1,(11540503/12500000:ℚ)),
  (2,(212187273/100000000:ℚ)),
  (2,(83386223/20000000:ℚ)),
  (2,(76836639/10000000:ℚ)),
  (2,(681817539/50000000:ℚ)),
  (2,(1184022799/50000000:ℚ)),
  (2,(4059116833/100000000:ℚ)),
  (4,(6508193051/100000000:ℚ)),
  (4,(5050839077/50000000:ℚ)),
  (4,(15636846467/100000000:ℚ)),
  (4,(24166646841/100000000:ℚ)),
  (4,(37780993403/100000000:ℚ)),
  (4,(58660237163/100000000:ℚ)),
  (4,(90770252993/100000000:ℚ)),
  (4,(28044225757/20000000:ℚ)),
  (4,(108215591727/50000000:ℚ)),
  (4,(166960903547/50000000:ℚ)),
  (4,(257542617669/50000000:ℚ)),
  (4,(198613212517/25000000:ℚ)),
  (4,(61263882589/5000000:ℚ)),
  (4,(944842853111/50000000:ℚ)),
  (4,(1457165863891/50000000:ℚ)),
  (4,(1123635805541/25000000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ)),
  (0,(587504367161/12500000:ℚ))],(587504367161/12500000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (11883705957264957264957285539/32905671111111111111111168000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) (290/1:ℚ) (306/1:ℚ) (3427216471666666666666672561487/92547200000000000000000160000:ℚ) (7476417/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (11883705957264957264957285539/32905671111111111111111168000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) (290/1:ℚ) (306/1:ℚ) (3427216471666666666666672561487/92547200000000000000000160000:ℚ) (7476417/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J31
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J32
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job32
abbrev fee : ℚ := (292361/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (693877577666666666666667868469/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[32]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(959533/4000000:ℚ)),
  (1,(18228711/20000000:ℚ)),
  (2,(104737107/50000000:ℚ)),
  (2,(411600169/100000000:ℚ)),
  (2,(379270969/50000000:ℚ)),
  (2,(336549857/25000000:ℚ)),
  (2,(1168883699/50000000:ℚ)),
  (2,(4007216333/100000000:ℚ)),
  (4,(6424978281/100000000:ℚ)),
  (4,(2493129131/25000000:ℚ)),
  (4,(964806957/6250000:ℚ)),
  (4,(2385764833/10000000:ℚ)),
  (4,(18651782967/50000000:ℚ)),
  (4,(28961629837/50000000:ℚ)),
  (4,(89633151143/100000000:ℚ)),
  (4,(27693414297/20000000:ℚ)),
  (4,(213725743831/100000000:ℚ)),
  (4,(329749207103/100000000:ℚ)),
  (4,(63581252509/12500000:ℚ)),
  (4,(156905649539/20000000:ℚ)),
  (4,(241994342347/20000000:ℚ)),
  (4,(1866080634333/100000000:ℚ)),
  (4,(2877927664481/100000000:ℚ)),
  (4,(4438400430837/100000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ)),
  (0,(2335780189003/50000000:ℚ))],(2335780189003/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (693877577666666666666667868469/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) (290/1:ℚ) (306/1:ℚ) (1531708966111111111111113745397/41132088888888888888888960000:ℚ) (7455579/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (693877577666666666666667868469/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) (290/1:ℚ) (306/1:ℚ) (1531708966111111111111113745397/41132088888888888888888960000:ℚ) (7455579/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J32
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J33
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job33
abbrev fee : ℚ := (78709/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1385116713666666666666669065813/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[33]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(11841497/50000000:ℚ)),
  (1,(89983451/100000000:ℚ)),
  (2,(206807961/100000000:ℚ)),
  (2,(203180597/50000000:ℚ)),
  (2,(748886981/100000000:ℚ)),
  (2,(265812917/20000000:ℚ)),
  (2,(2308011571/100000000:ℚ)),
  (2,(3956211243/100000000:ℚ)),
  (4,(99112487/1562500:ℚ)),
  (4,(9845583247/100000000:ℚ)),
  (4,(15240425527/100000000:ℚ)),
  (4,(23553980797/100000000:ℚ)),
  (4,(36834359957/100000000:ℚ)),
  (4,(57198961459/100000000:ℚ)),
  (4,(88515603409/100000000:ℚ)),
  (4,(68371585377/50000000:ℚ)),
  (4,(211066811993/100000000:ℚ)),
  (4,(162824165961/50000000:ℚ)),
  (4,(100465083917/20000000:ℚ)),
  (4,(774774236633/100000000:ℚ)),
  (4,(18670763429/1562500:ℚ)),
  (4,(460720324811/25000000:ℚ)),
  (4,(1421074666433/50000000:ℚ)),
  (4,(1095805662423/25000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ)),
  (0,(2321606886693/50000000:ℚ))],(2321606886693/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1385116713666666666666669065813/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6930947751666666666666678585599/185094400000000000000000320000:ℚ) (3717457/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1385116713666666666666669065813/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (6930947751666666666666678585599/185094400000000000000000320000:ℚ) (3717457/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J33
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J34
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job34
abbrev fee : ℚ := (339701/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (7200407666666666666666679139/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[34]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(23382903/100000000:ℚ)),
  (1,(44421629/50000000:ℚ)),
  (2,(51046867/25000000:ℚ)),
  (2,(80242427/20000000:ℚ)),
  (2,(739397729/100000000:ℚ)),
  (2,(1312223821/100000000:ℚ)),
  (2,(1139383217/50000000:ℚ)),
  (2,(15258131/390625:ℚ)),
  (4,(6262823603/100000000:ℚ)),
  (4,(4860414241/50000000:ℚ)),
  (4,(376182799/2500000:ℚ)),
  (4,(1453470313/6250000:ℚ)),
  (4,(9093297897/25000000:ℚ)),
  (4,(5648705893/10000000:ℚ)),
  (4,(87417172433/100000000:ℚ)),
  (4,(27009750419/20000000:ℚ)),
  (4,(208453347727/100000000:ℚ)),
  (4,(160808788661/50000000:ℚ)),
  (4,(248054479909/50000000:ℚ)),
  (4,(382593500679/50000000:ℚ)),
  (4,(590071605301/50000000:ℚ)),
  (4,(91003931303/5000000:ℚ)),
  (4,(561396547507/20000000:ℚ)),
  (4,(865797658973/20000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ)),
  (0,(4614994744889/100000000:ℚ))],(4614994744889/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (7200407666666666666666679139/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13938410311666666666666690633823/370188800000000000000000640000:ℚ) (370721/5000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (7200407666666666666666679139/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (13938410311666666666666690633823/370188800000000000000000640000:ℚ) (370721/5000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J34
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J35
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job35
abbrev fee : ℚ := (183563/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1379839830333333333333335723563/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[35]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(23087937/100000000:ℚ)),
  (1,(87722533/100000000:ℚ)),
  (2,(100805859/50000000:ℚ)),
  (2,(396150989/100000000:ℚ)),
  (2,(22814703/3125000:ℚ)),
  (2,(259134119/20000000:ℚ)),
  (2,(2250020623/100000000:ℚ)),
  (2,(1928403869/50000000:ℚ)),
  (4,(154595509/2500000:ℚ)),
  (4,(1919640753/20000000:ℚ)),
  (4,(1485749559/10000000:ℚ)),
  (4,(11481082507/50000000:ℚ)),
  (4,(4489985251/12500000:ℚ)),
  (4,(55787276311/100000000:ℚ)),
  (4,(21584358229/25000000:ℚ)),
  (4,(26676631921/20000000:ℚ)),
  (4,(205884339491/100000000:ℚ)),
  (4,(317655383293/100000000:ℚ)),
  (4,(244999117453/50000000:ℚ)),
  (4,(377881415761/50000000:ℚ)),
  (4,(1165609043033/100000000:ℚ)),
  (4,(1797663790037/100000000:ℚ)),
  (4,(346551783609/12500000:ℚ)),
  (4,(213783818873/5000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ)),
  (0,(4586902914529/100000000:ℚ))],(4586902914529/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1379839830333333333333335723563/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) (290/1:ℚ) (306/1:ℚ) (72994401666666666666666792169/1928066666666666666666670000:ℚ) (1478819/20000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1379839830333333333333335723563/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) (290/1:ℚ) (306/1:ℚ) (72994401666666666666666792169/1928066666666666666666670000:ℚ) (1478819/20000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J35
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J36
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job36
abbrev fee : ℚ := (79461/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (688600694333333333333334526219/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[36]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(1139899/5000000:ℚ)),
  (1,(21655211/25000000:ℚ)),
  (2,(199079719/100000000:ℚ)),
  (2,(391175813/100000000:ℚ)),
  (2,(144180339/20000000:ℚ)),
  (2,(639699271/50000000:ℚ)),
  (2,(2221763091/100000000:ℚ)),
  (2,(1904185453/50000000:ℚ)),
  (4,(610615907/10000000:ℚ)),
  (4,(2369415489/25000000:ℚ)),
  (4,(14670903449/100000000:ℚ)),
  (4,(4534757609/20000000:ℚ)),
  (4,(7094851461/20000000:ℚ)),
  (4,(3443709087/6250000:ℚ)),
  (4,(85275971217/100000000:ℚ)),
  (4,(65872877683/50000000:ℚ)),
  (4,(5083970087/2500000:ℚ)),
  (4,(1568801163/500000:ℚ)),
  (4,(483990904951/100000000:ℚ)),
  (4,(186624529627/25000000:ℚ)),
  (4,(2302641583/200000:ℚ)),
  (4,(443907052097/25000000:ℚ)),
  (4,(2738430690411/100000000:ℚ)),
  (4,(527908310507/12500000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ)),
  (0,(455893790487/10000000:ℚ))],(455893790487/10000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (688600694333333333333334526219/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (14091439928333333333333357559073/370188800000000000000000640000:ℚ) (7373937/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (688600694333333333333334526219/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) (290/1:ℚ) (306/1:ℚ) (14091439928333333333333357559073/370188800000000000000000640000:ℚ) (7373937/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J36
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J37
abbrev r := ClosedCusp.ActualS8Row290.row
abbrev job := ClosedCusp.ActualS8Row290.job37
abbrev fee : ℚ := (8609/200000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (458187649000000000000000793771/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row290.plan.jobs[37]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5628231/25000000:ℚ)),
  (1,(85537773/100000000:ℚ)),
  (2,(196590509/100000000:ℚ)),
  (2,(386284713/100000000:ℚ)),
  (2,(711887839/100000000:ℚ)),
  (2,(631700737/50000000:ℚ)),
  (2,(2193983087/100000000:ℚ)),
  (2,(3760752617/100000000:ℚ)),
  (4,(602981019/10000000:ℚ)),
  (4,(2339789301/25000000:ℚ)),
  (4,(181093307/1250000:ℚ)),
  (4,(2798785551/12500000:ℚ)),
  (4,(35036148307/100000000:ℚ)),
  (4,(27211502637/50000000:ℚ)),
  (4,(84232384979/100000000:ℚ)),
  (4,(65067959427/50000000:ℚ)),
  (4,(200875782717/100000000:ℚ)),
  (4,(309930649383/100000000:ℚ)),
  (4,(119521173467/25000000:ℚ)),
  (4,(368694676057/50000000:ℚ)),
  (4,(568636521267/50000000:ℚ)),
  (4,(4384908831/250000:ℚ)),
  (4,(108200765067/4000000:ℚ)),
  (4,(834347751591/20000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ)),
  (0,(4531099339031/100000000:ℚ))],(4531099339031/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (458187649000000000000000793771/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (7083977368333333333333345510849/185094400000000000000000320000:ℚ) (3676971/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 51
  intro n hn hc
  have lower : (((290/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(290/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((306/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (458187649000000000000000793771/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) (290/1:ℚ) (306/1:ℚ) (7083977368333333333333345510849/185094400000000000000000320000:ℚ) (3676971/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R290J37
end
namespace PrimeAlternative.SmoothSquares.Flexible.R290Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded290.plan
abbrev r:=ClosedCusp.Funded290.r
def slots : List ℕ := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job13.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job13.block.oscillation=Inline.S8R290J13.fee from by decide +kernel]
    exact Inline.S8R290J13.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job14.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job14.block.oscillation=Inline.S8R290J14.fee from by decide +kernel]
    exact Inline.S8R290J14.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job15.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job15.block.oscillation=Inline.S8R290J15.fee from by decide +kernel]
    exact Inline.S8R290J15.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job16.block.oscillation=Inline.S8R290J16.fee from by decide +kernel]
    exact Inline.S8R290J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job17.block.oscillation=Inline.S8R290J17.fee from by decide +kernel]
    exact Inline.S8R290J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job18.block.oscillation=Inline.S8R290J18.fee from by decide +kernel]
    exact Inline.S8R290J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job19.block.oscillation=Inline.S8R290J19.fee from by decide +kernel]
    exact Inline.S8R290J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job20.block.oscillation=Inline.S8R290J20.fee from by decide +kernel]
    exact Inline.S8R290J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job21.block.oscillation=Inline.S8R290J21.fee from by decide +kernel]
    exact Inline.S8R290J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job22.block.oscillation=Inline.S8R290J22.fee from by decide +kernel]
    exact Inline.S8R290J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job23.block.oscillation=Inline.S8R290J23.fee from by decide +kernel]
    exact Inline.S8R290J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job24.block.oscillation=Inline.S8R290J24.fee from by decide +kernel]
    exact Inline.S8R290J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job25.block.oscillation=Inline.S8R290J25.fee from by decide +kernel]
    exact Inline.S8R290J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job26.block.oscillation=Inline.S8R290J26.fee from by decide +kernel]
    exact Inline.S8R290J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job27.block.oscillation=Inline.S8R290J27.fee from by decide +kernel]
    exact Inline.S8R290J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job28.block.oscillation=Inline.S8R290J28.fee from by decide +kernel]
    exact Inline.S8R290J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job29.block.oscillation=Inline.S8R290J29.fee from by decide +kernel]
    exact Inline.S8R290J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job30.block.oscillation=Inline.S8R290J30.fee from by decide +kernel]
    exact Inline.S8R290J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job31.block.oscillation=Inline.S8R290J31.fee from by decide +kernel]
    exact Inline.S8R290J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job32.block.oscillation=Inline.S8R290J32.fee from by decide +kernel]
    exact Inline.S8R290J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job33.block.oscillation=Inline.S8R290J33.fee from by decide +kernel]
    exact Inline.S8R290J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job34.block.oscillation=Inline.S8R290J34.fee from by decide +kernel]
    exact Inline.S8R290J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job35.block.oscillation=Inline.S8R290J35.fee from by decide +kernel]
    exact Inline.S8R290J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job36.block.oscillation=Inline.S8R290J36.fee from by decide +kernel]
    exact Inline.S8R290J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job37.block.oscillation=Inline.S8R290J37.fee from by decide +kernel]
    exact Inline.S8R290J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job53.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job53.block.oscillation=Inline.S8R290J53.fee from by decide +kernel]
    exact Inline.S8R290J53.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job54.block.oscillation=Inline.S8R290J54.fee from by decide +kernel]
    exact Inline.S8R290J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job55.block.oscillation=Inline.S8R290J55.fee from by decide +kernel]
    exact Inline.S8R290J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job56.block.oscillation=Inline.S8R290J56.fee from by decide +kernel]
    exact Inline.S8R290J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job57.block.oscillation=Inline.S8R290J57.fee from by decide +kernel]
    exact Inline.S8R290J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job58.block.oscillation=Inline.S8R290J58.fee from by decide +kernel]
    exact Inline.S8R290J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job59.block.oscillation=Inline.S8R290J59.fee from by decide +kernel]
    exact Inline.S8R290J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job60.block.oscillation=Inline.S8R290J60.fee from by decide +kernel]
    exact Inline.S8R290J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job61.block.oscillation=Inline.S8R290J61.fee from by decide +kernel]
    exact Inline.S8R290J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job62.block.oscillation=Inline.S8R290J62.fee from by decide +kernel]
    exact Inline.S8R290J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job63.block.oscillation=Inline.S8R290J63.fee from by decide +kernel]
    exact Inline.S8R290J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job64.block.oscillation=Inline.S8R290J64.fee from by decide +kernel]
    exact Inline.S8R290J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job65.block.oscillation=Inline.S8R290J65.fee from by decide +kernel]
    exact Inline.S8R290J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job66.block.oscillation=Inline.S8R290J66.fee from by decide +kernel]
    exact Inline.S8R290J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job67.block.oscillation=Inline.S8R290J67.fee from by decide +kernel]
    exact Inline.S8R290J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job68.block.oscillation=Inline.S8R290J68.fee from by decide +kernel]
    exact Inline.S8R290J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job69.block.oscillation=Inline.S8R290J69.fee from by decide +kernel]
    exact Inline.S8R290J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job70.block.oscillation=Inline.S8R290J70.fee from by decide +kernel]
    exact Inline.S8R290J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job71.block.oscillation=Inline.S8R290J71.fee from by decide +kernel]
    exact Inline.S8R290J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job72.block.oscillation=Inline.S8R290J72.fee from by decide +kernel]
    exact Inline.S8R290J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job73.block.oscillation=Inline.S8R290J73.fee from by decide +kernel]
    exact Inline.S8R290J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job74.block.oscillation=Inline.S8R290J74.fee from by decide +kernel]
    exact Inline.S8R290J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job75.block.oscillation=Inline.S8R290J75.fee from by decide +kernel]
    exact Inline.S8R290J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job76.block.oscillation=Inline.S8R290J76.fee from by decide +kernel]
    exact Inline.S8R290J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job77.block.oscillation=Inline.S8R290J77.fee from by decide +kernel]
    exact Inline.S8R290J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job78.block.oscillation=Inline.S8R290J78.fee from by decide +kernel]
    exact Inline.S8R290J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job79.block.oscillation=Inline.S8R290J79.fee from by decide +kernel]
    exact Inline.S8R290J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job80.block.oscillation=Inline.S8R290J80.fee from by decide +kernel]
    exact Inline.S8R290J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job81.block.oscillation=Inline.S8R290J81.fee from by decide +kernel]
    exact Inline.S8R290J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job82.block.oscillation=Inline.S8R290J82.fee from by decide +kernel]
    exact Inline.S8R290J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job83.block.oscillation=Inline.S8R290J83.fee from by decide +kernel]
    exact Inline.S8R290J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job84.block.oscillation=Inline.S8R290J84.fee from by decide +kernel]
    exact Inline.S8R290J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job85.block.oscillation=Inline.S8R290J85.fee from by decide +kernel]
    exact Inline.S8R290J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job86.block.oscillation=Inline.S8R290J86.fee from by decide +kernel]
    exact Inline.S8R290J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job87.block.oscillation=Inline.S8R290J87.fee from by decide +kernel]
    exact Inline.S8R290J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job88.block.oscillation=Inline.S8R290J88.fee from by decide +kernel]
    exact Inline.S8R290J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job89.block.oscillation=Inline.S8R290J89.fee from by decide +kernel]
    exact Inline.S8R290J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job90.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job90.block.oscillation=Inline.S8R290J90.fee from by decide +kernel]
    exact Inline.S8R290J90.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job91.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job91.block.oscillation=Inline.S8R290J91.fee from by decide +kernel]
    exact Inline.S8R290J91.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job92.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job92.block.oscillation=Inline.S8R290J92.fee from by decide +kernel]
    exact Inline.S8R290J92.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job93.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job93.block.oscillation=Inline.S8R290J93.fee from by decide +kernel]
    exact Inline.S8R290J93.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job94.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job94.block.oscillation=Inline.S8R290J94.fee from by decide +kernel]
    exact Inline.S8R290J94.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job95.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job95.block.oscillation=Inline.S8R290J95.fee from by decide +kernel]
    exact Inline.S8R290J95.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job96.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job96.block.oscillation=Inline.S8R290J96.fee from by decide +kernel]
    exact Inline.S8R290J96.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job97.block.oscillation=Inline.S8R290J97.fee from by decide +kernel]
    exact Inline.S8R290J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job98.block.oscillation=Inline.S8R290J98.fee from by decide +kernel]
    exact Inline.S8R290J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job99.block.oscillation=Inline.S8R290J99.fee from by decide +kernel]
    exact Inline.S8R290J99.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job100.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job100.block.oscillation=Inline.S8R290J100.fee from by decide +kernel]
    exact Inline.S8R290J100.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job101.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job101.block.oscillation=Inline.S8R290J101.fee from by decide +kernel]
    exact Inline.S8R290J101.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded290.job102.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded290.job102.block.oscillation=Inline.S8R290J102.fee from by decide +kernel]
    exact Inline.S8R290J102.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R290Funded
