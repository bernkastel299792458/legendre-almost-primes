import S8.RealRows.Funded306
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.S8R306G105
import PrimeAlternative.SmoothSquares.GEPhysical
import S8.RealRows.ActualS8Row306
import PrimeAlternative.SmoothSquares.Direct
import PrimeAlternative.SmoothSquares.FinitePhysical
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J52
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job52
abbrev fee : ℚ := (169646678528879/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (26317434333333333333333379031/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[52]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (26317434333333333333333379031/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (325/1:ℚ) (1251223261666666666666668811313/25707555555555555555555600000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (26317434333333333333333379031/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (325/1:ℚ) (1251223261666666666666668811313/25707555555555555555555600000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J52
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J53
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job53
abbrev fee : ℚ := (858516694090573/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[53]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (325/1:ℚ) (216012795000000000000000370073/4284592592592592592592600000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (325/1:ℚ) (216012795000000000000000370073/4284592592592592592592600000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J53
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J54
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job54
abbrev fee : ℚ := (137758555832593/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[54]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (325/1:ℚ) (82558448666666666666666810141/1606722222222222222222225000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (325/1:ℚ) (82558448666666666666666810141/1606722222222222222222225000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J54
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J55
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job55
abbrev fee : ℚ := (354992336483333/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[55]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) (325/1:ℚ) (865672283000000000000001505129/17138370370370370370370400000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (50921899000000000000000088537/160415146666666666666666944000:ℚ) (50921899000000000000000088537/160415146666666666666666944000:ℚ) (325/1:ℚ) (865672283000000000000001505129/17138370370370370370370400000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J55
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J56
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job56
abbrev fee : ℚ := (287696825444767/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[56]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) (325/1:ℚ) (1280014926333333333333335559931/25707555555555555555555600000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (75294995666666666666666797643/240622720000000000000000416000:ℚ) (75294995666666666666666797643/240622720000000000000000416000:ℚ) (325/1:ℚ) (1280014926333333333333335559931/25707555555555555555555600000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J56
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J57
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job57
abbrev fee : ℚ := (7362483821121/8000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[57]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (325/1:ℚ) (2570241928333333333333337805937/51415111111111111111111200000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (325/1:ℚ) (2570241928333333333333337805937/51415111111111111111111200000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J57
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J58
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job58
abbrev fee : ℚ := (296854454853211/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[58]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (325/1:ℚ) (70149678333333333333333455467/1428197530864197530864200000:ℚ) (536791/3125000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (325/1:ℚ) (70149678333333333333333455467/1428197530864197530864200000:ℚ) (536791/3125000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J58
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J59
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job59
abbrev fee : ℚ := (383290969388789/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[59]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (325/1:ℚ) (2480534911666666666666670987687/51415111111111111111111200000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (325/1:ℚ) (2480534911666666666666670987687/51415111111111111111111200000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J59
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J60
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job60
abbrev fee : ℚ := (62255785214791/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[60]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (325/1:ℚ) (1217840701666666666666668789281/25707555555555555555555600000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (71869056333333333333333458593/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (325/1:ℚ) (1217840701666666666666668789281/25707555555555555555555600000:ℚ) (1043249/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J60
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J61
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job61
abbrev fee : ℚ := (318013468612879/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[61]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (325/1:ℚ) (796942631666666666666668056479/17138370370370370370370400000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (47341714333333333333333415887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (325/1:ℚ) (796942631666666666666668056479/17138370370370370370370400000:ℚ) (16464257/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J61
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J62
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job62
abbrev fee : ℚ := (323012516115979/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[62]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (325/1:ℚ) (293246798333333333333333845039/6426888888888888888888900000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (325/1:ℚ) (293246798333333333333333845039/6426888888888888888888900000:ℚ) (3249121/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J62
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J63
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job63
abbrev fee : ℚ := (209686776918143/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[63]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (325/1:ℚ) (2301120878333333333333337351187/51415111111111111111111200000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (325/1:ℚ) (2301120878333333333333337351187/51415111111111111111111200000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J63
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J64
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job64
abbrev fee : ℚ := (136957420227597/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[64]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (325/1:ℚ) (376044561666666666666667323677/8569185185185185185185200000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (325/1:ℚ) (376044561666666666666667323677/8569185185185185185185200000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J64
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J65
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job65
abbrev fee : ℚ := (71573413333507/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[65]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (325/1:ℚ) (59767942207207207207207311701/1389597597597597597597600000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (325/1:ℚ) (59767942207207207207207311701/1389597597597597597597600000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J65
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J66
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job66
abbrev fee : ℚ := (308002479383319/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[66]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (325/1:ℚ) (541640088333333333333334280953/12853777777777777777777800000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (325/1:ℚ) (541640088333333333333334280953/12853777777777777777777800000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J66
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J67
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job67
abbrev fee : ℚ := (176022068031533/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[67]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (325/1:ℚ) (235745205000000000000000412743/5712790123456790123456800000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (325/1:ℚ) (235745205000000000000000412743/5712790123456790123456800000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J67
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J68
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job68
abbrev fee : ℚ := (358663278314147/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[68]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (325/1:ℚ) (1038426668333333333333335152781/25707555555555555555555600000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (325/1:ℚ) (1038426668333333333333335152781/25707555555555555555555600000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J68
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J69
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job69
abbrev fee : ℚ := (165724119222937/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (77788614179487179487179623501/296151040000000000000000512000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[69]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (77788614179487179487179623501/296151040000000000000000512000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (16121438101666666666666694944121/411320888888888888888889600000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (77788614179487179487179623501/296151040000000000000000512000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (16121438101666666666666694944121/411320888888888888888889600000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J69
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J70
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job70
abbrev fee : ℚ := (272976397498859/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (36534909740740740740740804819/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[70]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (36534909740740740740740804819/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (325/1:ℚ) (1751401115000000000000003074569/45702320987654320987654400000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (36534909740740740740740804819/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (325/1:ℚ) (1751401115000000000000003074569/45702320987654320987654400000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J70
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J71
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job71
abbrev fee : ℚ := (225482489493421/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (964783132333333333333335026413/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[71]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (964783132333333333333335026413/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15583196001666666666666694034621/411320888888888888888889600000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (964783132333333333333335026413/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15583196001666666666666694034621/411320888888888888888889600000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J71
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J72
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job72
abbrev fee : ℚ := (214195435532859/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (950527477666666666666668335513/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[72]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (950527477666666666666668335513/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15403781968333333333333360398121/411320888888888888888889600000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (950527477666666666666668335513/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15403781968333333333333360398121/411320888888888888888889600000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J72
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J73
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job73
abbrev fee : ℚ := (258531337381299/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (313324570333333333333333883671/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[73]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (313324570333333333333333883671/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (325/1:ℚ) (5074789311666666666666675587207/137106962962962962962963200000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (313324570333333333333333883671/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (325/1:ℚ) (5074789311666666666666675587207/137106962962962962962963200000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J73
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J74
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job74
abbrev fee : ℚ := (50475750182377/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (925718056333333333333334960113/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[74]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (925718056333333333333334960113/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15044953901666666666666693125121/411320888888888888888889600000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (925718056333333333333334960113/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (15044953901666666666666693125121/411320888888888888888889600000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J74
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J75
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job75
abbrev fee : ℚ := (24828096285167/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911462401666666666666668269213/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[75]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (911462401666666666666668269213/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14865539868333333333333359488621/411320888888888888888889600000:ℚ) (314863/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (911462401666666666666668269213/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14865539868333333333333359488621/411320888888888888888889600000:ℚ) (314863/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J75
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J76
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job76
abbrev fee : ℚ := (245529892645717/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (299068915666666666666667192771/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[76]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (299068915666666666666667192771/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4895375278333333333333341950707/137106962962962962962963200000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (299068915666666666666667192771/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4895375278333333333333341950707/137106962962962962962963200000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J76
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J77
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job77
abbrev fee : ℚ := (243672598835059/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (882951092333333333333334887413/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[77]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (882951092333333333333334887413/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14506711801666666666666692215621/411320888888888888888889600000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (882951092333333333333334887413/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14506711801666666666666692215621/411320888888888888888889600000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J77
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J78
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job78
abbrev fee : ℚ := (302803153114417/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (872397325666666666666668202913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[78]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (872397325666666666666668202913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (325/1:ℚ) (14327297768333333333333358579121/411320888888888888888889600000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (872397325666666666666668202913/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (325/1:ℚ) (14327297768333333333333358579121/411320888888888888888889600000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J78
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J79
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job79
abbrev fee : ℚ := (37958696483519/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (859716666333333333333334847863/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[79]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (859716666333333333333334847863/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14237590751666666666666691760871/411320888888888888888889600000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (859716666333333333333334847863/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14237590751666666666666691760871/411320888888888888888889600000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J79
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J80
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job80
abbrev fee : ℚ := (16836535152311/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (852864787666666666666668169763/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[80]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (852864787666666666666668169763/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14058176718333333333333358124371/411320888888888888888889600000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (852864787666666666666668169763/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (325/1:ℚ) (14058176718333333333333358124371/411320888888888888888889600000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J80
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J81
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job81
abbrev fee : ℚ := (53831342794017/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (278302415000000000000000490821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[81]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (278302415000000000000000490821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4626254228333333333333341495957/137106962962962962962963200000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (278302415000000000000000490821/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4626254228333333333333341495957/137106962962962962962963200000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J81
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J82
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job82
abbrev fee : ℚ := (268902465883823/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (820651590333333333333334781563/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[82]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (820651590333333333333334781563/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13699348651666666666666690851371/411320888888888888888889600000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (820651590333333333333334781563/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13699348651666666666666690851371/411320888888888888888889600000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J82
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J83
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job83
abbrev fee : ℚ := (371067189231409/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (801119052333333333333334748413/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[83]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (801119052333333333333334748413/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13430227601666666666666690396621/411320888888888888888889600000:ℚ) (9293/78125:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (801119052333333333333334748413/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13430227601666666666666690396621/411320888888888888888889600000:ℚ) (9293/78125:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J83
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J84
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job84
abbrev fee : ℚ := (240829885407819/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (783161509666666666666668051113/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[84]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (783161509666666666666668051113/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13250813568333333333333356760121/411320888888888888888889600000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (783161509666666666666668051113/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (13250813568333333333333356760121/411320888888888888888889600000:ℚ) (9644963/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J84
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J85
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job85
abbrev fee : ℚ := (187678183910873/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (258769877000000000000000457671/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[85]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (258769877000000000000000457671/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4357133178333333333333341041207/137106962962962962962963200000:ℚ) (150007/1562500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (258769877000000000000000457671/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (325/1:ℚ) (4357133178333333333333341041207/137106962962962962962963200000:ℚ) (150007/1562500:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J85
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J86
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job86
abbrev fee : ℚ := (75324319934401/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[86]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (12891985501666666666666689487121/411320888888888888888889600000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (325/1:ℚ) (12891985501666666666666689487121/411320888888888888888889600000:ℚ) (1911309/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J86
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J87
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job87
abbrev fee : ℚ := (151017601019987/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1546978032571032571032573773/8004082162162162162162176000:ℚ) (1546978032571032571032573773/8004082162162162162162176000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[87]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (1546978032571032571032573773/8004082162162162162162176000:ℚ) (1546978032571032571032573773/8004082162162162162162176000:ℚ) (325/1:ℚ) (341882145198198198198198803833/11116780780780780780780800000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (1546978032571032571032573773/8004082162162162162162176000:ℚ) (1546978032571032571032573773/8004082162162162162162176000:ℚ) (325/1:ℚ) (341882145198198198198198803833/11116780780780780780780800000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J87
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J88
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job88
abbrev fee : ℚ := (23599626552453/62500000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (81504740777777777777777922257/427773724444444444444445184000:ℚ) (81504740777777777777777922257/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[88]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (81504740777777777777777922257/427773724444444444444445184000:ℚ) (81504740777777777777777922257/427773724444444444444445184000:ℚ) (325/1:ℚ) (1385580593222222222222224678369/45702320987654320987654400000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (81504740777777777777777922257/427773724444444444444445184000:ℚ) (81504740777777777777777922257/427773724444444444444445184000:ℚ) (325/1:ℚ) (1385580593222222222222224678369/45702320987654320987654400000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J88
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J89
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job89
abbrev fee : ℚ := (449995370748221/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (44790535666666666666666746143/240622720000000000000000416000:ℚ) (44790535666666666666666746143/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[89]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (44790535666666666666666746143/240622720000000000000000416000:ℚ) (44790535666666666666666746143/240622720000000000000000416000:ℚ) (325/1:ℚ) (761439106333333333333334684431/25707555555555555555555600000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (44790535666666666666666746143/240622720000000000000000416000:ℚ) (44790535666666666666666746143/240622720000000000000000416000:ℚ) (325/1:ℚ) (761439106333333333333334684431/25707555555555555555555600000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J89
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J90
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job90
abbrev fee : ℚ := (191730031656293/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (696052586333333333333334569863/3849963520000000000000006656000:ℚ) (696052586333333333333334569863/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[90]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (696052586333333333333334569863/3849963520000000000000006656000:ℚ) (696052586333333333333334569863/3849963520000000000000006656000:ℚ) (325/1:ℚ) (11832893967666666666666687687671/411320888888888888888889600000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (696052586333333333333334569863/3849963520000000000000006656000:ℚ) (696052586333333333333334569863/3849963520000000000000006656000:ℚ) (325/1:ℚ) (11832893967666666666666687687671/411320888888888888888889600000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J90
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J91
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job91
abbrev fee : ℚ := (213586765906777/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (685498819666666666666667885363/3849963520000000000000006656000:ℚ) (685498819666666666666667885363/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[91]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (685498819666666666666667885363/3849963520000000000000006656000:ℚ) (685498819666666666666667885363/3849963520000000000000006656000:ℚ) (325/1:ℚ) (11653479934333333333333354051171/411320888888888888888889600000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (685498819666666666666667885363/3849963520000000000000006656000:ℚ) (685498819666666666666667885363/3849963520000000000000006656000:ℚ) (325/1:ℚ) (11653479934333333333333354051171/411320888888888888888889600000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J91
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J92
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job92
abbrev fee : ℚ := (225472159237023/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (12816881358974358974358997169/74037760000000000000000128000:ℚ) (12816881358974358974358997169/74037760000000000000000128000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[92]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (12816881358974358974358997169/74037760000000000000000128000:ℚ) (12816881358974358974358997169/74037760000000000000000128000:ℚ) (325/1:ℚ) (2832530780333333333333338374349/102830222222222222222222400000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (12816881358974358974358997169/74037760000000000000000128000:ℚ) (12816881358974358974358997169/74037760000000000000000128000:ℚ) (325/1:ℚ) (2832530780333333333333338374349/102830222222222222222222400000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J92
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J93
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job93
abbrev fee : ℚ := (408030081343323/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6871103666666666666666678903/40103786666666666666666736000:ℚ) (6871103666666666666666678903/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[93]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (6871103666666666666666678903/40103786666666666666666736000:ℚ) (6871103666666666666666678903/40103786666666666666666736000:ℚ) (325/1:ℚ) (116808762333333333333333541351/4284592592592592592592600000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (6871103666666666666666678903/40103786666666666666666736000:ℚ) (6871103666666666666666678903/40103786666666666666666736000:ℚ) (325/1:ℚ) (116808762333333333333333541351/4284592592592592592592600000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J93
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J94
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job94
abbrev fee : ℚ := (91327884577671/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2719621905982905982905987757/16452835555555555555555584000:ℚ) (2719621905982905982905987757/16452835555555555555555584000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[94]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (2719621905982905982905987757/16452835555555555555555584000:ℚ) (2719621905982905982905987757/16452835555555555555555584000:ℚ) (325/1:ℚ) (601036441222222222222223294297/22851160493827160493827200000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (2719621905982905982905987757/16452835555555555555555584000:ℚ) (2719621905982905982905987757/16452835555555555555555584000:ℚ) (325/1:ℚ) (601036441222222222222223294297/22851160493827160493827200000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J94
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J95
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job95
abbrev fee : ℚ := (185836056467441/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (311067935666666666666667222119/1924981760000000000000003328000:ℚ) (311067935666666666666667222119/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[95]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (311067935666666666666667222119/1924981760000000000000003328000:ℚ) (311067935666666666666667222119/1924981760000000000000003328000:ℚ) (325/1:ℚ) (5288154906333333333333342776023/205660444444444444444444800000:ℚ) (183157/2000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (311067935666666666666667222119/1924981760000000000000003328000:ℚ) (311067935666666666666667222119/1924981760000000000000003328000:ℚ) (325/1:ℚ) (5288154906333333333333342776023/205660444444444444444444800000:ℚ) (183157/2000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J95
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J96
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job96
abbrev fee : ℚ := (645861506975529/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2914928948717948717948723161/18509440000000000000000032000:ℚ) (2914928948717948717948723161/18509440000000000000000032000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[96]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (2914928948717948717948723161/18509440000000000000000032000:ℚ) (2914928948717948717948723161/18509440000000000000000032000:ℚ) (325/1:ℚ) (644199297666666666666667818581/25707555555555555555555600000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (2914928948717948717948723161/18509440000000000000000032000:ℚ) (2914928948717948717948723161/18509440000000000000000032000:ℚ) (325/1:ℚ) (644199297666666666666667818581/25707555555555555555555600000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J96
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J97
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job97
abbrev fee : ℚ := (311078759560547/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (11243188282051282051282071419/74037760000000000000000128000:ℚ) (11243188282051282051282071419/74037760000000000000000128000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[97]?=some job := by rfl
theorem receipt : PrimeAlternative.SmoothSquares.GE.check r adjusted (11243188282051282051282071419/74037760000000000000000128000:ℚ) (11243188282051282051282071419/74037760000000000000000128000:ℚ) (325/1:ℚ) (2484744610333333333333337783599/102830222222222222222222400000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  exact PrimeAlternative.SmoothSquares.GE.physical pe r row.1 row.2 adjusted (11243188282051282051282071419/74037760000000000000000128000:ℚ) (11243188282051282051282071419/74037760000000000000000128000:ℚ) (325/1:ℚ) (2484744610333333333333337783599/102830222222222222222222400000:ℚ) (1812683/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J97
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J98
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job98
abbrev fee : ℚ := (290969054542661/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (7922085222222222222222236429/53471715555555555555555648000:ℚ) (7922085222222222222222236429/53471715555555555555555648000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(580387/2000000:ℚ)),
  (1,(55129459/50000000:ℚ)),
  (2,(253406841/100000000:ℚ)),
  (2,(497924287/100000000:ℚ)),
  (2,(229407373/25000000:ℚ)),
  (2,(1628535267/100000000:ℚ)),
  (2,(1414031449/50000000:ℚ)),
  (2,(193905687/4000000:ℚ)),
  (4,(3886238363/50000000:ℚ)),
  (4,(12064033401/100000000:ℚ)),
  (4,(1867446529/10000000:ℚ)),
  (4,(28861267429/100000000:ℚ)),
  (4,(44757435881/100000000:ℚ)),
  (4,(34608039313/50000000:ℚ)),
  (4,(6680801089/6250000:ℚ)),
  (4,(16496463711/10000000:ℚ)),
  (4,(127248837359/50000000:ℚ)),
  (4,(24534780207/6250000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ)),
  (0,(404894739417/100000000:ℚ))],(404894739417/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 2 r adjusted (7922085222222222222222236429/53471715555555555555555648000:ℚ) (7922085222222222222222236429/53471715555555555555555648000:ℚ) (306/1:ℚ) (325/1:ℚ) (134675448777777777777778019293/5712790123456790123456800000:ℚ) (6854689/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 2 pe r row.1 row.2 adjusted (7922085222222222222222236429/53471715555555555555555648000:ℚ) (7922085222222222222222236429/53471715555555555555555648000:ℚ) (306/1:ℚ) (325/1:ℚ) (134675448777777777777778019293/5712790123456790123456800000:ℚ) (6854689/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J98
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J99
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job99
abbrev fee : ℚ := (161282713740327/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21326323717948717948717987/144605000000000000000000250:ℚ) (21326323717948717948717987/144605000000000000000000250:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[99]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(911741/3125000:ℚ)),
  (1,(110853013/100000000:ℚ)),
  (2,(254772241/100000000:ℚ)),
  (2,(50060719/10000000:ℚ)),
  (2,(11532173/1250000:ℚ)),
  (2,(16373101/1000000:ℚ)),
  (2,(568660199/20000000:ℚ)),
  (2,(2436881059/50000000:ℚ)),
  (4,(1953589047/25000000:ℚ)),
  (4,(12129036521/100000000:ℚ)),
  (4,(4693771643/25000000:ℚ)),
  (4,(1450838849/5000000:ℚ)),
  (4,(44996337123/100000000:ℚ)),
  (4,(34791899841/50000000:ℚ)),
  (4,(107459369459/100000000:ℚ)),
  (4,(165837954637/100000000:ℚ)),
  (4,(255844186621/100000000:ℚ)),
  (4,(197316417873/50000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ)),
  (0,(399968946553/100000000:ℚ))],(399968946553/100000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (21326323717948717948717987/144605000000000000000000250:ℚ) (21326323717948717948717987/144605000000000000000000250:ℚ) (306/1:ℚ) (325/1:ℚ) (4713117541666666666666675127/200840277777777777777778125:ℚ) (6826761/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (21326323717948717948717987/144605000000000000000000250:ℚ) (21326323717948717948717987/144605000000000000000000250:ℚ) (306/1:ℚ) (325/1:ℚ) (4713117541666666666666675127/200840277777777777777778125:ℚ) (6826761/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J99
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J100
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job100
abbrev fee : ℚ := (247915656021949/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69261035666666666666666791211/481245440000000000000000832000:ℚ) (69261035666666666666666791211/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[100]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(1501423/5000000:ℚ)),
  (1,(57046513/50000000:ℚ)),
  (2,(32777341/12500000:ℚ)),
  (2,(103047789/20000000:ℚ)),
  (2,(949538843/100000000:ℚ)),
  (2,(67406617/4000000:ℚ)),
  (2,(2926405041/100000000:ℚ)),
  (2,(2508106257/50000000:ℚ)),
  (4,(1608550863/20000000:ℚ)),
  (4,(12483544193/100000000:ℚ)),
  (4,(193238451/1000000:ℚ)),
  (4,(14932439899/50000000:ℚ)),
  (4,(9259879907/20000000:ℚ)),
  (4,(14317925043/20000000:ℚ)),
  (4,(110549867143/100000000:ℚ)),
  (4,(170601911117/100000000:ℚ)),
  (4,(26318948267/10000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ)),
  (0,(187350229403/50000000:ℚ))],(187350229403/50000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (69261035666666666666666791211/481245440000000000000000832000:ℚ) (69261035666666666666666791211/481245440000000000000000832000:ℚ) (306/1:ℚ) (325/1:ℚ) (1177437606333333333333335450587/51415111111111111111111200000:ℚ) (3385957/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (69261035666666666666666791211/481245440000000000000000832000:ℚ) (69261035666666666666666791211/481245440000000000000000832000:ℚ) (306/1:ℚ) (325/1:ℚ) (1177437606333333333333335450587/51415111111111111111111200000:ℚ) (3385957/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J100
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J101
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job101
abbrev fee : ℚ := (530512699392649/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (11335133666666666666666687081/80207573333333333333333472000:ℚ) (11335133666666666666666687081/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[101]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(6136443/20000000:ℚ)),
  (1,(23315393/20000000:ℚ)),
  (2,(267927537/100000000:ℚ)),
  (2,(526456301/100000000:ℚ)),
  (2,(970211417/100000000:ℚ)),
  (2,(430463363/25000000:ℚ)),
  (2,(2990116309/100000000:ℚ)),
  (2,(5125421341/100000000:ℚ)),
  (4,(1027231813/12500000:ℚ)),
  (4,(12755325583/100000000:ℚ)),
  (4,(987227393/5000000:ℚ)),
  (4,(30515073239/100000000:ℚ)),
  (4,(9459713037/20000000:ℚ)),
  (4,(1142621823/1562500:ℚ)),
  (4,(451679717/400000:ℚ)),
  (4,(87127704917/50000000:ℚ)),
  (4,(268822685859/100000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ)),
  (0,(178500022649/50000000:ℚ))],(178500022649/50000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (11335133666666666666666687081/80207573333333333333333472000:ℚ) (11335133666666666666666687081/80207573333333333333333472000:ℚ) (306/1:ℚ) (325/1:ℚ) (192697272333333333333333680377/8569185185185185185185200000:ℚ) (209949/3125000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (11335133666666666666666687081/80207573333333333333333472000:ℚ) (11335133666666666666666687081/80207573333333333333333472000:ℚ) (306/1:ℚ) (325/1:ℚ) (192697272333333333333333680377/8569185185185185185185200000:ℚ) (209949/3125000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J101
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J102
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job102
abbrev fee : ℚ := (27963139955193/100000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[102]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(31402839/100000000:ℚ)),
  (1,(59657487/50000000:ℚ)),
  (2,(274220271/100000000:ℚ)),
  (2,(538821023/100000000:ℚ)),
  (2,(496499241/50000000:ℚ)),
  (2,(176229411/10000000:ℚ)),
  (2,(1530172139/50000000:ℚ)),
  (2,(262290029/5000000:ℚ)),
  (4,(4205432399/50000000:ℚ)),
  (4,(2610981221/20000000:ℚ)),
  (4,(20208282157/100000000:ℚ)),
  (4,(121999108/390625:ℚ)),
  (4,(24200049271/50000000:ℚ)),
  (4,(2992947553/4000000:ℚ)),
  (4,(57766556401/50000000:ℚ)),
  (4,(89141881381/50000000:ℚ)),
  (4,(275033923627/100000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ)),
  (0,(67796986983/20000000:ℚ))],(67796986983/20000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 2 r adjusted (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2267513759666666666666670755399/102830222222222222222222400000:ℚ) (6666073/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 2 pe r row.1 row.2 adjusted (133383162333333333333333573847/962490880000000000000001664000:ℚ) (133383162333333333333333573847/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2267513759666666666666670755399/102830222222222222222222400000:ℚ) (6666073/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J102
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J103
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job103
abbrev fee : ℚ := (317600662731289/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (14645351888888888888888915333/106943431111111111111111296000:ℚ) (14542521666666666666666692933/106943431111111111111111296000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[103]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(8075239/25000000:ℚ)),
  (1,(15340921/12500000:ℚ)),
  (2,(14103147/5000000:ℚ)),
  (2,(277115621/50000000:ℚ)),
  (2,(255349531/25000000:ℚ)),
  (2,(1812695517/100000000:ℚ)),
  (2,(3147869771/100000000:ℚ)),
  (2,(5395829871/100000000:ℚ)),
  (4,(8651414559/100000000:ℚ)),
  (4,(13428274911/100000000:ℚ)),
  (4,(20786236691/100000000:ℚ)),
  (4,(8031249177/25000000:ℚ)),
  (4,(24887695703/50000000:ℚ)),
  (4,(4808934159/6250000:ℚ)),
  (4,(23760023607/20000000:ℚ)),
  (4,(183321142661/100000000:ℚ)),
  (4,(282801830477/100000000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ)),
  (0,(41068564459/12500000:ℚ))],(41068564459/12500000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (14645351888888888888888915333/106943431111111111111111296000:ℚ) (14542521666666666666666692933/106943431111111111111111296000:ℚ) (306/1:ℚ) (325/1:ℚ) (247222868333333333333333779861/11425580246913580246913600000:ℚ) (6640379/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (14645351888888888888888915333/106943431111111111111111296000:ℚ) (14542521666666666666666692933/106943431111111111111111296000:ℚ) (306/1:ℚ) (325/1:ℚ) (247222868333333333333333779861/11425580246913580246913600000:ℚ) (6640379/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J103
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J104
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job104
abbrev fee : ℚ := (3906809/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (127456755666666666666666897347/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[104]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(34132369/100000000:ℚ)),
  (1,(25937163/20000000:ℚ)),
  (2,(14902773/5000000:ℚ)),
  (2,(73206909/12500000:ℚ)),
  (2,(539654887/50000000:ℚ)),
  (2,(1915472471/100000000:ℚ)),
  (2,(1663174491/50000000:ℚ)),
  (2,(1140352969/20000000:ℚ)),
  (4,(9141936009/100000000:ℚ)),
  (4,(14189636747/100000000:ℚ)),
  (4,(10982391631/50000000:ℚ)),
  (4,(33946432943/100000000:ℚ)),
  (4,(5257821793/10000000:ℚ)),
  (4,(81260705723/100000000:ℚ)),
  (4,(125455319213/100000000:ℚ)),
  (4,(193582017677/100000000:ℚ)),
  (4,(74656016669/25000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ)),
  (0,(150458515871/50000000:ℚ))],(150458515871/50000000:ℚ)⟩
theorem receipt : PrimeAlternative.SmoothSquares.Direct.finiteCheck prof 3 r adjusted (127456755666666666666666897347/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2135298798333333333333337200499/102830222222222222222222400000:ℚ) (658987/10000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact PrimeAlternative.SmoothSquares.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (127456755666666666666666897347/962490880000000000000001664000:ℚ) (125605811666666666666666894147/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2135298798333333333333337200499/102830222222222222222222400000:ℚ) (658987/10000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J104
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J13
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job13
abbrev fee : ℚ := (77487/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[13]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(30192207/100000000:ℚ)),
  (1,(22943037/20000000:ℚ)),
  (2,(65912157/25000000:ℚ)),
  (2,(64756073/12500000:ℚ)),
  (2,(954716753/100000000:ℚ)),
  (2,(338870953/20000000:ℚ)),
  (2,(2942362959/100000000:ℚ)),
  (2,(5043566317/100000000:ℚ)),
  (4,(808661209/10000000:ℚ)),
  (4,(6275808973/50000000:ℚ)),
  (4,(3885843911/20000000:ℚ)),
  (4,(7506933837/25000000:ℚ)),
  (4,(46866930151/100000000:ℚ)),
  (4,(2908353361/4000000:ℚ)),
  (4,(112464039611/100000000:ℚ)),
  (4,(173699026289/100000000:ℚ)),
  (4,(67019435493/25000000:ℚ)),
  (4,(1615564358/390625:ℚ)),
  (4,(31897586261/5000000:ℚ)),
  (4,(245986620997/25000000:ℚ)),
  (4,(1517522648183/100000000:ℚ)),
  (4,(2340393624203/100000000:ℚ)),
  (4,(1804710922023/50000000:ℚ)),
  (4,(2783260706109/50000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ)),
  (0,(1279770151813/20000000:ℚ))],(1279770151813/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) (306/1:ℚ) (325/1:ℚ) (297465065000000000000000512771/8569185185185185185185200000:ℚ) (2242813/20000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (720261994333333333333334579719/1924981760000000000000003328000:ℚ) (17497945000000000000000030163/80207573333333333333333472000:ℚ) (306/1:ℚ) (325/1:ℚ) (297465065000000000000000512771/8569185185185185185185200000:ℚ) (2242813/20000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J13
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J14
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job14
abbrev fee : ℚ := (8523/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[14]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(29348093/100000000:ℚ)),
  (1,(4460319/4000000:ℚ)),
  (2,(128138767/50000000:ℚ)),
  (2,(503564971/100000000:ℚ)),
  (2,(232006191/25000000:ℚ)),
  (2,(823491981/50000000:ℚ)),
  (2,(2860100319/100000000:ℚ)),
  (2,(306409887/6250000:ℚ)),
  (4,(245641451/3125000:ℚ)),
  (4,(12200699567/100000000:ℚ)),
  (4,(18886017057/100000000:ℚ)),
  (4,(29188219339/100000000:ℚ)),
  (4,(4557033613/10000000:ℚ)),
  (4,(70707760433/100000000:ℚ)),
  (4,(109376842411/100000000:ℚ)),
  (4,(168937053831/100000000:ℚ)),
  (4,(260733110633/100000000:ℚ)),
  (4,(201128496119/50000000:ℚ)),
  (4,(155120490439/25000000:ℚ)),
  (4,(957004120357/100000000:ℚ)),
  (4,(1475971607911/100000000:ℚ)),
  (4,(569078244639/25000000:ℚ)),
  (4,(70211916773/2000000:ℚ)),
  (4,(1353527692231/25000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ)),
  (0,(6322987946031/100000000:ℚ))],(6322987946031/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3614434288333333333333339562377/102830222222222222222222400000:ℚ) (11144157/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (358811776333333333333333954297/962490880000000000000001664000:ℚ) (212613781666666666666667033081/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3614434288333333333333339562377/102830222222222222222222400000:ℚ) (11144157/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J14
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J15
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job15
abbrev fee : ℚ := (79949/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[15]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(14292269/50000000:ℚ)),
  (1,(27151713/25000000:ℚ)),
  (2,(49921983/20000000:ℚ)),
  (2,(490463629/100000000:ℚ)),
  (2,(451940087/50000000:ℚ)),
  (2,(5012919/312500:ℚ)),
  (2,(1392844283/50000000:ℚ)),
  (2,(4775007441/100000000:ℚ)),
  (4,(7656017681/100000000:ℚ)),
  (4,(11883271739/100000000:ℚ)),
  (4,(18394656103/100000000:ℚ)),
  (4,(28428824107/100000000:ℚ)),
  (4,(4439824691/10000000:ℚ)),
  (4,(34449712811/50000000:ℚ)),
  (4,(13323431121/12500000:ℚ)),
  (4,(41158697327/25000000:ℚ)),
  (4,(254097778781/100000000:ℚ)),
  (4,(3920236549/1000000:ℚ)),
  (4,(151174950043/25000000:ℚ)),
  (4,(14572883551/1562500:ℚ)),
  (4,(1438434737091/100000000:ℚ)),
  (4,(110921155963/5000000:ℚ)),
  (4,(855329350243/25000000:ℚ)),
  (4,(5276424541893/100000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ)),
  (0,(1571326932363/25000000:ℚ))],(1571326932363/25000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) (306/1:ℚ) (325/1:ℚ) (1829643898333333333333336485751/51415111111111111111111200000:ℚ) (3917283/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) (8278931666666666666666680931/37018880000000000000000064000:ℚ) (306/1:ℚ) (325/1:ℚ) (1829643898333333333333336485751/51415111111111111111111200000:ℚ) (3917283/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J15
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J16
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job16
abbrev fee : ℚ := (15141/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[16]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(563789/2000000:ℚ)),
  (1,(21421143/20000000:ℚ)),
  (2,(246159869/100000000:ℚ)),
  (2,(483684563/100000000:ℚ)),
  (2,(891386967/100000000:ℚ)),
  (2,(790981069/50000000:ℚ)),
  (2,(42924773/1562500:ℚ)),
  (2,(1177252119/25000000:ℚ)),
  (4,(755019811/10000000:ℚ)),
  (4,(2343804823/20000000:ℚ)),
  (4,(3628081949/20000000:ℚ)),
  (4,(3504485997/12500000:ℚ)),
  (4,(43791314883/100000000:ℚ)),
  (4,(67962682351/100000000:ℚ)),
  (4,(52571116717/50000000:ℚ)),
  (4,(162405530507/100000000:ℚ)),
  (4,(50131891759/20000000:ℚ)),
  (4,(386720783871/100000000:ℚ)),
  (4,(596521457103/100000000:ℚ)),
  (4,(920051665399/100000000:ℚ)),
  (4,(1418982896431/100000000:ℚ)),
  (4,(1094212094627/50000000:ℚ)),
  (4,(27000421251/800000:ℚ)),
  (4,(5205074497971/100000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ)),
  (0,(3123897161143/50000000:ℚ))],(3123897161143/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7363429101666666666666679352129/205660444444444444444444800000:ℚ) (1952649/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (238328370333333333333333745823/641660586666666666666667776000:ℚ) (433142888333333333333334079537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7363429101666666666666679352129/205660444444444444444444800000:ℚ) (1952649/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J16
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J17
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job17
abbrev fee : ℚ := (2899/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[17]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5560361/20000000:ℚ)),
  (1,(5281643/5000000:ℚ)),
  (2,(242774823/100000000:ℚ)),
  (2,(238516609/50000000:ℚ)),
  (2,(439564569/50000000:ℚ)),
  (2,(62408317/4000000:ℚ)),
  (2,(1354703897/50000000:ℚ)),
  (2,(4644252963/100000000:ℚ)),
  (4,(1861593057/25000000:ℚ)),
  (4,(11557870991/100000000:ℚ)),
  (4,(3578190701/20000000:ℚ)),
  (4,(27650354943/100000000:ℚ)),
  (4,(21597899997/50000000:ℚ)),
  (4,(67043546713/100000000:ℚ)),
  (4,(103724172581/100000000:ℚ)),
  (4,(160218149951/100000000:ℚ)),
  (4,(24728572389/10000000:ℚ)),
  (4,(190758758327/50000000:ℚ)),
  (4,(588496724111/100000000:ℚ)),
  (4,(453837841329/50000000:ℚ)),
  (4,(349974101041/25000000:ℚ)),
  (4,(431797740699/20000000:ℚ)),
  (4,(3329656861597/100000000:ℚ)),
  (4,(2567532278933/50000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ)),
  (0,(6210447237499/100000000:ℚ))],(6210447237499/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (306/1:ℚ) (325/1:ℚ) (1234713768333333333333335460209/34276740740740740740740800000:ℚ) (1946711/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (72630221666666666666666791777/320830293333333333333333888000:ℚ) (306/1:ℚ) (325/1:ℚ) (1234713768333333333333335460209/34276740740740740740740800000:ℚ) (1946711/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J17
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J18
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job18
abbrev fee : ℚ := (14037/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[18]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(13710711/50000000:ℚ)),
  (1,(26046899/25000000:ℚ)),
  (2,(59863297/25000000:ℚ)),
  (2,(117626617/25000000:ℚ)),
  (2,(3387113/390625:ℚ)),
  (2,(769430611/50000000:ℚ)),
  (2,(334042223/12500000:ℚ)),
  (2,(2290355239/50000000:ℚ)),
  (4,(7344491259/100000000:ℚ)),
  (4,(11399736659/100000000:ℚ)),
  (4,(17646170189/100000000:ℚ)),
  (4,(6818010971/25000000:ℚ)),
  (4,(42611422911/100000000:ℚ)),
  (4,(66141587921/100000000:ℚ)),
  (4,(51166301023/50000000:ℚ)),
  (4,(158071623049/100000000:ℚ)),
  (4,(121987496967/50000000:ℚ)),
  (4,(7528228327/2000000:ℚ)),
  (4,(72577730373/12500000:ℚ)),
  (4,(447765401543/50000000:ℚ)),
  (4,(276233264341/20000000:ℚ)),
  (4,(2130102876801/100000000:ℚ)),
  (4,(3285108756977/100000000:ℚ)),
  (4,(50663619347/1000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ)),
  (0,(6173265988761/100000000:ℚ))],(6173265988761/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7453136118333333333333346170379/205660444444444444444444800000:ℚ) (7763309/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (6849487205128205128205140061/18509440000000000000000032000:ℚ) (438419771666666666666667421787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7453136118333333333333346170379/205660444444444444444444800000:ℚ) (7763309/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J18
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J19
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job19
abbrev fee : ℚ := (34387/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[19]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(6762031/25000000:ℚ)),
  (1,(411077/400000:ℚ)),
  (2,(11809671/5000000:ℚ)),
  (2,(116025321/25000000:ℚ)),
  (2,(53456047/6250000:ℚ)),
  (2,(1517912117/100000000:ℚ)),
  (2,(263595823/10000000:ℚ)),
  (2,(4518351517/100000000:ℚ)),
  (4,(1448901579/20000000:ℚ)),
  (4,(11244547691/100000000:ℚ)),
  (4,(17405946137/100000000:ℚ)),
  (4,(13450389569/50000000:ℚ)),
  (4,(5254739091/12500000:ℚ)),
  (4,(65256388181/100000000:ℚ)),
  (4,(100966877503/100000000:ℚ)),
  (4,(31192991223/20000000:ℚ)),
  (4,(240725736451/100000000:ℚ)),
  (4,(9285002989/2500000:ℚ)),
  (4,(572893168863/100000000:ℚ)),
  (4,(883611405541/100000000:ℚ)),
  (4,(136278398007/10000000:ℚ)),
  (4,(2101753339767/100000000:ℚ)),
  (4,(3241387724079/100000000:ℚ)),
  (4,(4998934830497/100000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ)),
  (0,(1227250018089/20000000:ℚ))],(1227250018089/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) (306/1:ℚ) (325/1:ℚ) (468624351666666666666667473719/12853777777777777777777800000:ℚ) (3869993/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (474018299000000000000000820521/1283321173333333333333335552000:ℚ) (27566138333333333333333380807/120311360000000000000000208000:ℚ) (306/1:ℚ) (325/1:ℚ) (468624351666666666666667473719/12853777777777777777777800000:ℚ) (3869993/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J19
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J20
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job20
abbrev fee : ℚ := (2131/312500000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[20]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(26681739/100000000:ℚ)),
  (1,(101377173/100000000:ℚ)),
  (2,(29124253/12500000:ℚ)),
  (2,(228907363/50000000:ℚ)),
  (2,(843711193/100000000:ℚ)),
  (2,(748675497/50000000:ℚ)),
  (2,(1300126217/50000000:ℚ)),
  (2,(4457147461/100000000:ℚ)),
  (4,(5717101/80000:ℚ)),
  (4,(346632277/3125000:ℚ)),
  (4,(2146271387/12500000:ℚ)),
  (4,(3317048789/12500000:ℚ)),
  (4,(5184375833/12500000:ℚ)),
  (4,(32193771113/50000000:ℚ)),
  (4,(12453296743/12500000:ℚ)),
  (4,(153897185257/100000000:ℚ)),
  (4,(118768232459/50000000:ℚ)),
  (4,(45810166719/12500000:ℚ)),
  (4,(28265358309/5000000:ℚ)),
  (4,(871912037431/100000000:ℚ)),
  (4,(336185242553/25000000:ℚ)),
  (4,(518481780969/25000000:ℚ)),
  (4,(3198473762711/100000000:ℚ)),
  (4,(4932752400743/100000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ)),
  (0,(3049699528813/50000000:ℚ))],(3049699528813/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2514281045000000000000004329543/68553481481481481481481600000:ℚ) (7716873/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (709708227666666666666667895219/1924981760000000000000003328000:ℚ) (147898885000000000000000254679/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2514281045000000000000004329543/68553481481481481481481600000:ℚ) (7716873/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J20
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J21
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job21
abbrev fee : ℚ := (34201/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[21]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(13161051/50000000:ℚ)),
  (1,(25002683/25000000:ℚ)),
  (2,(57463387/25000000:ℚ)),
  (2,(451643941/100000000:ℚ)),
  (2,(416169497/50000000:ℚ)),
  (2,(1477168527/100000000:ℚ)),
  (2,(1282602099/50000000:ℚ)),
  (2,(2198535271/50000000:ℚ)),
  (4,(3525025901/50000000:ℚ)),
  (4,(437708923/4000000:ℚ)),
  (4,(16938738103/100000000:ℚ)),
  (4,(26178712091/100000000:ℚ)),
  (4,(40922449769/100000000:ℚ)),
  (4,(7941832109/12500000:ℚ)),
  (4,(98310484997/100000000:ℚ)),
  (4,(151867375319/100000000:ℚ)),
  (4,(117202868563/50000000:ℚ)),
  (4,(72330566947/20000000:ℚ)),
  (4,(557860404763/100000000:ℚ)),
  (4,(860427408711/100000000:ℚ)),
  (4,(331757283441/25000000:ℚ)),
  (4,(1023305823601/50000000:ℚ)),
  (4,(3156347468893/100000000:ℚ)),
  (4,(2433892360207/50000000:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ)),
  (0,(18945976269/312500:ℚ))],(18945976269/312500:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3793848321666666666666673198877/102830222222222222222222400000:ℚ) (3846983/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1416778013666666666666669119313/3849963520000000000000006656000:ℚ) (223167548333333333333333717581/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3793848321666666666666673198877/102830222222222222222222400000:ℚ) (3846983/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J21
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J22
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job22
abbrev fee : ℚ := (69377/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[22]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25969051/100000000:ℚ)),
  (1,(19733863/20000000:ℚ)),
  (2,(45354117/20000000:ℚ)),
  (2,(222793081/50000000:ℚ)),
  (2,(410587527/50000000:ℚ)),
  (2,(728677831/50000000:ℚ)),
  (2,(632699451/25000000:ℚ)),
  (2,(4338093817/100000000:ℚ)),
  (4,(869436419/12500000:ℚ)),
  (4,(1349493909/12500000:ℚ)),
  (4,(8355771681/50000000:ℚ)),
  (4,(25827584063/100000000:ℚ)),
  (4,(40379994649/100000000:ℚ)),
  (4,(62697350587/100000000:ℚ)),
  (4,(48509311129/50000000:ℚ)),
  (4,(149874618859/100000000:ℚ)),
  (4,(23133215361/10000000:ℚ)),
  (4,(356912464239/100000000:ℚ)),
  (4,(110109911221/20000000:ℚ)),
  (4,(424576193059/50000000:ℚ)),
  (4,(327410138539/25000000:ℚ)),
  (4,(1009897350363/50000000:ℚ)),
  (4,(194686875859/6250000:ℚ)),
  (4,(4804002751401/100000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ)),
  (0,(3013094826143/50000000:ℚ))],(3013094826143/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7632550151666666666666679806879/205660444444444444444444800000:ℚ) (3835631/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (39281654777777777777777845783/106943431111111111111111296000:ℚ) (448973538333333333333334106287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7632550151666666666666679806879/205660444444444444444444800000:ℚ) (3835631/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J22
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J23
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job23
abbrev fee : ℚ := (711/100000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[23]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25622429/100000000:ℚ)),
  (1,(97352327/100000000:ℚ)),
  (2,(111871883/50000000:ℚ)),
  (2,(439638703/100000000:ℚ)),
  (2,(32408577/4000000:ℚ)),
  (2,(5616811/390625:ℚ)),
  (2,(499403599/20000000:ℚ)),
  (2,(856038227/20000000:ℚ)),
  (4,(6862652973/100000000:ℚ)),
  (4,(10651852377/100000000:ℚ)),
  (4,(2061060767/12500000:ℚ)),
  (4,(12741425269/50000000:ℚ)),
  (4,(9961850301/25000000:ℚ)),
  (4,(61875253081/100000000:ℚ)),
  (4,(95750214663/100000000:ℚ)),
  (4,(147918035177/100000000:ℚ)),
  (4,(14269647259/6250000:ℚ)),
  (4,(44032265949/12500000:ℚ)),
  (4,(543371389781/100000000:ℚ)),
  (4,(838081987657/100000000:ℚ)),
  (4,(1292567548099/100000000:ℚ)),
  (4,(498366108799/25000000:ℚ)),
  (4,(3074383123217/100000000:ℚ)),
  (4,(189655132451/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ)),
  (0,(239593212537/4000000:ℚ))],(239593212537/4000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (306/1:ℚ) (325/1:ℚ) (213261212777777777777778144889/5712790123456790123456800000:ℚ) (3824379/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1411501130333333333333335777063/3849963520000000000000006656000:ℚ) (12544777222222222222222243817/53471715555555555555555648000:ℚ) (306/1:ℚ) (325/1:ℚ) (213261212777777777777778144889/5712790123456790123456800000:ℚ) (3824379/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J23
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J24
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job24
abbrev fee : ℚ := (100527/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (719238896333333333333334578569/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[24]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25771033/100000000:ℚ)),
  (1,(24479237/25000000:ℚ)),
  (2,(225041429/100000000:ℚ)),
  (2,(110547127/25000000:ℚ)),
  (2,(407456743/50000000:ℚ)),
  (2,(1446243133/100000000:ℚ)),
  (2,(313937517/12500000:ℚ)),
  (2,(4305015277/100000000:ℚ)),
  (4,(690245481/10000000:ℚ)),
  (4,(2142726143/20000000:ℚ)),
  (4,(1036507227/6250000:ℚ)),
  (4,(6407661329/25000000:ℚ)),
  (4,(40084960007/100000000:ℚ)),
  (4,(15562260779/25000000:ℚ)),
  (4,(48166201301/50000000:ℚ)),
  (4,(7441015311/5000000:ℚ)),
  (4,(5742731309/2500000:ℚ)),
  (4,(70882395303/20000000:ℚ)),
  (4,(109339020593/20000000:ℚ)),
  (4,(843209414871/100000000:ℚ)),
  (4,(650238162683/50000000:ℚ)),
  (4,(2005662365149/100000000:ℚ)),
  (4,(61863912369/2000000:ℚ)),
  (4,(4770391696889/100000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ)),
  (0,(1273870811107/20000000:ℚ))],(1273870811107/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (719238896333333333333334578569/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7722257168333333333333346625129/205660444444444444444444800000:ℚ) (7626451/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (719238896333333333333334578569/1924981760000000000000003328000:ℚ) (454250421666666666666667448537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7722257168333333333333346625129/205660444444444444444444800000:ℚ) (7626451/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J24
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J25
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job25
abbrev fee : ℚ := (15847/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (478613117000000000000000828671/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[25]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(6357797/25000000:ℚ)),
  (1,(96625709/100000000:ℚ)),
  (2,(222073787/100000000:ℚ)),
  (2,(27272333/6250000:ℚ)),
  (2,(804167147/100000000:ℚ)),
  (2,(22299553/1562500:ℚ)),
  (2,(2478380753/100000000:ℚ)),
  (2,(2124122323/50000000:ℚ)),
  (4,(1362286301/20000000:ℚ)),
  (4,(2643087271/25000000:ℚ)),
  (4,(8182709689/50000000:ℚ)),
  (4,(12646325823/50000000:ℚ)),
  (4,(39562760837/100000000:ℚ)),
  (4,(2457719031/4000000:ℚ)),
  (4,(950887169/1000000:ℚ)),
  (4,(146901848909/100000000:ℚ)),
  (4,(45350050759/20000000:ℚ)),
  (4,(349848320171/100000000:ℚ)),
  (4,(269828392393/50000000:ℚ)),
  (4,(832354691733/100000000:ℚ)),
  (4,(10029187001/781250:ℚ)),
  (4,(1979845064877/100000000:ℚ)),
  (4,(1526689914249/50000000:ℚ)),
  (4,(4708987300633/100000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ)),
  (0,(3165734460929/50000000:ℚ))],(3165734460929/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (478613117000000000000000828671/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3883555338333333333333340017127/102830222222222222222222400000:ℚ) (7604339/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (478613117000000000000000828671/1283321173333333333333335552000:ℚ) (228444431666666666666667059831/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (3883555338333333333333340017127/102830222222222222222222400000:ℚ) (7604339/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J25
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J26
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job26
abbrev fee : ℚ := (78989/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (179150113666666666666666976861/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[26]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(25097427/100000000:ℚ)),
  (1,(95357583/100000000:ℚ)),
  (2,(54789817/25000000:ℚ)),
  (2,(430630531/100000000:ℚ)),
  (2,(793613177/100000000:ℚ)),
  (2,(1408441051/100000000:ℚ)),
  (2,(489170847/20000000:ℚ)),
  (2,(262030641/6250000:ℚ)),
  (4,(3361018797/50000000:ℚ)),
  (4,(10433596511/100000000:ℚ)),
  (4,(16150637969/100000000:ℚ)),
  (4,(12480354171/50000000:ℚ)),
  (4,(39049892609/100000000:ℚ)),
  (4,(60651298713/100000000:ℚ)),
  (4,(23466806011/25000000:ℚ)),
  (4,(29003523529/20000000:ℚ)),
  (4,(223844039011/100000000:ℚ)),
  (4,(43170758443/12500000:ℚ)),
  (4,(5327440083/1000000:ℚ)),
  (4,(821693580353/100000000:ℚ)),
  (4,(633647068519/50000000:ℚ)),
  (4,(977244126783/50000000:ℚ)),
  (4,(1507137104803/50000000:ℚ)),
  (4,(2324339068937/50000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ)),
  (0,(1258750238981/20000000:ℚ))],(1258750238981/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (179150113666666666666666976861/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2603988061666666666666671147793/68553481481481481481481600000:ℚ) (3791209/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (179150113666666666666666976861/481245440000000000000000832000:ℚ) (153175768333333333333333596929/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2603988061666666666666671147793/68553481481481481481481600000:ℚ) (3791209/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J26
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J27
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job27
abbrev fee : ℚ := (79647/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1430562467666666666666669143763/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[27]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(24769607/100000000:ℚ)),
  (1,(18822407/20000000:ℚ)),
  (2,(216296639/100000000:ℚ)),
  (2,(425005691/100000000:ℚ)),
  (2,(156649421/20000000:ℚ)),
  (2,(1390044179/100000000:ℚ)),
  (2,(301738351/12500000:ℚ)),
  (2,(4137728499/100000000:ℚ)),
  (4,(6634235221/100000000:ℚ)),
  (4,(2574328561/25000000:ℚ)),
  (4,(1992460057/12500000:ℚ)),
  (4,(24634674847/100000000:ℚ)),
  (4,(4818267319/12500000:ℚ)),
  (4,(7484209703/12500000:ℚ)),
  (4,(92667408461/100000000:ℚ)),
  (4,(17895852163/12500000:ℚ)),
  (4,(220989381759/100000000:ℚ)),
  (4,(170481663751/50000000:ℚ)),
  (4,(525953856983/100000000:ℚ)),
  (4,(811221582837/100000000:ℚ)),
  (4,(250228798279/20000000:ℚ)),
  (4,(964790616679/50000000:ℚ)),
  (4,(1487931131711/50000000:ℚ)),
  (4,(2294719382337/50000000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ)),
  (0,(195506262087/3125000:ℚ))],(195506262087/3125000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1430562467666666666666669143763/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (306/1:ℚ) (325/1:ℚ) (982102211666666666666668356563/25707555555555555555555600000:ℚ) (7560687/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1430562467666666666666669143763/3849963520000000000000006656000:ℚ) (57770718333333333333333432739/240622720000000000000000416000:ℚ) (306/1:ℚ) (325/1:ℚ) (982102211666666666666668356563/25707555555555555555555600000:ℚ) (7560687/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J27
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J28
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job28
abbrev fee : ℚ := (2537/62500000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (237987337666666666666667078773/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[28]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(24447593/100000000:ℚ)),
  (1,(46444271/50000000:ℚ)),
  (2,(213484699/100000000:ℚ)),
  (2,(209740227/50000000:ℚ)),
  (2,(773064593/100000000:ℚ)),
  (2,(1371973071/100000000:ℚ)),
  (2,(1191262547/50000000:ℚ)),
  (2,(4083936441/100000000:ℚ)),
  (4,(6547987619/100000000:ℚ)),
  (4,(10163445209/100000000:ℚ)),
  (4,(15732458497/100000000:ℚ)),
  (4,(24314414627/100000000:ℚ)),
  (4,(380512881/1000000:ℚ)),
  (4,(14777446943/25000000:ℚ)),
  (4,(91488769341/100000000:ℚ)),
  (4,(8834292221/6250000:ℚ)),
  (4,(21818509091/10000000:ℚ)),
  (4,(10519945721/3125000:ℚ)),
  (4,(519283497837/100000000:ℚ)),
  (4,(400467165051/50000000:ℚ)),
  (4,(247055752231/20000000:ℚ)),
  (4,(59534800399/3125000:ℚ)),
  (4,(2938127964087/100000000:ℚ)),
  (4,(226562223289/5000000:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ)),
  (0,(97169000161/1562500:ℚ))],(97169000161/1562500:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (237987337666666666666667078773/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (306/1:ℚ) (325/1:ℚ) (7901671201666666666666680261629/205660444444444444444444800000:ℚ) (7539141/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (237987337666666666666667078773/641660586666666666666667776000:ℚ) (35754168333333333333333394849/148075520000000000000000256000:ℚ) (306/1:ℚ) (325/1:ℚ) (7901671201666666666666680261629/205660444444444444444444800000:ℚ) (7539141/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J28
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J29
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job29
abbrev fee : ℚ := (417933/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (109637352641025641025641215501/296151040000000000000000512000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[29]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(3861/16000:ℚ)),
  (1,(91686599/100000000:ℚ)),
  (2,(105361143/50000000:ℚ)),
  (2,(414052531/100000000:ℚ)),
  (2,(763061421/100000000:ℚ)),
  (2,(338555061/25000000:ℚ)),
  (2,(470339219/20000000:ℚ)),
  (2,(1007772951/25000000:ℚ)),
  (4,(1292651813/20000000:ℚ)),
  (4,(10031933963/100000000:ℚ)),
  (4,(3105777253/20000000:ℚ)),
  (4,(4799959007/20000000:ℚ)),
  (4,(2347821043/6250000:ℚ)),
  (4,(58359313673/100000000:ℚ)),
  (4,(4516541007/5000000:ℚ)),
  (4,(545165789/390625:ℚ)),
  (4,(107715004629/50000000:ℚ)),
  (4,(332389089599/100000000:ℚ)),
  (4,(102546035709/20000000:ℚ)),
  (4,(395413788749/50000000:ℚ)),
  (4,(1219691900171/100000000:ℚ)),
  (4,(940537648129/50000000:ℚ)),
  (4,(58021114843/2000000:ℚ)),
  (4,(4474071229817/100000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ)),
  (0,(3090798789489/50000000:ℚ))],(3090798789489/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (109637352641025641025641215501/296151040000000000000000512000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) (306/1:ℚ) (325/1:ℚ) (1324420785000000000000002278459/34276740740740740740740800000:ℚ) (7517779/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (109637352641025641025641215501/296151040000000000000000512000:ℚ) (77907105000000000000000134027/320830293333333333333333888000:ℚ) (306/1:ℚ) (325/1:ℚ) (1324420785000000000000002278459/34276740740740740740740800000:ℚ) (7517779/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J29
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J30
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job30
abbrev fee : ℚ := (434257/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (355661785666666666666667282597/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[30]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(23820449/100000000:ℚ)),
  (1,(5656607/6250000:ℚ)),
  (2,(104004133/50000000:ℚ)),
  (2,(408719699/100000000:ℚ)),
  (2,(188308373/25000000:ℚ)),
  (2,(167097303/12500000:ℚ)),
  (2,(2321407181/100000000:ℚ)),
  (2,(3979172939/100000000:ℚ)),
  (4,(6380014849/100000000:ℚ)),
  (4,(2475681657/25000000:ℚ)),
  (4,(15328880363/100000000:ℚ)),
  (4,(1480667949/6250000:ℚ)),
  (4,(18543742771/50000000:ℚ)),
  (4,(7202743597/12500000:ℚ)),
  (4,(22298272023/25000000:ℚ)),
  (4,(27561477509/20000000:ℚ)),
  (4,(53180753093/25000000:ℚ)),
  (4,(82053518243/25000000:ℚ)),
  (4,(63286403093/12500000:ℚ)),
  (4,(48806075037/6250000:ℚ)),
  (4,(1204377047697/100000000:ℚ)),
  (4,(1857456474217/100000000:ℚ)),
  (4,(22917043753/800000:ℚ)),
  (4,(4417895725471/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ)),
  (0,(6144544607021/100000000:ℚ))],(6144544607021/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (355661785666666666666667282597/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7991378218333333333333347079879/205660444444444444444444800000:ℚ) (7496597/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (355661785666666666666667282597/962490880000000000000001664000:ℚ) (470081071666666666666667475287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (7991378218333333333333347079879/205660444444444444444444800000:ℚ) (7496597/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J30
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J31
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job31
abbrev fee : ℚ := (454927/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (157778744555555555555555828807/427773724444444444444445184000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[31]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(2939383/12500000:ℚ)),
  (1,(89345403/100000000:ℚ)),
  (2,(205341541/100000000:ℚ)),
  (2,(100869949/25000000:ℚ)),
  (2,(92947103/12500000:ℚ)),
  (2,(1319640543/100000000:ℚ)),
  (2,(1145823039/50000000:ℚ)),
  (2,(3928158807/100000000:ℚ)),
  (4,(6298221239/100000000:ℚ)),
  (4,(305492839/3125000:ℚ)),
  (4,(15132359743/100000000:ℚ)),
  (4,(4677393163/20000000:ℚ)),
  (4,(36618141487/100000000:ℚ)),
  (4,(28448697583/50000000:ℚ)),
  (4,(88075113749/100000000:ℚ)),
  (4,(34020700913/25000000:ℚ)),
  (4,(52515751873/25000000:ℚ)),
  (4,(81027881981/25000000:ℚ)),
  (4,(249982018699/50000000:ℚ)),
  (4,(771139191123/100000000:ℚ)),
  (4,(23786560443/2000000:ℚ)),
  (4,(1834247613341/100000000:ℚ)),
  (4,(1414418721323/50000000:ℚ)),
  (4,(4362695278589/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ)),
  (0,(6107656609349/100000000:ℚ))],(6107656609349/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (157778744555555555555555828807/427773724444444444444445184000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) (306/1:ℚ) (325/1:ℚ) (2009057931666666666666670122251/51415111111111111111111200000:ℚ) (3737797/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (157778744555555555555555828807/427773724444444444444445184000:ℚ) (118179878333333333333333536603/481245440000000000000000832000:ℚ) (306/1:ℚ) (325/1:ℚ) (2009057931666666666666670122251/51415111111111111111111200000:ℚ) (3737797/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J31
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J32
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job32
abbrev fee : ℚ := (120007/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (708685129666666666666667894069/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[32]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(23214973/100000000:ℚ)),
  (1,(44102603/50000000:ℚ)),
  (2,(202721041/100000000:ℚ)),
  (2,(398330721/100000000:ℚ)),
  (2,(146817509/20000000:ℚ)),
  (2,(325699933/25000000:ℚ)),
  (2,(1131200429/50000000:ℚ)),
  (2,(1939014479/50000000:ℚ)),
  (4,(3108922723/50000000:ℚ)),
  (4,(965101573/10000000:ℚ)),
  (4,(14939245629/100000000:ℚ)),
  (4,(1154425459/5000000:ℚ)),
  (4,(36156916761/100000000:ℚ)),
  (4,(7023170409/12500000:ℚ)),
  (4,(21744112633/25000000:ℚ)),
  (4,(134388001587/100000000:ℚ)),
  (4,(51862233117/25000000:ℚ)),
  (4,(320079816399/100000000:ℚ)),
  (4,(493746090277/100000000:ℚ)),
  (4,(95193706639/12500000:ℚ)),
  (4,(1174538815109/100000000:ℚ)),
  (4,(1811439447377/100000000:ℚ)),
  (4,(1396831186099/50000000:ℚ)),
  (4,(269277990637/6250000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ)),
  (0,(3035466550791/50000000:ℚ))],(3035466550791/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (708685129666666666666667894069/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) (306/1:ℚ) (325/1:ℚ) (897898359444444444444445988681/22851160493827160493827200000:ℚ) (7454767/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (708685129666666666666667894069/1924981760000000000000003328000:ℚ) (52817550555555555555555646393/213886862222222222222222592000:ℚ) (306/1:ℚ) (325/1:ℚ) (897898359444444444444445988681/22851160493827160493827200000:ℚ) (7454767/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J32
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J33
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job33
abbrev fee : ℚ := (254847/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[33]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(2865007/12500000:ℚ)),
  (1,(87084671/100000000:ℚ)),
  (2,(200145727/100000000:ℚ)),
  (2,(196635217/50000000:ℚ)),
  (2,(724761893/100000000:ℚ)),
  (2,(40195291/3125000:ℚ)),
  (2,(2233659921/100000000:ℚ)),
  (2,(3828763513/100000000:ℚ)),
  (4,(1534713899/25000000:ℚ)),
  (4,(9528411801/100000000:ℚ)),
  (4,(14749461439/100000000:ℚ)),
  (4,(569879973/2500000:ℚ)),
  (4,(35703628831/100000000:ℚ)),
  (4,(55485571591/100000000:ℚ)),
  (4,(5368541519/6250000:ℚ)),
  (4,(132722311819/100000000:ℚ)),
  (4,(40975950949/20000000:ℚ)),
  (4,(316117345977/100000000:ℚ)),
  (4,(243817463767/50000000:ℚ)),
  (4,(188031199781/25000000:ℚ)),
  (4,(1160003585553/100000000:ℚ)),
  (4,(22362787103/1250000:ℚ)),
  (4,(344886420677/12500000:ℚ)),
  (4,(1063783003829/25000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ)),
  (0,(6034373600041/100000000:ℚ))],(6034373600041/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4062969371666666666666673653627/102830222222222222222222400000:ℚ) (7434113/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) (238998198333333333333333744331/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4062969371666666666666673653627/102830222222222222222222400000:ℚ) (7434113/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J33
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J34
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job34
abbrev fee : ℚ := (108821/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (7354653000000000000000012739/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[34]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(11315099/50000000:ℚ)),
  (1,(85983357/100000000:ℚ)),
  (2,(197614589/100000000:ℚ)),
  (2,(388296949/100000000:ℚ)),
  (2,(44724763/6250000:ℚ)),
  (2,(1269982789/100000000:ℚ)),
  (2,(275676499/12500000:ℚ)),
  (2,(3780343143/100000000:ℚ)),
  (4,(6061220699/100000000:ℚ)),
  (4,(9407910959/100000000:ℚ)),
  (4,(14562932713/100000000:ℚ)),
  (4,(22506919959/100000000:ℚ)),
  (4,(137726954/390625:ℚ)),
  (4,(54797746421/100000000:ℚ)),
  (4,(530220831/625000:ℚ)),
  (4,(131085083371/100000000:ℚ)),
  (4,(101177235189/50000000:ℚ)),
  (4,(78055642091/25000000:ℚ)),
  (4,(3853025291/800000:ℚ)),
  (4,(371430473339/50000000:ℚ)),
  (4,(1145716654317/100000000:ℚ)),
  (4,(1766989417459/100000000:ℚ)),
  (4,(2725110914889/100000000:ℚ)),
  (4,(4202726942691/100000000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ)),
  (0,(23991910487/400000:ℚ))],(23991910487/400000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (7354653000000000000000012739/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8170792251666666666666680716379/205660444444444444444444800000:ℚ) (741363/10000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (7354653000000000000000012739/20051893333333333333333368000:ℚ) (480634838333333333333334159787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8170792251666666666666680716379/205660444444444444444444800000:ℚ) (741363/10000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J34
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J35
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job35
abbrev fee : ℚ := (145873/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[35]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(11172643/50000000:ℚ)),
  (1,(21225209/25000000:ℚ)),
  (2,(195126643/100000000:ℚ)),
  (2,(191704167/50000000:ℚ)),
  (2,(706586933/100000000:ℚ)),
  (2,(25079877/2000000:ℚ)),
  (2,(435529221/20000000:ℚ)),
  (2,(3732749051/100000000:ℚ)),
  (4,(2992455309/50000000:ℚ)),
  (4,(9289466427/100000000:ℚ)),
  (4,(7189793521/50000000:ℚ)),
  (4,(22223560389/100000000:ℚ)),
  (4,(8705039589/25000000:ℚ)),
  (4,(54121621603/100000000:ℚ)),
  (4,(3351681841/4000000:ℚ)),
  (4,(129475683209/100000000:ℚ)),
  (4,(199872103093/100000000:ℚ)),
  (4,(15419698897/5000000:ℚ)),
  (4,(95144693963/20000000:ℚ)),
  (4,(22929828587/3125000:ℚ)),
  (4,(1131672498759/100000000:ℚ)),
  (4,(872665138979/50000000:ℚ)),
  (4,(2691707885491/100000000:ℚ)),
  (4,(4151212375183/100000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ)),
  (0,(2980872342217/50000000:ℚ))],(2980872342217/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) (306/1:ℚ) (325/1:ℚ) (42789821666666666666666740237/1071148148148148148148150000:ℚ) (1848329/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) (2517048333333333333333337661/10025946666666666666666684000:ℚ) (306/1:ℚ) (325/1:ℚ) (42789821666666666666666740237/1071148148148148148148150000:ℚ) (1848329/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J35
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J36
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job36
abbrev fee : ℚ := (78517/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (703408246333333333333334551819/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[36]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(5516303/25000000:ℚ)),
  (1,(83836693/100000000:ℚ)),
  (2,(24085117/12500000:ℚ)),
  (2,(378602713/100000000:ℚ)),
  (2,(697730607/100000000:ℚ)),
  (2,(1238276353/100000000:ℚ)),
  (2,(430070319/20000000:ℚ)),
  (2,(1842981479/50000000:ℚ)),
  (4,(2954948021/50000000:ℚ)),
  (4,(9173032711/100000000:ℚ)),
  (4,(14199354003/100000000:ℚ)),
  (4,(10972505687/50000000:ℚ)),
  (4,(34389635377/100000000:ℚ)),
  (4,(13364234569/25000000:ℚ)),
  (4,(82766404281/100000000:ℚ)),
  (4,(2557869913/2000000:ℚ)),
  (4,(197431703381/100000000:ℚ)),
  (4,(304630110359/100000000:ℚ)),
  (4,(18796743781/4000000:ℚ)),
  (4,(724802020621/100000000:ℚ)),
  (4,(558932873819/50000000:ℚ)),
  (4,(1724037266149/100000000:ℚ)),
  (4,(332358687773/12500000:ℚ)),
  (4,(1025142152747/25000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ)),
  (0,(2962837153261/50000000:ℚ))],(2962837153261/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (703408246333333333333334551819/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8260499268333333333333347534629/205660444444444444444444800000:ℚ) (460823/6250000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (703408246333333333333334551819/1924981760000000000000003328000:ℚ) (485911721666666666666667502037/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8260499268333333333333347534629/205660444444444444444444800000:ℚ) (460823/6250000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J36
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J37
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job37
abbrev fee : ℚ := (3411660704281/50000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[37]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(21789867/100000000:ℚ)),
  (1,(20697631/25000000:ℚ)),
  (2,(23784567/12500000:ℚ)),
  (2,(186939129/50000000:ℚ)),
  (2,(86127983/12500000:ℚ)),
  (2,(1222824323/100000000:ℚ)),
  (2,(2123518089/100000000:ℚ)),
  (2,(90999177/2500000:ℚ)),
  (4,(291807423/5000000:ℚ)),
  (4,(2264641389/25000000:ℚ)),
  (4,(2804433019/20000000:ℚ)),
  (4,(10835583521/50000000:ℚ)),
  (4,(33966368013/100000000:ℚ)),
  (4,(13200861159/25000000:ℚ)),
  (4,(40879009697/50000000:ℚ)),
  (4,(126337921801/100000000:ℚ)),
  (4,(195032347621/100000000:ℚ)),
  (4,(300929541207/100000000:ℚ)),
  (4,(116052834689/25000000:ℚ)),
  (4,(358000038171/50000000:ℚ)),
  (4,(1104291176177/100000000:ℚ)),
  (4,(68124092973/4000000:ℚ)),
  (4,(656645834571/25000000:ℚ)),
  (4,(4050776485541/100000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ)),
  (0,(1177953201429/20000000:ℚ))],(1177953201429/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4152676388333333333333340471877/102830222222222222222222400000:ℚ) (229787/3125000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (244275081666666666666667086581/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4152676388333333333333340471877/102830222222222222222222400000:ℚ) (229787/3125000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J37
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J38
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job38
abbrev fee : ℚ := (9356201304001/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (9469862225225225225225241631/26013267027027027027027072000:ℚ) (163729535000000000000000281429/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[38]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(430383/2000000:ℚ)),
  (1,(40880967/50000000:ℚ)),
  (2,(187912539/100000000:ℚ)),
  (2,(184616597/50000000:ℚ)),
  (2,(68046343/10000000:ℚ)),
  (2,(24152639/2000000:ℚ)),
  (2,(1048567747/50000000:ℚ)),
  (2,(1797372059/50000000:ℚ)),
  (4,(2881820067/50000000:ℚ)),
  (4,(894602191/10000000:ℚ)),
  (4,(13847953673/100000000:ℚ)),
  (4,(5350481099/25000000:ℚ)),
  (4,(33550197417/100000000:ℚ)),
  (4,(5216089571/10000000:ℚ)),
  (4,(40383256781/50000000:ℚ)),
  (4,(15601047377/12500000:ℚ)),
  (4,(6021035539/3125000:ℚ)),
  (4,(59458176941/20000000:ℚ)),
  (4,(458599565347/100000000:ℚ)),
  (4,(70734538599/10000000:ℚ)),
  (4,(1090943701317/100000000:ℚ)),
  (4,(1682517613339/100000000:ℚ)),
  (4,(2594837304173/100000000:ℚ)),
  (4,(4001817354101/100000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ)),
  (0,(2927009653067/50000000:ℚ))],(2927009653067/50000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (9469862225225225225225241631/26013267027027027027027072000:ℚ) (163729535000000000000000281429/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2783402095000000000000004784293/68553481481481481481481600000:ℚ) (7333363/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (9469862225225225225225241631/26013267027027027027027072000:ℚ) (163729535000000000000000281429/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2783402095000000000000004784293/68553481481481481481481600000:ℚ) (7333363/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J38
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J39
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job39
abbrev fee : ℚ := (22561939052831/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1369286063666666666666669039063/3849963520000000000000006656000:ℚ) (3336669234234234234234239969/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[39]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(20839241/100000000:ℚ)),
  (1,(39589311/50000000:ℚ)),
  (2,(11373459/6250000:ℚ)),
  (2,(89391769/25000000:ℚ)),
  (2,(658963829/100000000:ℚ)),
  (2,(584738091/50000000:ℚ)),
  (2,(2030875393/100000000:ℚ)),
  (2,(3481166283/100000000:ℚ)),
  (4,(2790767443/50000000:ℚ)),
  (4,(8663367633/100000000:ℚ)),
  (4,(13410420277/100000000:ℚ)),
  (4,(10362859657/50000000:ℚ)),
  (4,(32495835179/100000000:ℚ)),
  (4,(50525970319/100000000:ℚ)),
  (4,(39119134591/50000000:ℚ)),
  (4,(15113001893/12500000:ℚ)),
  (4,(18664771511/10000000:ℚ)),
  (4,(35999409391/12500000:ℚ)),
  (4,(88852271129/20000000:ℚ)),
  (4,(68523097771/10000000:ℚ)),
  (4,(52841859127/5000000:ℚ)),
  (4,(814958530649/50000000:ℚ)),
  (4,(2513715307799/100000000:ℚ)),
  (4,(3876709473363/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ)),
  (0,(5429914064577/100000000:ℚ))],(5429914064577/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1369286063666666666666669039063/3849963520000000000000006656000:ℚ) (3336669234234234234234239969/13006633513513513513513536000:ℚ) (306/1:ℚ) (325/1:ℚ) (56723376981981981981982079473/1389597597597597597597600000:ℚ) (73137/1000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1369286063666666666666669039063/3849963520000000000000006656000:ℚ) (3336669234234234234234239969/13006633513513513513513536000:ℚ) (306/1:ℚ) (325/1:ℚ) (56723376981981981981982079473/1389597597597597597597600000:ℚ) (73137/1000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J39
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J40
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job40
abbrev fee : ℚ := (12436365721687/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (8436096432098765432098780049/23765206913580246913580288000:ℚ) (496465488333333333333334186537/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[40]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(2572733/12500000:ℚ)),
  (1,(39100359/50000000:ℚ)),
  (2,(44931959/25000000:ℚ)),
  (2,(176575451/50000000:ℚ)),
  (2,(325412609/50000000:ℚ)),
  (2,(288758107/25000000:ℚ)),
  (2,(80231713/4000000:ℚ)),
  (2,(1719085863/50000000:ℚ)),
  (4,(5512599477/100000000:ℚ)),
  (4,(8556369683/100000000:ℚ)),
  (4,(13244793291/100000000:ℚ)),
  (4,(20469743859/100000000:ℚ)),
  (4,(8025031347/25000000:ℚ)),
  (4,(49914976267/100000000:ℚ)),
  (4,(77295427619/100000000:ℚ)),
  (4,(59724761461/50000000:ℚ)),
  (4,(184404248527/100000000:ℚ)),
  (4,(284535119953/100000000:ℚ)),
  (4,(219462434457/50000000:ℚ)),
  (4,(135400167491/20000000:ℚ)),
  (4,(208828890687/20000000:ℚ)),
  (4,(1610342106301/100000000:ℚ)),
  (4,(1241763265153/50000000:ℚ)),
  (4,(3830151959937/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ)),
  (0,(5396259588831/100000000:ℚ))],(5396259588831/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (8436096432098765432098780049/23765206913580246913580288000:ℚ) (496465488333333333333334186537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8439913301666666666666681171129/205660444444444444444444800000:ℚ) (1823549/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (8436096432098765432098780049/23765206913580246913580288000:ℚ) (496465488333333333333334186537/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8439913301666666666666681171129/205660444444444444444444800000:ℚ) (1823549/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J40
end
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J41
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job41
abbrev fee : ℚ := (6864300385129/250000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1364009180333333333333335696813/3849963520000000000000006656000:ℚ) (236991419753086419753086827/914046419753086419753088000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[41]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(20328749/100000000:ℚ)),
  (1,(77239011/100000000:ℚ)),
  (2,(44379389/25000000:ℚ)),
  (2,(348807877/100000000:ℚ)),
  (2,(80352677/12500000:ℚ)),
  (2,(570413961/50000000:ℚ)),
  (2,(198112573/10000000:ℚ)),
  (2,(3395889337/100000000:ℚ)),
  (4,(2722402963/50000000:ℚ)),
  (4,(66024563/781250:ℚ)),
  (4,(13081909777/100000000:ℚ)),
  (4,(20218008423/100000000:ℚ)),
  (4,(15855477301/50000000:ℚ)),
  (4,(49314066739/100000000:ℚ)),
  (4,(76368138519/100000000:ℚ)),
  (4,(118019015873/100000000:ℚ)),
  (4,(9109888607/5000000:ℚ)),
  (4,(281132011457/100000000:ℚ)),
  (4,(433676360191/100000000:ℚ)),
  (4,(334453188917/50000000:ℚ)),
  (4,(1031660972473/100000000:ℚ)),
  (4,(1591089856057/100000000:ℚ)),
  (4,(306729428947/12500000:ℚ)),
  (4,(473045246511/12500000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ)),
  (0,(536275995737/10000000:ℚ))],(536275995737/10000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1364009180333333333333335696813/3849963520000000000000006656000:ℚ) (236991419753086419753086827/914046419753086419753088000:ℚ) (306/1:ℚ) (325/1:ℚ) (471375933888888888888889698903/11425580246913580246913600000:ℚ) (3637423/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1364009180333333333333335696813/3849963520000000000000006656000:ℚ) (236991419753086419753086827/914046419753086419753088000:ℚ) (306/1:ℚ) (325/1:ℚ) (471375933888888888888889698903/11425580246913580246913600000:ℚ) (3637423/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J41
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J42
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job42
abbrev fee : ℚ := (3780578115669/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (170171342333333333333333628211/481245440000000000000000832000:ℚ) (501742371666666666666667528787/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[42]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(20079807/100000000:ℚ)),
  (1,(15258631/20000000:ℚ)),
  (2,(35068741/20000000:ℚ)),
  (2,(172268217/50000000:ℚ)),
  (2,(158737383/25000000:ℚ)),
  (2,(1126857533/100000000:ℚ)),
  (2,(1956865193/100000000:ℚ)),
  (2,(3354303841/100000000:ℚ)),
  (4,(5378129737/100000000:ℚ)),
  (4,(4173826379/50000000:ℚ)),
  (4,(12921710883/100000000:ℚ)),
  (4,(399408441/2000000:ℚ)),
  (4,(15664091273/50000000:ℚ)),
  (4,(24361512701/50000000:ℚ)),
  (4,(75456068249/100000000:ℚ)),
  (4,(7288248717/6250000:ℚ)),
  (4,(90013746219/50000000:ℚ)),
  (4,(138892362941/50000000:ℚ)),
  (4,(214256971089/50000000:ℚ)),
  (4,(660944688239/100000000:ℚ)),
  (4,(509691125441/50000000:ℚ)),
  (4,(1572153387931/100000000:ℚ)),
  (4,(303078916931/12500000:ℚ)),
  (4,(3739323044923/100000000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ)),
  (0,(66617683759/1250000:ℚ))],(66617683759/1250000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (170171342333333333333333628211/481245440000000000000000832000:ℚ) (501742371666666666666667528787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8529620318333333333333347989379/205660444444444444444444800000:ℚ) (7255651/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (170171342333333333333333628211/481245440000000000000000832000:ℚ) (501742371666666666666667528787/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8529620318333333333333347989379/205660444444444444444444800000:ℚ) (7255651/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J42
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J43
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job43
abbrev fee : ℚ := (1333826051441/40000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (452910765666666666666667451521/1283321173333333333333335552000:ℚ) (63047601666666666666666774989/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[43]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(19834947/100000000:ℚ)),
  (1,(75362811/100000000:ℚ)),
  (2,(173205507/100000000:ℚ)),
  (2,(85083761/25000000:ℚ)),
  (2,(2508827/400000:ℚ)),
  (2,(1113116263/100000000:ℚ)),
  (2,(1933002539/100000000:ℚ)),
  (2,(1656700181/50000000:ℚ)),
  (4,(5312547063/100000000:ℚ)),
  (4,(8245858749/100000000:ℚ)),
  (4,(797758707/6250000:ℚ)),
  (4,(19726896189/100000000:ℚ)),
  (4,(15475836327/50000000:ℚ)),
  (4,(24070820821/50000000:ℚ)),
  (4,(74558891999/100000000:ℚ)),
  (4,(28806978197/25000000:ℚ)),
  (4,(44473159221/25000000:ℚ)),
  (4,(274492071811/100000000:ℚ)),
  (4,(423435777463/100000000:ℚ)),
  (4,(653112934993/100000000:ℚ)),
  (4,(125912989817/12500000:ℚ)),
  (4,(388381490567/25000000:ℚ)),
  (4,(2395903847949/100000000:ℚ)),
  (4,(1847509574373/50000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ)),
  (0,(5296223350107/100000000:ℚ))],(5296223350107/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (452910765666666666666667451521/1283321173333333333333335552000:ℚ) (63047601666666666666666774989/240622720000000000000000416000:ℚ) (306/1:ℚ) (325/1:ℚ) (1071809228333333333333335174813/25707555555555555555555600000:ℚ) (3618303/50000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (452910765666666666666667451521/1283321173333333333333335552000:ℚ) (63047601666666666666666774989/240622720000000000000000416000:ℚ) (306/1:ℚ) (325/1:ℚ) (1071809228333333333333335174813/25707555555555555555555600000:ℚ) (3618303/50000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J43
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J44
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job44
abbrev fee : ℚ := (18414196374383/500000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (52157455974358974358974449363/148075520000000000000000256000:ℚ) (169006418333333333333333623679/641660586666666666666667776000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[44]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(4898521/25000000:ℚ)),
  (1,(1488953/2000000:ℚ)),
  (2,(171102203/100000000:ℚ)),
  (2,(16810111/5000000:ℚ)),
  (2,(77448791/12500000:ℚ)),
  (2,(68724953/6250000:ℚ)),
  (2,(1909529317/100000000:ℚ)),
  (2,(3273164419/100000000:ℚ)),
  (4,(5248034683/100000000:ℚ)),
  (4,(1629145199/20000000:ℚ)),
  (4,(12609139273/100000000:ℚ)),
  (4,(9743672307/50000000:ℚ)),
  (4,(611625839/2000000:ℚ)),
  (4,(47569710383/100000000:ℚ)),
  (4,(73676293499/100000000:ℚ)),
  (4,(28466582017/25000000:ℚ)),
  (4,(175792453257/100000000:ℚ)),
  (4,(271252889161/100000000:ℚ)),
  (4,(418440076953/100000000:ℚ)),
  (4,(80676044867/12500000:ℚ)),
  (4,(497710860113/50000000:ℚ)),
  (4,(1535201016639/100000000:ℚ)),
  (4,(473528569687/20000000:ℚ)),
  (4,(3651434675389/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ)),
  (0,(5263185437461/100000000:ℚ))],(5263185437461/100000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (52157455974358974358974449363/148075520000000000000000256000:ℚ) (169006418333333333333333623679/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2873109111666666666666671602543/68553481481481481481481600000:ℚ) (7217711/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (52157455974358974358974449363/148075520000000000000000256000:ℚ) (169006418333333333333333623679/641660586666666666666667776000:ℚ) (306/1:ℚ) (325/1:ℚ) (2873109111666666666666671602543/68553481481481481481481600000:ℚ) (7217711/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J44
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J45
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job45
abbrev fee : ℚ := (8131513815297/200000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1353455413666666666666669012313/3849963520000000000000006656000:ℚ) (254828848333333333333333771081/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[45]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(4839283/25000000:ℚ)),
  (1,(9193419/12500000:ℚ)),
  (2,(169033057/100000000:ℚ)),
  (2,(332136513/100000000:ℚ)),
  (2,(612097597/100000000:ℚ)),
  (2,(4345207/400000:ℚ)),
  (2,(1886437301/100000000:ℚ)),
  (2,(808395477/25000000:ℚ)),
  (4,(1036913997/20000000:ℚ)),
  (4,(8047219397/100000000:ℚ)),
  (4,(3114164109/25000000:ℚ)),
  (4,(19251683359/100000000:ℚ)),
  (4,(30216910939/100000000:ℚ)),
  (4,(9401406383/20000000:ℚ)),
  (4,(4550497797/6250000:ℚ)),
  (4,(28131687579/25000000:ℚ)),
  (4,(21715776127/12500000:ℚ)),
  (4,(268066048199/100000000:ℚ)),
  (4,(10338127459/2500000:ℚ)),
  (4,(318914136547/50000000:ℚ)),
  (4,(491865756037/50000000:ℚ)),
  (4,(151717216031/10000000:ℚ)),
  (4,(467967696209/20000000:ℚ)),
  (4,(902138606259/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ)),
  (0,(1307575123853/25000000:ℚ))],(1307575123853/25000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (1353455413666666666666669012313/3849963520000000000000006656000:ℚ) (254828848333333333333333771081/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4332090421666666666666674108377/102830222222222222222222400000:ℚ) (1799741/25000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (1353455413666666666666669012313/3849963520000000000000006656000:ℚ) (254828848333333333333333771081/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (4332090421666666666666674108377/102830222222222222222222400000:ℚ) (1799741/25000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J45
namespace PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J46
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job46
abbrev fee : ℚ := (5601301355923/125000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (112568081000000000000000195099/320830293333333333333333888000:ℚ) (512296138333333333333334213287/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[46]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(19124009/100000000:ℚ)),
  (1,(72661603/100000000:ℚ)),
  (2,(166997351/100000000:ℚ)),
  (2,(5127133/1562500:ℚ)),
  (2,(151181489/25000000:ℚ)),
  (2,(1073219153/100000000:ℚ)),
  (2,(1863718477/100000000:ℚ)),
  (2,(798659773/25000000:ℚ)),
  (4,(20008324/390625:ℚ)),
  (4,(7950304771/100000000:ℚ)),
  (4,(2461327577/20000000:ℚ)),
  (4,(19019830641/100000000:ℚ)),
  (4,(5971680699/20000000:ℚ)),
  (4,(1858136469/4000000:ℚ)),
  (4,(71953605781/100000000:ℚ)),
  (4,(13901089613/12500000:ℚ)),
  (4,(5365412209/3125000:ℚ)),
  (4,(264930448599/100000000:ℚ)),
  (4,(408689144751/100000000:ℚ)),
  (4,(315185030219/50000000:ℚ)),
  (4,(243057314517/25000000:ℚ)),
  (4,(1499433168899/100000000:ℚ)),
  (4,(2312481146469/100000000:ℚ)),
  (4,(445795449191/12500000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ)),
  (0,(1039513611459/20000000:ℚ))],(1039513611459/20000000:ℚ)⟩
theorem receipt : finiteCheck prof 1 r adjusted (112568081000000000000000195099/320830293333333333333333888000:ℚ) (512296138333333333333334213287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8709034351666666666666681625879/205660444444444444444444800000:ℚ) (7180361/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact finite_physical prof 1 pe r row.1 row.2 adjusted (112568081000000000000000195099/320830293333333333333333888000:ℚ) (512296138333333333333334213287/1924981760000000000000003328000:ℚ) (306/1:ℚ) (325/1:ℚ) (8709034351666666666666681625879/205660444444444444444444800000:ℚ) (7180361/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.Inline.S8R306J46
end
namespace PrimeAlternative.SmoothSquares.Flexible.R306Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded306.plan
abbrev r:=ClosedCusp.Funded306.r
def slots : List ℕ := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job13.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job13.block.oscillation=Inline.S8R306J13.fee from by decide +kernel]
    exact Inline.S8R306J13.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job14.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job14.block.oscillation=Inline.S8R306J14.fee from by decide +kernel]
    exact Inline.S8R306J14.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job15.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job15.block.oscillation=Inline.S8R306J15.fee from by decide +kernel]
    exact Inline.S8R306J15.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job16.block.oscillation=Inline.S8R306J16.fee from by decide +kernel]
    exact Inline.S8R306J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job17.block.oscillation=Inline.S8R306J17.fee from by decide +kernel]
    exact Inline.S8R306J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job18.block.oscillation=Inline.S8R306J18.fee from by decide +kernel]
    exact Inline.S8R306J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job19.block.oscillation=Inline.S8R306J19.fee from by decide +kernel]
    exact Inline.S8R306J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job20.block.oscillation=Inline.S8R306J20.fee from by decide +kernel]
    exact Inline.S8R306J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job21.block.oscillation=Inline.S8R306J21.fee from by decide +kernel]
    exact Inline.S8R306J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job22.block.oscillation=Inline.S8R306J22.fee from by decide +kernel]
    exact Inline.S8R306J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job23.block.oscillation=Inline.S8R306J23.fee from by decide +kernel]
    exact Inline.S8R306J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job24.block.oscillation=Inline.S8R306J24.fee from by decide +kernel]
    exact Inline.S8R306J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job25.block.oscillation=Inline.S8R306J25.fee from by decide +kernel]
    exact Inline.S8R306J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job26.block.oscillation=Inline.S8R306J26.fee from by decide +kernel]
    exact Inline.S8R306J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job27.block.oscillation=Inline.S8R306J27.fee from by decide +kernel]
    exact Inline.S8R306J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job28.block.oscillation=Inline.S8R306J28.fee from by decide +kernel]
    exact Inline.S8R306J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job29.block.oscillation=Inline.S8R306J29.fee from by decide +kernel]
    exact Inline.S8R306J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job30.block.oscillation=Inline.S8R306J30.fee from by decide +kernel]
    exact Inline.S8R306J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job31.block.oscillation=Inline.S8R306J31.fee from by decide +kernel]
    exact Inline.S8R306J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job32.block.oscillation=Inline.S8R306J32.fee from by decide +kernel]
    exact Inline.S8R306J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job33.block.oscillation=Inline.S8R306J33.fee from by decide +kernel]
    exact Inline.S8R306J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job34.block.oscillation=Inline.S8R306J34.fee from by decide +kernel]
    exact Inline.S8R306J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job35.block.oscillation=Inline.S8R306J35.fee from by decide +kernel]
    exact Inline.S8R306J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job36.block.oscillation=Inline.S8R306J36.fee from by decide +kernel]
    exact Inline.S8R306J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job37.block.oscillation=Inline.S8R306J37.fee from by decide +kernel]
    exact Inline.S8R306J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job38.block.oscillation=Inline.S8R306J38.fee from by decide +kernel]
    exact Inline.S8R306J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job39.block.oscillation=Inline.S8R306J39.fee from by decide +kernel]
    exact Inline.S8R306J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job40.block.oscillation=Inline.S8R306J40.fee from by decide +kernel]
    exact Inline.S8R306J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job41.block.oscillation=Inline.S8R306J41.fee from by decide +kernel]
    exact Inline.S8R306J41.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job42.block.oscillation=Inline.S8R306J42.fee from by decide +kernel]
    exact Inline.S8R306J42.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job43.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job43.block.oscillation=Inline.S8R306J43.fee from by decide +kernel]
    exact Inline.S8R306J43.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job44.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job44.block.oscillation=Inline.S8R306J44.fee from by decide +kernel]
    exact Inline.S8R306J44.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job45.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job45.block.oscillation=Inline.S8R306J45.fee from by decide +kernel]
    exact Inline.S8R306J45.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job46.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job46.block.oscillation=Inline.S8R306J46.fee from by decide +kernel]
    exact Inline.S8R306J46.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job52.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job52.block.oscillation=Inline.S8R306J52.fee from by decide +kernel]
    exact Inline.S8R306J52.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job53.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job53.block.oscillation=Inline.S8R306J53.fee from by decide +kernel]
    exact Inline.S8R306J53.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job54.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job54.block.oscillation=Inline.S8R306J54.fee from by decide +kernel]
    exact Inline.S8R306J54.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job55.block.oscillation=Inline.S8R306J55.fee from by decide +kernel]
    exact Inline.S8R306J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job56.block.oscillation=Inline.S8R306J56.fee from by decide +kernel]
    exact Inline.S8R306J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job57.block.oscillation=Inline.S8R306J57.fee from by decide +kernel]
    exact Inline.S8R306J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job58.block.oscillation=Inline.S8R306J58.fee from by decide +kernel]
    exact Inline.S8R306J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job59.block.oscillation=Inline.S8R306J59.fee from by decide +kernel]
    exact Inline.S8R306J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job60.block.oscillation=Inline.S8R306J60.fee from by decide +kernel]
    exact Inline.S8R306J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job61.block.oscillation=Inline.S8R306J61.fee from by decide +kernel]
    exact Inline.S8R306J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job62.block.oscillation=Inline.S8R306J62.fee from by decide +kernel]
    exact Inline.S8R306J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job63.block.oscillation=Inline.S8R306J63.fee from by decide +kernel]
    exact Inline.S8R306J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job64.block.oscillation=Inline.S8R306J64.fee from by decide +kernel]
    exact Inline.S8R306J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job65.block.oscillation=Inline.S8R306J65.fee from by decide +kernel]
    exact Inline.S8R306J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job66.block.oscillation=Inline.S8R306J66.fee from by decide +kernel]
    exact Inline.S8R306J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job67.block.oscillation=Inline.S8R306J67.fee from by decide +kernel]
    exact Inline.S8R306J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job68.block.oscillation=Inline.S8R306J68.fee from by decide +kernel]
    exact Inline.S8R306J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job69.block.oscillation=Inline.S8R306J69.fee from by decide +kernel]
    exact Inline.S8R306J69.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job70.block.oscillation=Inline.S8R306J70.fee from by decide +kernel]
    exact Inline.S8R306J70.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job71.block.oscillation=Inline.S8R306J71.fee from by decide +kernel]
    exact Inline.S8R306J71.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job72.block.oscillation=Inline.S8R306J72.fee from by decide +kernel]
    exact Inline.S8R306J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job73.block.oscillation=Inline.S8R306J73.fee from by decide +kernel]
    exact Inline.S8R306J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job74.block.oscillation=Inline.S8R306J74.fee from by decide +kernel]
    exact Inline.S8R306J74.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job75.block.oscillation=Inline.S8R306J75.fee from by decide +kernel]
    exact Inline.S8R306J75.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job76.block.oscillation=Inline.S8R306J76.fee from by decide +kernel]
    exact Inline.S8R306J76.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job77.block.oscillation=Inline.S8R306J77.fee from by decide +kernel]
    exact Inline.S8R306J77.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job78.block.oscillation=Inline.S8R306J78.fee from by decide +kernel]
    exact Inline.S8R306J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job79.block.oscillation=Inline.S8R306J79.fee from by decide +kernel]
    exact Inline.S8R306J79.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job80.block.oscillation=Inline.S8R306J80.fee from by decide +kernel]
    exact Inline.S8R306J80.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job81.block.oscillation=Inline.S8R306J81.fee from by decide +kernel]
    exact Inline.S8R306J81.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job82.block.oscillation=Inline.S8R306J82.fee from by decide +kernel]
    exact Inline.S8R306J82.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job83.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job83.block.oscillation=Inline.S8R306J83.fee from by decide +kernel]
    exact Inline.S8R306J83.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job84.block.oscillation=Inline.S8R306J84.fee from by decide +kernel]
    exact Inline.S8R306J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job85.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job85.block.oscillation=Inline.S8R306J85.fee from by decide +kernel]
    exact Inline.S8R306J85.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job86.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job86.block.oscillation=Inline.S8R306J86.fee from by decide +kernel]
    exact Inline.S8R306J86.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job87.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job87.block.oscillation=Inline.S8R306J87.fee from by decide +kernel]
    exact Inline.S8R306J87.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job88.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job88.block.oscillation=Inline.S8R306J88.fee from by decide +kernel]
    exact Inline.S8R306J88.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job89.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job89.block.oscillation=Inline.S8R306J89.fee from by decide +kernel]
    exact Inline.S8R306J89.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job90.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job90.block.oscillation=Inline.S8R306J90.fee from by decide +kernel]
    exact Inline.S8R306J90.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job91.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job91.block.oscillation=Inline.S8R306J91.fee from by decide +kernel]
    exact Inline.S8R306J91.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job92.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job92.block.oscillation=Inline.S8R306J92.fee from by decide +kernel]
    exact Inline.S8R306J92.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job93.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job93.block.oscillation=Inline.S8R306J93.fee from by decide +kernel]
    exact Inline.S8R306J93.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job94.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job94.block.oscillation=Inline.S8R306J94.fee from by decide +kernel]
    exact Inline.S8R306J94.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job95.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job95.block.oscillation=Inline.S8R306J95.fee from by decide +kernel]
    exact Inline.S8R306J95.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job96.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job96.block.oscillation=Inline.S8R306J96.fee from by decide +kernel]
    exact Inline.S8R306J96.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job97.block.oscillation=Inline.S8R306J97.fee from by decide +kernel]
    exact Inline.S8R306J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job98.block.oscillation=Inline.S8R306J98.fee from by decide +kernel]
    exact Inline.S8R306J98.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job99.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job99.block.oscillation=Inline.S8R306J99.fee from by decide +kernel]
    exact Inline.S8R306J99.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job100.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job100.block.oscillation=Inline.S8R306J100.fee from by decide +kernel]
    exact Inline.S8R306J100.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job101.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job101.block.oscillation=Inline.S8R306J101.fee from by decide +kernel]
    exact Inline.S8R306J101.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job102.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job102.block.oscillation=Inline.S8R306J102.fee from by decide +kernel]
    exact Inline.S8R306J102.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job103.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job103.block.oscillation=Inline.S8R306J103.fee from by decide +kernel]
    exact Inline.S8R306J103.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job104.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job104.block.oscillation=Inline.S8R306J104.fee from by decide +kernel]
    exact Inline.S8R306J104.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded306.job105.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded306.job105.block.oscillation=S8R306J105.fee from by decide +kernel]
    exact S8R306J105.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R306Funded
