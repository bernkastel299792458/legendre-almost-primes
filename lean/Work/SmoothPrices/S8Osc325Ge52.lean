import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.S8Plan325
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.S8Fund325.J52
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job52
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) (339/1:ℚ) (230629511666666666666667062183/4627360000000000000000008000:ℚ) (1205203/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) (339/1:ℚ) (230629511666666666666667062183/4627360000000000000000008000:ℚ) (1205203/6250000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J52
namespace PrimeAlternative.SmoothSquares.S8Fund325.J53
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job53
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (339/1:ℚ) (956817788333333333333334973357/18509440000000000000000032000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (339/1:ℚ) (956817788333333333333334973357/18509440000000000000000032000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J53
namespace PrimeAlternative.SmoothSquares.S8Fund325.J54
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job54
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (339/1:ℚ) (165186255000000000000000282997/3084906666666666666666672000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (339/1:ℚ) (165186255000000000000000282997/3084906666666666666666672000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J54
namespace PrimeAlternative.SmoothSquares.S8Fund325.J55
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job55
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (339/1:ℚ) (63132931333333333333333443049/1156840000000000000000002000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (339/1:ℚ) (63132931333333333333333443049/1156840000000000000000002000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J55
namespace PrimeAlternative.SmoothSquares.S8Fund325.J56
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job56
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) (339/1:ℚ) (678026201666666666666667845381/12339626666666666666666688000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) (339/1:ℚ) (678026201666666666666667845381/12339626666666666666666688000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J56
namespace PrimeAlternative.SmoothSquares.S8Fund325.J57
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job57
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) (339/1:ℚ) (999889431666666666666668405759/18509440000000000000000032000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) (339/1:ℚ) (999889431666666666666668405759/18509440000000000000000032000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J57
namespace PrimeAlternative.SmoothSquares.S8Fund325.J58
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job58
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (339/1:ℚ) (1965479121666666666666670086893/37018880000000000000000064000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (339/1:ℚ) (1965479121666666666666670086893/37018880000000000000000064000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J58
namespace PrimeAlternative.SmoothSquares.S8Fund325.J59
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job59
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (339/1:ℚ) (53643871666666666666666760063/1028302222222222222222224000:ℚ) (536791/3125000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (339/1:ℚ) (53643871666666666666666760063/1028302222222222222222224000:ℚ) (536791/3125000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J59
namespace PrimeAlternative.SmoothSquares.S8Fund325.J60
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job60
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (339/1:ℚ) (1896879638333333333333336637643/37018880000000000000000064000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (339/1:ℚ) (1896879638333333333333336637643/37018880000000000000000064000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J60
namespace PrimeAlternative.SmoothSquares.S8Fund325.J61
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job61
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (339/1:ℚ) (931289948333333333333334956509/18509440000000000000000032000:ℚ) (1043249/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (339/1:ℚ) (931289948333333333333334956509/18509440000000000000000032000:ℚ) (1043249/6250000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J61
namespace PrimeAlternative.SmoothSquares.S8Fund325.J62
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job62
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (339/1:ℚ) (609426718333333333333334396131/12339626666666666666666688000:ℚ) (16464257/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (339/1:ℚ) (609426718333333333333334396131/12339626666666666666666688000:ℚ) (16464257/100000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J62
namespace PrimeAlternative.SmoothSquares.S8Fund325.J63
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job63
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (339/1:ℚ) (224247551666666666666667057971/4627360000000000000000008000:ℚ) (3249121/20000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (339/1:ℚ) (224247551666666666666667057971/4627360000000000000000008000:ℚ) (3249121/20000000:ℚ) (7/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J63
namespace PrimeAlternative.SmoothSquares.S8Fund325.J64
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job64
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (339/1:ℚ) (1759680671666666666666669739143/37018880000000000000000064000:ℚ) (200443/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (339/1:ℚ) (1759680671666666666666669739143/37018880000000000000000064000:ℚ) (200443/1250000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J64
namespace PrimeAlternative.SmoothSquares.S8Fund325.J65
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job65
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (339/1:ℚ) (287563488333333333333333835753/6169813333333333333333344000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (339/1:ℚ) (287563488333333333333333835753/6169813333333333333333344000:ℚ) (3958307/25000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J65
namespace PrimeAlternative.SmoothSquares.S8Fund325.J66
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job66
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (339/1:ℚ) (45704896981981981981982061889/1000510270270270270270272000:ℚ) (195481/1250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (339/1:ℚ) (45704896981981981981982061889/1000510270270270270270272000:ℚ) (195481/1250000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J66
end
