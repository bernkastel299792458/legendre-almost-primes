import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.S8Plan325
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.S8Fund325.J82
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job82
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3537723821666666666666672908673/98717013333333333333333504000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3537723821666666666666672908673/98717013333333333333333504000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J82
namespace PrimeAlternative.SmoothSquares.S8Fund325.J83
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job83
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10475972498333333333333351827519/296151040000000000000000512000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10475972498333333333333351827519/296151040000000000000000512000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J83
namespace PrimeAlternative.SmoothSquares.S8Fund325.J84
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job84
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3469124338333333333333339459423/98717013333333333333333504000:ℚ) (858681/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3469124338333333333333339459423/98717013333333333333333504000:ℚ) (858681/12500000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J84
namespace PrimeAlternative.SmoothSquares.S8Fund325.J85
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job85
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10270174048333333333333351479769/296151040000000000000000512000:ℚ) (9690103/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10270174048333333333333351479769/296151040000000000000000512000:ℚ) (9690103/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J85
namespace PrimeAlternative.SmoothSquares.S8Fund325.J86
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job86
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10132975081666666666666684581269/296151040000000000000000512000:ℚ) (9644963/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10132975081666666666666684581269/296151040000000000000000512000:ℚ) (9644963/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J86
namespace PrimeAlternative.SmoothSquares.S8Fund325.J87
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job87
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3331925371666666666666672560923/98717013333333333333333504000:ℚ) (150007/1562500:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3331925371666666666666672560923/98717013333333333333333504000:ℚ) (150007/1562500:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J87
namespace PrimeAlternative.SmoothSquares.S8Fund325.J88
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job88
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9858577148333333333333350784269/296151040000000000000000512000:ℚ) (1911309/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9858577148333333333333350784269/296151040000000000000000512000:ℚ) (1911309/20000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J88
namespace PrimeAlternative.SmoothSquares.S8Fund325.J89
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job89
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) (339/1:ℚ) (262739950855855855855856321237/8004082162162162162162176000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) (339/1:ℚ) (262739950855855855855856321237/8004082162162162162162176000:ℚ) (9513239/100000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J89
namespace PrimeAlternative.SmoothSquares.S8Fund325.J90
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job90
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) (339/1:ℚ) (1064908801666666666666668554141/32905671111111111111111168000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) (339/1:ℚ) (1064908801666666666666668554141/32905671111111111111111168000:ℚ) (2367629/25000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J90
namespace PrimeAlternative.SmoothSquares.S8Fund325.J91
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job91
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) (339/1:ℚ) (588292531666666666666667710259/18509440000000000000000032000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) (339/1:ℚ) (588292531666666666666667710259/18509440000000000000000032000:ℚ) (5270391/50000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J91
namespace PrimeAlternative.SmoothSquares.S8Fund325.J92
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job92
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9144932710333333333333349574619/296151040000000000000000512000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9144932710333333333333349574619/296151040000000000000000512000:ℚ) (10482747/100000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J92
namespace PrimeAlternative.SmoothSquares.S8Fund325.J93
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job93
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9007733743666666666666682676119/296151040000000000000000512000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (339/1:ℚ) (9007733743666666666666682676119/296151040000000000000000512000:ℚ) (9325401/100000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J93
namespace PrimeAlternative.SmoothSquares.S8Fund325.J94
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job94
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) (339/1:ℚ) (2202146357666666666666670583961/74037760000000000000000128000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) (339/1:ℚ) (2202146357666666666666670583961/74037760000000000000000128000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J94
namespace PrimeAlternative.SmoothSquares.S8Fund325.J95
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job95
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) (339/1:ℚ) (90326942333333333333333494139/3084906666666666666666672000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) (339/1:ℚ) (90326942333333333333333494139/3084906666666666666666672000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J95
namespace PrimeAlternative.SmoothSquares.S8Fund325.J96
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job96
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) (339/1:ℚ) (470310445222222222222223060533/16452835555555555555555584000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) (339/1:ℚ) (470310445222222222222223060533/16452835555555555555555584000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J96
end
