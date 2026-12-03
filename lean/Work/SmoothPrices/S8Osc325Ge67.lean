import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.S8Plan325
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.S8Fund325.J67
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job67
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (339/1:ℚ) (414195361666666666666667391317/9254720000000000000000016000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (339/1:ℚ) (414195361666666666666667391317/9254720000000000000000016000:ℚ) (7725373/50000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J67
namespace PrimeAlternative.SmoothSquares.S8Fund325.J68
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job68
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (339/1:ℚ) (20030638333333333333333368403/457023209876543209876544000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (339/1:ℚ) (20030638333333333333333368403/457023209876543209876544000:ℚ) (15269617/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J68
namespace PrimeAlternative.SmoothSquares.S8Fund325.J69
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job69
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (339/1:ℚ) (794090981666666666666668058009/18509440000000000000000032000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (339/1:ℚ) (794090981666666666666668058009/18509440000000000000000032000:ℚ) (15094713/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J69
namespace PrimeAlternative.SmoothSquares.S8Fund325.J70
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job70
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (12328158548333333333333354957269/296151040000000000000000512000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (12328158548333333333333354957269/296151040000000000000000512000:ℚ) (2187689/12500000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J70
namespace PrimeAlternative.SmoothSquares.S8Fund325.J71
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job71
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (339/1:ℚ) (446435578333333333333334117047/10968557037037037037037056000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (339/1:ℚ) (446435578333333333333334117047/10968557037037037037037056000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J71
namespace PrimeAlternative.SmoothSquares.S8Fund325.J72
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job72
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11916561648333333333333354261769/296151040000000000000000512000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11916561648333333333333354261769/296151040000000000000000512000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J72
namespace PrimeAlternative.SmoothSquares.S8Fund325.J73
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job73
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11779362681666666666666687363269/296151040000000000000000512000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11779362681666666666666687363269/296151040000000000000000512000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J73
namespace PrimeAlternative.SmoothSquares.S8Fund325.J74
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job74
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3880721238333333333333340154923/98717013333333333333333504000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3880721238333333333333340154923/98717013333333333333333504000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J74
namespace PrimeAlternative.SmoothSquares.S8Fund325.J75
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job75
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11504964748333333333333353566269/296151040000000000000000512000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11504964748333333333333353566269/296151040000000000000000512000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J75
namespace PrimeAlternative.SmoothSquares.S8Fund325.J76
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job76
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11367765781666666666666686667769/296151040000000000000000512000:ℚ) (314863/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11367765781666666666666686667769/296151040000000000000000512000:ℚ) (314863/3125000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J76
namespace PrimeAlternative.SmoothSquares.S8Fund325.J77
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job77
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3743522271666666666666673256423/98717013333333333333333504000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (339/1:ℚ) (3743522271666666666666673256423/98717013333333333333333504000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J77
namespace PrimeAlternative.SmoothSquares.S8Fund325.J78
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job78
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11093367848333333333333352870769/296151040000000000000000512000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (339/1:ℚ) (11093367848333333333333352870769/296151040000000000000000512000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J78
namespace PrimeAlternative.SmoothSquares.S8Fund325.J79
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job79
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (339/1:ℚ) (10956168881666666666666685972269/296151040000000000000000512000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (339/1:ℚ) (10956168881666666666666685972269/296151040000000000000000512000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J79
namespace PrimeAlternative.SmoothSquares.S8Fund325.J80
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job80
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10887569398333333333333352523019/296151040000000000000000512000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10887569398333333333333352523019/296151040000000000000000512000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J80
namespace PrimeAlternative.SmoothSquares.S8Fund325.J81
abbrev r := S8Row325.r
abbrev job := ClosedCusp.ActualS8Row325.job81
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+S8Row325.fee}
theorem original : job.model=.square (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem checked : GE.check r adjusted (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10750370431666666666666685624519/296151040000000000000000512000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : S8Credit.SquareOsc r S8Row325.fee job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  exact GE.physical pe r S8Row325.ctx.adm S8Row325.ctx.deg adjusted (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (339/1:ℚ) (10750370431666666666666685624519/296151040000000000000000512000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ) checked
#print axioms paid
end PrimeAlternative.SmoothSquares.S8Fund325.J81
end
