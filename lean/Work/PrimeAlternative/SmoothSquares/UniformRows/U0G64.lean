import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.Uniform
import LegendreP2.Proofs.Q4.Plan00
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J64
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[64]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (372/1:ℚ) (15295685838333333333333360040243/308490666666666666666667200000:ℚ) (200443/1250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (139061939666666666666666909411/481245440000000000000000832000:ℚ) (10412311666666666666666684847/37018880000000000000000064000:ℚ) (372/1:ℚ) (15295685838333333333333360040243/308490666666666666666667200000:ℚ) (200443/1250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J64
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J65
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[65]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (372/1:ℚ) (2499590321666666666666671033853/51415111111111111111111200000:ℚ) (3958307/25000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (22737249666666666666666706381/80207573333333333333333472000:ℚ) (22120268333333333333333371981/80207573333333333333333472000:ℚ) (372/1:ℚ) (2499590321666666666666671033853/51415111111111111111111200000:ℚ) (3958307/25000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J65
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J66
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[66]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (372/1:ℚ) (397281027612612612612613307189/8337585585585585585585600000:ℚ) (195481/1250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (3640825090090090090090096453/13006633513513513513513536000:ℚ) (3515761306306306306306312453/13006633513513513513513536000:ℚ) (372/1:ℚ) (397281027612612612612613307189/8337585585585585585585600000:ℚ) (195481/1250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J66
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J67
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[67]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (372/1:ℚ) (3600313528333333333333339632217/77122666666666666666666800000:ℚ) (7725373/50000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (33249389666666666666666724809/120311360000000000000000208000:ℚ) (31861181666666666666666722409/120311360000000000000000208000:ℚ) (372/1:ℚ) (3600313528333333333333339632217/77122666666666666666666800000:ℚ) (7725373/50000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J67
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J68
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[68]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (372/1:ℚ) (522337415000000000000000914509/11425580246913580246913600000:ℚ) (15269617/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (1620797395061728395061731231/5941301728395061728395072000:ℚ) (1540818333333333333333336031/5941301728395061728395072000:ℚ) (372/1:ℚ) (522337415000000000000000914509/11425580246913580246913600000:ℚ) (15269617/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J68
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J69
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[69]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (372/1:ℚ) (6902483148333333333333345427309/154245333333333333333333600000:ℚ) (15094713/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (64554441666666666666666779693/240622720000000000000000416000:ℚ) (61083921666666666666666773693/240622720000000000000000416000:ℚ) (372/1:ℚ) (6902483148333333333333345427309/154245333333333333333333600000:ℚ) (15094713/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J69
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J70
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[70]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (107160147381666666666666854628569/2467925333333333333333337600000:ℚ) (2187689/12500000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (948319888333333333333334996713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (107160147381666666666666854628569/2467925333333333333333337600000:ℚ) (2187689/12500000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J70
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J71
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[71]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (372/1:ℚ) (3880555411666666666666673478947/91404641975308641975308800000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (36809123666666666666666731219/142591241481481481481481728000:ℚ) (34341198333333333333333393619/142591241481481481481481728000:ℚ) (372/1:ℚ) (3880555411666666666666673478947/91404641975308641975308800000:ℚ) (3675571/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J71
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J72
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[72]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (103582420481666666666666848583069/2467925333333333333333337600000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (916658588333333333333334943213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (103582420481666666666666848583069/2467925333333333333333337600000:ℚ) (2571619/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J72
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J73
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[73]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (102389844848333333333333513234569/2467925333333333333333337600000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (906104821666666666666668258713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (102389844848333333333333513234569/2467925333333333333333337600000:ℚ) (5116261/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J73
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J74
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[74]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (372/1:ℚ) (33732423071666666666666725962023/822641777777777777777779200000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (298517018333333333333333858071/1283321173333333333333335552000:ℚ) (372/1:ℚ) (33732423071666666666666725962023/822641777777777777777779200000:ℚ) (10179407/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J74
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J75
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[75]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (100004693581666666666666842537569/2467925333333333333333337600000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (884997288333333333333334889713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (100004693581666666666666842537569/2467925333333333333333337600000:ℚ) (1265889/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J75
end
