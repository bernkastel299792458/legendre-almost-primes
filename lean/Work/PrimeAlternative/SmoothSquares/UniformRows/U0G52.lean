import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.Uniform
import LegendreP2.Proofs.Q4.Plan00
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J52
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[52]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) (372/1:ℚ) (2004702678333333333333336771283/38561333333333333333333400000:ℚ) (1205203/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (159617575666666666666666943711/481245440000000000000000832000:ℚ) (1364671666666666666666669007/4627360000000000000000008000:ℚ) (372/1:ℚ) (2004702678333333333333336771283/38561333333333333333333400000:ℚ) (1205203/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J52
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J53
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[53]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (372/1:ℚ) (8316954621666666666666680922257/154245333333333333333333600000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (26780170333333333333333379831/80207573333333333333333472000:ℚ) (73601368333333333333333459489/240622720000000000000000416000:ℚ) (372/1:ℚ) (8316954621666666666666680922257/154245333333333333333333600000:ℚ) (18934499/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J53
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J54
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[54]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (372/1:ℚ) (1435849755000000000000002459897/25707555555555555555555600000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (158042580333333333333333607861/481245440000000000000000832000:ℚ) (12706635000000000000000021769/40103786666666666666666736000:ℚ) (372/1:ℚ) (1435849755000000000000002459897/25707555555555555555555600000:ℚ) (3720803/20000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J54
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J55
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[55]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (372/1:ℚ) (548770864666666666666667620349/9640333333333333333333350000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (4856379333333333333333341773/15038920000000000000000026000:ℚ) (4856379333333333333333341773/15038920000000000000000026000:ℚ) (372/1:ℚ) (548770864666666666666667620349/9640333333333333333333350000:ℚ) (1143141/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J55
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J56
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[56]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) (372/1:ℚ) (5893612368333333333333343579081/102830222222222222222222400000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (52155861666666666666666757337/160415146666666666666666944000:ℚ) (52155861666666666666666757337/160415146666666666666666944000:ℚ) (372/1:ℚ) (5893612368333333333333343579081/102830222222222222222222400000:ℚ) (1124491/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J56
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J57
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[57]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) (372/1:ℚ) (8691346598333333333333348450059/154245333333333333333333600000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (76914571666666666666666800443/240622720000000000000000416000:ℚ) (76914571666666666666666800443/240622720000000000000000416000:ℚ) (372/1:ℚ) (8691346598333333333333348450059/154245333333333333333333600000:ℚ) (8853801/50000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J57
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J58
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[58]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (372/1:ℚ) (17084549288333333333333363062993/308490666666666666666667200000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (151190701666666666666666929761/481245440000000000000000832000:ℚ) (151190701666666666666666929761/481245440000000000000000832000:ℚ) (372/1:ℚ) (17084549288333333333333363062993/308490666666666666666667200000:ℚ) (17436411/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J58
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J59
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[59]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (372/1:ℚ) (466289038333333333333334145163/8569185185185185185185200000:ℚ) (536791/3125000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (4126451666666666666666673851/13367928888888888888888912000:ℚ) (4126451666666666666666673851/13367928888888888888888912000:ℚ) (372/1:ℚ) (466289038333333333333334145163/8569185185185185185185200000:ℚ) (536791/3125000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J59
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J60
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[60]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (372/1:ℚ) (16488261471666666666666695388743/308490666666666666666667200000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (145913818333333333333333587511/481245440000000000000000832000:ℚ) (145913818333333333333333587511/481245440000000000000000832000:ℚ) (372/1:ℚ) (16488261471666666666666695388743/308490666666666666666667200000:ℚ) (2116179/12500000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J60
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J61
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[61]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (372/1:ℚ) (8095058781666666666666680775809/154245333333333333333333600000:ℚ) (1043249/6250000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (73488632333333333333333461393/240622720000000000000000416000:ℚ) (71637688333333333333333458193/240622720000000000000000416000:ℚ) (372/1:ℚ) (8095058781666666666666680775809/154245333333333333333333600000:ℚ) (1043249/6250000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J61
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J62
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[62]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (372/1:ℚ) (5297324551666666666666675904831/102830222222222222222222400000:ℚ) (16464257/100000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (48112941000000000000000083887/160415146666666666666666944000:ℚ) (46878978333333333333333415087/160415146666666666666666944000:ℚ) (372/1:ℚ) (5297324551666666666666675904831/102830222222222222222222400000:ℚ) (16464257/100000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J62
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J63
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[63]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (372/1:ℚ) (1949228718333333333333336734671/38561333333333333333333400000:ℚ) (3249121/20000000:ℚ) (7/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (17712547666666666666666697567/60155680000000000000000104000:ℚ) (17249811666666666666666696767/60155680000000000000000104000:ℚ) (372/1:ℚ) (1949228718333333333333336734671/38561333333333333333333400000:ℚ) (3249121/20000000:ℚ) (7/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J63
end
