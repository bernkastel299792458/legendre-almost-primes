import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.Uniform
import LegendreP2.Proofs.Q4.Plan00
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J88
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[88]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (85693785981666666666666818355569/2467925333333333333333337600000:ℚ) (1911309/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (758352088333333333333334675713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (85693785981666666666666818355569/2467925333333333333333337600000:ℚ) (1911309/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J88
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J89
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[89]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) (372/1:ℚ) (2283816495900900900900904946137/66700684684684684684684800000:ℚ) (9513239/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (20310816477477477477477513449/104053068108108108108108288000:ℚ) (20210765450450450450450486249/104053068108108108108108288000:ℚ) (372/1:ℚ) (2283816495900900900900904946137/66700684684684684684684800000:ℚ) (9513239/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J89
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J90
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[90]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) (372/1:ℚ) (9256514968333333333333349739841/274213925925925925925926400000:ℚ) (2367629/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (82327382555555555555555701457/427773724444444444444445184000:ℚ) (81916061666666666666666811857/427773724444444444444445184000:ℚ) (372/1:ℚ) (9256514968333333333333349739841/274213925925925925925926400000:ℚ) (2367629/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J90
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J91
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[91]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) (372/1:ℚ) (5113619698333333333333342404559/154245333333333333333333600000:ℚ) (5270391/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (45253271666666666666666746943/240622720000000000000000416000:ℚ) (45253271666666666666666746943/240622720000000000000000416000:ℚ) (372/1:ℚ) (5113619698333333333333342404559/154245333333333333333333600000:ℚ) (5270391/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J91
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J92
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[92]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (372/1:ℚ) (79490568943666666666666807840919/2467925333333333333333337600000:ℚ) (10482747/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (372/1:ℚ) (79490568943666666666666807840919/2467925333333333333333337600000:ℚ) (10482747/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J92
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J93
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[93]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (372/1:ℚ) (78297993310333333333333472492419/2467925333333333333333337600000:ℚ) (9325401/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (372/1:ℚ) (78297993310333333333333472492419/2467925333333333333333337600000:ℚ) (9325401/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J93
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J94
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[94]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) (372/1:ℚ) (19141733724333333333333367383661/616981333333333333333334400000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (169395873666666666666666967997/962490880000000000000001664000:ℚ) (169395873666666666666666967997/962490880000000000000001664000:ℚ) (372/1:ℚ) (19141733724333333333333367383661/616981333333333333333334400000:ℚ) (8041767/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J94
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J95
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[95]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) (372/1:ℚ) (785149575666666666666668064439/25707555555555555555555600000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (6948226333333333333333345703/40103786666666666666666736000:ℚ) (6948226333333333333333345703/40103786666666666666666736000:ℚ) (372/1:ℚ) (785149575666666666666668064439/25707555555555555555555600000:ℚ) (4627651/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J95
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J96
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[96]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) (372/1:ℚ) (4088083100777777777777785064633/137106962962962962962963200000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (36177726555555555555555620041/213886862222222222222222592000:ℚ) (36177726555555555555555620041/213886862222222222222222592000:ℚ) (372/1:ℚ) (4088083100777777777777785064633/137106962962962962962963200000:ℚ) (2257269/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J96
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J97
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[97]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (372/1:ℚ) (35568990074333333333333396822647/1233962666666666666666668800000:ℚ) (183157/2000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (372/1:ℚ) (35568990074333333333333396822647/1233962666666666666666668800000:ℚ) (183157/2000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J97
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J98
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[98]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) (372/1:ℚ) (4334319793666666666666674413909/154245333333333333333333600000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (38356812333333333333333401893/240622720000000000000000416000:ℚ) (38356812333333333333333401893/240622720000000000000000416000:ℚ) (372/1:ℚ) (4334319793666666666666674413909/154245333333333333333333600000:ℚ) (2792121/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J98
end
