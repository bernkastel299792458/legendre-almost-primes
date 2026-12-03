import PrimeAlternative.SmoothSquares.GEPhysical
import SmoothPrices.Uniform
import LegendreP2.Proofs.Q4.Plan00
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Next.SmoothPrices
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J76
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[76]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (98812117948333333333333507189069/2467925333333333333333337600000:ℚ) (314863/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (874443521666666666666668205213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (98812117948333333333333507189069/2467925333333333333333337600000:ℚ) (314863/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J76
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J77
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[77]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (372/1:ℚ) (32539847438333333333333390613523/822641777777777777777779200000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (287963251666666666666667173571/1283321173333333333333335552000:ℚ) (372/1:ℚ) (32539847438333333333333390613523/822641777777777777777779200000:ℚ) (10024897/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J77
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J78
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[78]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (96426966681666666666666836492069/2467925333333333333333337600000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (853335988333333333333334836213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (96426966681666666666666836492069/2467925333333333333333337600000:ℚ) (9974937/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J78
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J79
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[79]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (372/1:ℚ) (95234391048333333333333501143569/2467925333333333333333337600000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (64829401666666666666666780901/296151040000000000000000512000:ℚ) (372/1:ℚ) (95234391048333333333333501143569/2467925333333333333333337600000:ℚ) (2481429/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J79
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J80
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[80]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (372/1:ℚ) (94638103231666666666666833469319/2467925333333333333333337600000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (837505338333333333333334809463/3849963520000000000000006656000:ℚ) (372/1:ℚ) (94638103231666666666666833469319/2467925333333333333333337600000:ℚ) (6985607/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J80
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J81
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[81]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (372/1:ℚ) (93445527598333333333333498120819/2467925333333333333333337600000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (826951571666666666666668124963/3849963520000000000000006656000:ℚ) (372/1:ℚ) (93445527598333333333333498120819/2467925333333333333333337600000:ℚ) (4926617/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J81
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J82
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[82]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (372/1:ℚ) (30750983988333333333333387590773/822641777777777777777779200000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (272132601666666666666667146821/1283321173333333333333335552000:ℚ) (372/1:ℚ) (30750983988333333333333387590773/822641777777777777777779200000:ℚ) (4902893/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J82
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J83
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[83]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (372/1:ℚ) (91060376331666666666666827423819/2467925333333333333333337600000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (805844038333333333333334755963/3849963520000000000000006656000:ℚ) (372/1:ℚ) (91060376331666666666666827423819/2467925333333333333333337600000:ℚ) (9759017/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J83
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J84
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[84]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (372/1:ℚ) (30154696171666666666666719916523/822641777777777777777779200000:ℚ) (858681/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (266855718333333333333333804571/1283321173333333333333335552000:ℚ) (372/1:ℚ) (30154696171666666666666719916523/822641777777777777777779200000:ℚ) (858681/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J84
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J85
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[85]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (89271512881666666666666824401069/2467925333333333333333337600000:ℚ) (9690103/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (790013388333333333333334729213/3849963520000000000000006656000:ℚ) (372/1:ℚ) (89271512881666666666666824401069/2467925333333333333333337600000:ℚ) (9690103/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J85
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J86
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[86]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (88078937248333333333333489052569/2467925333333333333333337600000:ℚ) (9644963/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (779459621666666666666668044713/3849963520000000000000006656000:ℚ) (372/1:ℚ) (88078937248333333333333489052569/2467925333333333333333337600000:ℚ) (9644963/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J86
namespace PrimeAlternative.SmoothSquares.UniformRows.R0J87
abbrev r := Q4.k1Row 0
abbrev job := Q4.plan00.jobs[87]'(by decide +kernel)
abbrev adjusted : OuterBlock := {job.block with oscillation:=job.block.oscillation+1/10000}
theorem original : job.model = .square (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem receipt : GE.check r adjusted (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (372/1:ℚ) (28962120538333333333333384568023/822641777777777777777779200000:ℚ) (150007/1562500:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : Uniform.SquareOsc r job := by
  change OnRow r fun n=>job.model.paysOscillation r n adjusted
  rw [original]
  have row:=rowsGeometry k1RowsChecked r (Q4.k1Row_mem 0 (by decide))
  exact GE.physical pe r row.1 row.2 adjusted (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (256301951666666666666667120071/1283321173333333333333335552000:ℚ) (372/1:ℚ) (28962120538333333333333384568023/822641777777777777777779200000:ℚ) (150007/1562500:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.UniformRows.R0J87
end
