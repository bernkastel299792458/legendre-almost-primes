import S8.RealRows.Funded250
import SmoothPrices.Uniform
import PrimeAlternative.SmoothSquares.Flexible.Range
import PrimeAlternative.SmoothSquares.Flexible.Share
import S8.RealRows.ActualS8Row250
import S8.RealRows.Funded244
import S8.RealRows.ActualS8Row244
import S8.RealRows.Funded240
import S8.RealRows.ActualS8Row240
import S8.RealRows.Funded237
import S8.RealRows.ActualS8Row237
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J55
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job55
abbrev fee : ℚ := (2323557/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[55]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) (254/1:ℚ) (146573776166666666666666921281/3701888000000000000000006400:ℚ) (17286319/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (146573776166666666666666921281/481245440000000000000000832000:ℚ) (146573776166666666666666921281/481245440000000000000000832000:ℚ) (254/1:ℚ) (146573776166666666666666921281/3701888000000000000000006400:ℚ) (17286319/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J55
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J56
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job56
abbrev fee : ℚ := (1222591/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[56]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) (254/1:ℚ) (4011540500000000000000006971/102830222222222222222222400:ℚ) (17033663/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4011540500000000000000006971/13367928888888888888888912000:ℚ) (4011540500000000000000006971/13367928888888888888888912000:ℚ) (254/1:ℚ) (4011540500000000000000006971/102830222222222222222222400:ℚ) (17033663/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J56
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J57
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job57
abbrev fee : ℚ := (1976011/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[57]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) (254/1:ℚ) (142719875833333333333333581431/3701888000000000000000006400:ℚ) (4197943/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (142719875833333333333333581431/481245440000000000000000832000:ℚ) (142719875833333333333333581431/481245440000000000000000832000:ℚ) (254/1:ℚ) (142719875833333333333333581431/3701888000000000000000006400:ℚ) (4197943/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J57
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J58
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job58
abbrev fee : ℚ := (9989237/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[58]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) (254/1:ℚ) (70512146833333333333333455953/1850944000000000000000003200:ℚ) (517497/3125000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (70512146833333333333333455953/240622720000000000000000416000:ℚ) (70512146833333333333333455953/240622720000000000000000416000:ℚ) (254/1:ℚ) (70512146833333333333333455953/1850944000000000000000003200:ℚ) (517497/3125000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J58
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J59
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job59
abbrev fee : ℚ := (126429/125000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[59]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) (254/1:ℚ) (46442903833333333333333414127/1233962666666666666666668800:ℚ) (3267477/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3572531064102564102564108779/12339626666666666666666688000:ℚ) (3572531064102564102564108779/12339626666666666666666688000:ℚ) (254/1:ℚ) (46442903833333333333333414127/1233962666666666666666668800:ℚ) (3267477/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J59
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J60
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job60
abbrev fee : ℚ := (342649/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[60]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) (254/1:ℚ) (17146299166666666666666696507/462736000000000000000000800:ℚ) (16123603/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17146299166666666666666696507/60155680000000000000000104000:ℚ) (17146299166666666666666696507/60155680000000000000000104000:ℚ) (254/1:ℚ) (17146299166666666666666696507/462736000000000000000000800:ℚ) (16123603/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J60
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J61
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job61
abbrev fee : ℚ := (1770731/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[61]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (254/1:ℚ) (134549339166666666666666900931/3701888000000000000000006400:ℚ) (7959/50000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (135474811166666666666666902531/481245440000000000000000832000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (254/1:ℚ) (134549339166666666666666900931/3701888000000000000000006400:ℚ) (7959/50000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J61
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J62
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job62
abbrev fee : ℚ := (4622051/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[62]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (254/1:ℚ) (21988047500000000000000038301/616981333333333333333334400:ℚ) (3930017/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (22296538166666666666666705501/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (254/1:ℚ) (21988047500000000000000038301/616981333333333333333334400:ℚ) (3930017/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J62
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J63
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job63
abbrev fee : ℚ := (4919173/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[63]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (254/1:ℚ) (3494790022522522522522528613/100051027027027027027027200:ℚ) (15529341/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3569828292792792792792799013/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (254/1:ℚ) (3494790022522522522522528613/100051027027027027027027200:ℚ) (15529341/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J63
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J64
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job64
abbrev fee : ℚ := (338941/312500000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[64]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (254/1:ℚ) (31671544166666666666666721889/925472000000000000000001600:ℚ) (15345393/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (2507462782051282051282055653/9254720000000000000000016000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (254/1:ℚ) (31671544166666666666666721889/925472000000000000000001600:ℚ) (15345393/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J64
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J65
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job65
abbrev fee : ℚ := (2182931/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[65]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (254/1:ℚ) (1531668179012345679012348351/45702320987654320987654400:ℚ) (15167831/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1577370500000000000000002751/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (254/1:ℚ) (1531668179012345679012348351/45702320987654320987654400:ℚ) (15167831/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J65
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J66
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job66
abbrev fee : ℚ := (1860477/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[66]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (254/1:ℚ) (60722034166666666666666772653/1850944000000000000000003200:ℚ) (7498147/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (4831103551282051282051290481/18509440000000000000000032000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (254/1:ℚ) (60722034166666666666666772653/1850944000000000000000003200:ℚ) (7498147/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J66
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J67
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job67
abbrev fee : ℚ := (658877/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[67]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (254/1:ℚ) (942720950833333333333334980073/29615104000000000000000051200:ℚ) (8695037/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (983441718833333333333335050473/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (254/1:ℚ) (942720950833333333333334980073/29615104000000000000000051200:ℚ) (8695037/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J67
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J68
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job68
abbrev fee : ℚ := (577003/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[68]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (254/1:ℚ) (34138982129629629629629689299/1096855703703703703703705600:ℚ) (1826393/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (35235837833333333333333394899/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (254/1:ℚ) (34138982129629629629629689299/1096855703703703703703705600:ℚ) (1826393/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J68
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J69
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job69
abbrev fee : ℚ := (1794143/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[69]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (911268300833333333333334926573/29615104000000000000000051200:ℚ) (2044683/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (72375646525641025641025767521/296151040000000000000000512000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (911268300833333333333334926573/29615104000000000000000051200:ℚ) (2044683/20000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J69
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J70
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job70
abbrev fee : ℚ := (6794703/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[70]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (254/1:ℚ) (296766622500000000000000519191/9871701333333333333333350400:ℚ) (7191329/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (306638323833333333333333869591/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (254/1:ℚ) (296766622500000000000000519191/9871701333333333333333350400:ℚ) (7191329/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J70
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J71
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job71
abbrev fee : ℚ := (3864531/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[71]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (869331434166666666666668188573/29615104000000000000000051200:ℚ) (14236157/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (895244650166666666666668233373/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (869331434166666666666668188573/29615104000000000000000051200:ℚ) (14236157/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J71
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J72
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job72
abbrev fee : ℚ := (1707829/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[72]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (254/1:ℚ) (286282405833333333333333834691/9871701333333333333333350400:ℚ) (1993257/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (286282405833333333333333834691/1283321173333333333333335552000:ℚ) (254/1:ℚ) (286282405833333333333333834691/9871701333333333333333350400:ℚ) (1993257/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J72
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J73
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job73
abbrev fee : ℚ := (507001/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[73]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (848363000833333333333334819573/29615104000000000000000051200:ℚ) (9917149/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (254/1:ℚ) (848363000833333333333334819573/29615104000000000000000051200:ℚ) (9917149/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J73
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J74
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job74
abbrev fee : ℚ := (2415529/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[74]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) (254/1:ℚ) (837878784166666666666668135073/29615104000000000000000051200:ℚ) (9868733/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (64452214166666666666666779621/296151040000000000000000512000:ℚ) (64452214166666666666666779621/296151040000000000000000512000:ℚ) (254/1:ℚ) (837878784166666666666668135073/29615104000000000000000051200:ℚ) (9868733/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J74
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J75
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job75
abbrev fee : ℚ := (3897779/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[75]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (254/1:ℚ) (822152459166666666666668108323/29615104000000000000000051200:ℚ) (6014011/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (822152459166666666666668108323/3849963520000000000000006656000:ℚ) (254/1:ℚ) (822152459166666666666668108323/29615104000000000000000051200:ℚ) (6014011/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J75
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J76
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job76
abbrev fee : ℚ := (1302527/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[76]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (254/1:ℚ) (801184025833333333333334739323/29615104000000000000000051200:ℚ) (3447311/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (801184025833333333333334739323/3849963520000000000000006656000:ℚ) (254/1:ℚ) (801184025833333333333334739323/29615104000000000000000051200:ℚ) (3447311/25000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J76
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J77
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job77
abbrev fee : ℚ := (12267941/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[77]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (254/1:ℚ) (781755812833333333333334706173/29615104000000000000000051200:ℚ) (11829993/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (781755812833333333333334706173/3849963520000000000000006656000:ℚ) (254/1:ℚ) (781755812833333333333334706173/29615104000000000000000051200:ℚ) (11829993/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J77
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J78
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job78
abbrev fee : ℚ := (3418719/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[78]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (254/1:ℚ) (745358380166666666666667976873/29615104000000000000000051200:ℚ) (299763/3125000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (254/1:ℚ) (745358380166666666666667976873/29615104000000000000000051200:ℚ) (299763/3125000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J78
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J79
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job79
abbrev fee : ℚ := (41073/100000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[79]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (254/1:ℚ) (244958054500000000000000430791/9871701333333333333333350400:ℚ) (4774291/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (254/1:ℚ) (244958054500000000000000430791/9871701333333333333333350400:ℚ) (4774291/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J79
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J80
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job80
abbrev fee : ℚ := (2468233/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[80]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (254/1:ℚ) (724389946833333333333334607873/29615104000000000000000051200:ℚ) (148521/1562500:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (254/1:ℚ) (724389946833333333333334607873/29615104000000000000000051200:ℚ) (148521/1562500:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J80
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J81
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job81
abbrev fee : ℚ := (5935007/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[81]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (254/1:ℚ) (19294749463963963963963997929/800408216216216216216217600:ℚ) (9462687/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (19294749463963963963963997929/104053068108108108108108288000:ℚ) (19294749463963963963963997929/104053068108108108108108288000:ℚ) (254/1:ℚ) (19294749463963963963963997929/800408216216216216216217600:ℚ) (9462687/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J81
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J82
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job82
abbrev fee : ℚ := (7137683/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[82]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (254/1:ℚ) (78157945944444444444444582097/3290567111111111111111116800:ℚ) (47103/500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (78157945944444444444444582097/427773724444444444444445184000:ℚ) (78157945944444444444444582097/427773724444444444444445184000:ℚ) (254/1:ℚ) (78157945944444444444444582097/3290567111111111111111116800:ℚ) (47103/500000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J82
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J84
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job84
abbrev fee : ℚ := (1527193/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[84]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) (254/1:ℚ) (41293821166666666666666739503/1850944000000000000000003200:ℚ) (6610531/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (41293821166666666666666739503/240622720000000000000000416000:ℚ) (41293821166666666666666739503/240622720000000000000000416000:ℚ) (254/1:ℚ) (41293821166666666666666739503/1850944000000000000000003200:ℚ) (6610531/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J84
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J97
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job97
abbrev fee : ℚ := (20605863/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[97]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(40331171/100000000:ℚ)),
  (1,(153238143/100000000:ℚ)),
  (2,(352185513/100000000:ℚ)),
  (2,(17300413/2500000:ℚ)),
  (2,(1275323949/100000000:ℚ)),
  (2,(2263342717/100000000:ℚ)),
  (2,(1965224731/50000000:ℚ)),
  (2,(6737266201/100000000:ℚ)),
  (4,(10802209169/100000000:ℚ)),
  (4,(52395707/312500:ℚ)),
  (4,(25953822353/100000000:ℚ)),
  (4,(10027866877/25000000:ℚ)),
  (4,(15511978021/25000000:ℚ)),
  (4,(95835600011/100000000:ℚ)),
  (4,(36977557793/25000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ)),
  (0,(166378469193/100000000:ℚ))],(166378469193/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 4 r adjusted (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) (250/1:ℚ) (254/1:ℚ) (128946611833333333333333563287/7403776000000000000000012800:ℚ) (928687/12500000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  intro n hn hc
  have lower : (((250/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(250/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((254/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 4 pe r row.1 row.2 adjusted (128946611833333333333333563287/962490880000000000000001664000:ℚ) (128946611833333333333333563287/962490880000000000000001664000:ℚ) (250/1:ℚ) (254/1:ℚ) (128946611833333333333333563287/7403776000000000000000012800:ℚ) (928687/12500000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J97
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J98
abbrev r := ClosedCusp.ActualS8Row250.row
abbrev job := ClosedCusp.ActualS8Row250.job98
abbrev fee : ℚ := (4058787/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row250.plan.jobs[98]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(10713217/25000000:ℚ)),
  (1,(81409659/50000000:ℚ)),
  (2,(374205821/100000000:ℚ)),
  (2,(29411387/4000000:ℚ)),
  (2,(338765813/25000000:ℚ)),
  (2,(60121441/2500000:ℚ)),
  (2,(835239961/20000000:ℚ)),
  (2,(7158512041/100000000:ℚ)),
  (4,(2869403631/25000000:ℚ)),
  (4,(17814955241/100000000:ℚ)),
  (4,(215442019/781250:ℚ)),
  (4,(10654856679/25000000:ℚ)),
  (4,(13181766503/20000000:ℚ)),
  (4,(101784647003/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ)),
  (0,(147749730607/100000000:ℚ))],(147749730607/100000000:ℚ)⟩
theorem receipt : Flexible.Range.Direct.finiteCheck prof 3 r adjusted (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) (250/1:ℚ) (254/1:ℚ) (13642114611111111111111135493/822641777777777777777779200:ℚ) (7343883/100000000:ℚ) (14/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 44
  intro n hn hc
  have lower : (((250/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(250/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((254/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Flexible.Range.Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (13642114611111111111111135493/106943431111111111111111296000:ℚ) (13642114611111111111111135493/106943431111111111111111296000:ℚ) (250/1:ℚ) (254/1:ℚ) (13642114611111111111111135493/822641777777777777777779200:ℚ) (7343883/100000000:ℚ) (14/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R250J98
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R250Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded250.plan
abbrev r:=ClosedCusp.Funded250.r
def slots : List ℕ := [55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 97, 98]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job55.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job55.block.oscillation=Inline.S8R250J55.fee from by decide +kernel]
    exact Inline.S8R250J55.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job56.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job56.block.oscillation=Inline.S8R250J56.fee from by decide +kernel]
    exact Inline.S8R250J56.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job57.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job57.block.oscillation=Inline.S8R250J57.fee from by decide +kernel]
    exact Inline.S8R250J57.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job58.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job58.block.oscillation=Inline.S8R250J58.fee from by decide +kernel]
    exact Inline.S8R250J58.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job59.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job59.block.oscillation=Inline.S8R250J59.fee from by decide +kernel]
    exact Inline.S8R250J59.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job60.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job60.block.oscillation=Inline.S8R250J60.fee from by decide +kernel]
    exact Inline.S8R250J60.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job61.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job61.block.oscillation=Inline.S8R250J61.fee from by decide +kernel]
    exact Inline.S8R250J61.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job62.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job62.block.oscillation=Inline.S8R250J62.fee from by decide +kernel]
    exact Inline.S8R250J62.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job63.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job63.block.oscillation=Inline.S8R250J63.fee from by decide +kernel]
    exact Inline.S8R250J63.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job64.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job64.block.oscillation=Inline.S8R250J64.fee from by decide +kernel]
    exact Inline.S8R250J64.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job65.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job65.block.oscillation=Inline.S8R250J65.fee from by decide +kernel]
    exact Inline.S8R250J65.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job66.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job66.block.oscillation=Inline.S8R250J66.fee from by decide +kernel]
    exact Inline.S8R250J66.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job67.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job67.block.oscillation=Inline.S8R250J67.fee from by decide +kernel]
    exact Inline.S8R250J67.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job68.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job68.block.oscillation=Inline.S8R250J68.fee from by decide +kernel]
    exact Inline.S8R250J68.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job69.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job69.block.oscillation=Inline.S8R250J69.fee from by decide +kernel]
    exact Inline.S8R250J69.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job70.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job70.block.oscillation=Inline.S8R250J70.fee from by decide +kernel]
    exact Inline.S8R250J70.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job71.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job71.block.oscillation=Inline.S8R250J71.fee from by decide +kernel]
    exact Inline.S8R250J71.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job72.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job72.block.oscillation=Inline.S8R250J72.fee from by decide +kernel]
    exact Inline.S8R250J72.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job73.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job73.block.oscillation=Inline.S8R250J73.fee from by decide +kernel]
    exact Inline.S8R250J73.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job74.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job74.block.oscillation=Inline.S8R250J74.fee from by decide +kernel]
    exact Inline.S8R250J74.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job75.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job75.block.oscillation=Inline.S8R250J75.fee from by decide +kernel]
    exact Inline.S8R250J75.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job76.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job76.block.oscillation=Inline.S8R250J76.fee from by decide +kernel]
    exact Inline.S8R250J76.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job77.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job77.block.oscillation=Inline.S8R250J77.fee from by decide +kernel]
    exact Inline.S8R250J77.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job78.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job78.block.oscillation=Inline.S8R250J78.fee from by decide +kernel]
    exact Inline.S8R250J78.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job79.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job79.block.oscillation=Inline.S8R250J79.fee from by decide +kernel]
    exact Inline.S8R250J79.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job80.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job80.block.oscillation=Inline.S8R250J80.fee from by decide +kernel]
    exact Inline.S8R250J80.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job81.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job81.block.oscillation=Inline.S8R250J81.fee from by decide +kernel]
    exact Inline.S8R250J81.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job82.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job82.block.oscillation=Inline.S8R250J82.fee from by decide +kernel]
    exact Inline.S8R250J82.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job84.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job84.block.oscillation=Inline.S8R250J84.fee from by decide +kernel]
    exact Inline.S8R250J84.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job97.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job97.block.oscillation=Inline.S8R250J97.fee from by decide +kernel]
    exact Inline.S8R250J97.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded250.job98.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded250.job98.block.oscillation=Inline.S8R250J98.fee from by decide +kernel]
    exact Inline.S8R250J98.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R250Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R250Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R250Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R250Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J16
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job16
abbrev fee : ℚ := (3125951/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[16]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (247/1:ℚ) (241567648722222222222222642031/6426888888888888888888900000:ℚ) (17033743/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (247/1:ℚ) (241567648722222222222222642031/6426888888888888888888900000:ℚ) (17033743/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J16
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J17
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job17
abbrev fee : ℚ := (7536499/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (247/1:ℚ) (8621231737833333333333348320891/231368000000000000000000400000:ℚ) (16791847/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (247/1:ℚ) (8621231737833333333333348320891/231368000000000000000000400000:ℚ) (16791847/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J18
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job18
abbrev fee : ℚ := (3192153/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (247/1:ℚ) (4244787164833333333333340715533/115684000000000000000000200000:ℚ) (8279987/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (247/1:ℚ) (4244787164833333333333340715533/115684000000000000000000200000:ℚ) (8279987/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J19
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job19
abbrev fee : ℚ := (308559/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (247/1:ℚ) (2804790237833333333333338212947/77122666666666666666666800000:ℚ) (326749/2000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (247/1:ℚ) (2804790237833333333333338212947/77122666666666666666666800000:ℚ) (326749/2000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J20
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job20
abbrev fee : ℚ := (1957933/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (247/1:ℚ) (1038867525166666666666668474727/28921000000000000000000050000:ℚ) (1007729/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (247/1:ℚ) (1038867525166666666666668474727/28921000000000000000000050000:ℚ) (1007729/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J21
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job21
abbrev fee : ℚ := (79923/100000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (247/1:ℚ) (8207509689166666666666680956791/231368000000000000000000400000:ℚ) (15918057/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (247/1:ℚ) (8207509689166666666666680956791/231368000000000000000000400000:ℚ) (15918057/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J22
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job22
abbrev fee : ℚ := (1446881/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (247/1:ℚ) (1341270897500000000000002336361/38561333333333333333333400000:ℚ) (7860061/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (247/1:ℚ) (1341270897500000000000002336361/38561333333333333333333400000:ℚ) (7860061/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J23
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job23
abbrev fee : ℚ := (6159027/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (247/1:ℚ) (213182191373873873873874245393/6253189189189189189189200000:ℚ) (970587/6250000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (247/1:ℚ) (213182191373873873873874245393/6253189189189189189189200000:ℚ) (970587/6250000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J24
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job24
abbrev fee : ℚ := (1356661/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (247/1:ℚ) (1931964194166666666666670035229/57842000000000000000000100000:ℚ) (15345441/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (247/1:ℚ) (1931964194166666666666670035229/57842000000000000000000100000:ℚ) (15345441/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J25
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job25
abbrev fee : ℚ := (3959359/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (247/1:ℚ) (93431758919753086419753249411/2856395061728395061728400000:ℚ) (3791969/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (247/1:ℚ) (93431758919753086419753249411/2856395061728395061728400000:ℚ) (3791969/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J26
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job26
abbrev fee : ℚ := (4203479/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (247/1:ℚ) (3704044084166666666666673131833/115684000000000000000000200000:ℚ) (14996337/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (247/1:ℚ) (3704044084166666666666673131833/115684000000000000000000200000:ℚ) (14996337/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J27
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job27
abbrev fee : ℚ := (24369/20000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (57505978000833333333333433784453/1850944000000000000000003200000:ℚ) (4347527/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (57505978000833333333333433784453/1850944000000000000000003200000:ℚ) (4347527/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J28
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job28
abbrev fee : ℚ := (34267/125000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (247/1:ℚ) (2082477909907407407407411047239/68553481481481481481481600000:ℚ) (7305591/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (247/1:ℚ) (2082477909907407407407411047239/68553481481481481481481600000:ℚ) (7305591/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J29
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job29
abbrev fee : ℚ := (423543/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (55587366350833333333333430520953/1850944000000000000000003200000:ℚ) (2044693/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (55587366350833333333333430520953/1850944000000000000000003200000:ℚ) (2044693/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J30
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job30
abbrev fee : ℚ := (149793/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (54947829134166666666666762766453/1850944000000000000000003200000:ℚ) (2034089/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (54947829134166666666666762766453/1850944000000000000000003200000:ℚ) (2034089/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J31
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job31
abbrev fee : ℚ := (2750227/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (247/1:ℚ) (18102763972500000000000031670651/616981333333333333333334400000:ℚ) (5059121/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (247/1:ℚ) (18102763972500000000000031670651/616981333333333333333334400000:ℚ) (5059121/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J32
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job32
abbrev fee : ℚ := (79743/250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (53668754700833333333333427257453/1850944000000000000000003200000:ℚ) (2013367/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (247/1:ℚ) (53668754700833333333333427257453/1850944000000000000000003200000:ℚ) (2013367/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J33
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job33
abbrev fee : ℚ := (3729303/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (53029217484166666666666759502953/1850944000000000000000003200000:ℚ) (2504051/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (53029217484166666666666759502953/1850944000000000000000003200000:ℚ) (2504051/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J34
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job34
abbrev fee : ℚ := (1866487/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (51750143050833333333333423993953/1850944000000000000000003200000:ℚ) (563763/4000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (247/1:ℚ) (51750143050833333333333423993953/1850944000000000000000003200000:ℚ) (563763/4000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J35
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job35
abbrev fee : ℚ := (2068541/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (247/1:ℚ) (50790837225833333333333422362203/1850944000000000000000003200000:ℚ) (1510811/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (247/1:ℚ) (50790837225833333333333422362203/1850944000000000000000003200000:ℚ) (1510811/12500000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J36
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job36
abbrev fee : ℚ := (78961/400000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (247/1:ℚ) (48344778665166666666666751484503/1850944000000000000000003200000:ℚ) (9797461/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (247/1:ℚ) (48344778665166666666666751484503/1850944000000000000000003200000:ℚ) (9797461/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J37
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job37
abbrev fee : ℚ := (2353189/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (247/1:ℚ) (15901747149500000000000027910001/616981333333333333333334400000:ℚ) (609423/6250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (247/1:ℚ) (15901747149500000000000027910001/616981333333333333333334400000:ℚ) (609423/6250000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J38
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job38
abbrev fee : ℚ := (7021/25000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (247/1:ℚ) (47065704231833333333333415975503/1850944000000000000000003200000:ℚ) (9704737/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (247/1:ℚ) (47065704231833333333333415975503/1850944000000000000000003200000:ℚ) (9704737/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J39
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job39
abbrev fee : ℚ := (1074591/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (247/1:ℚ) (15581978541166666666666694032751/616981333333333333333334400000:ℚ) (1707643/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (247/1:ℚ) (15581978541166666666666694032751/616981333333333333333334400000:ℚ) (1707643/25000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J40
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job40
abbrev fee : ℚ := (1833651/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (247/1:ℚ) (46106398406833333333333414343753/1850944000000000000000003200000:ℚ) (9636897/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (247/1:ℚ) (46106398406833333333333414343753/1850944000000000000000003200000:ℚ) (9636897/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J41
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job41
abbrev fee : ℚ := (876957/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (247/1:ℚ) (45466861190166666666666746589253/1850944000000000000000003200000:ℚ) (9592453/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (247/1:ℚ) (45466861190166666666666746589253/1850944000000000000000003200000:ℚ) (9592453/100000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J42
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job42
abbrev fee : ℚ := (2622607/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (247/1:ℚ) (14942441324500000000000026278251/616981333333333333333334400000:ℚ) (4774309/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (247/1:ℚ) (14942441324500000000000026278251/616981333333333333333334400000:ℚ) (4774309/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J42
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J43
abbrev r := ClosedCusp.ActualS8Row244.row
abbrev job := ClosedCusp.ActualS8Row244.job43
abbrev fee : ℚ := (784633/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (361/400:ℚ) := by decide +kernel
theorem member : ClosedCusp.ActualS8Row244.plan.jobs[43]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (247/1:ℚ) (44187786756833333333333411080253/1850944000000000000000003200000:ℚ) (4752689/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem full (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>(OuterKernel.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1).paysOscillation r n adjusted := by
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (247/1:ℚ) (44187786756833333333333411080253/1850944000000000000000003200000:ℚ) (4752689/50000000:ℚ) (5/1:ℚ) receipt
#print axioms full
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 42
  exact Flexible.square_share row.1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (full pe)
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R244J43
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R244Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded244.plan
abbrev r:=ClosedCusp.Funded244.r
def slots : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job16.block.oscillation=Inline.S8R244J16.fee from by decide +kernel]
    exact Inline.S8R244J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job17.block.oscillation=Inline.S8R244J17.fee from by decide +kernel]
    exact Inline.S8R244J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job18.block.oscillation=Inline.S8R244J18.fee from by decide +kernel]
    exact Inline.S8R244J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job19.block.oscillation=Inline.S8R244J19.fee from by decide +kernel]
    exact Inline.S8R244J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job20.block.oscillation=Inline.S8R244J20.fee from by decide +kernel]
    exact Inline.S8R244J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job21.block.oscillation=Inline.S8R244J21.fee from by decide +kernel]
    exact Inline.S8R244J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job22.block.oscillation=Inline.S8R244J22.fee from by decide +kernel]
    exact Inline.S8R244J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job23.block.oscillation=Inline.S8R244J23.fee from by decide +kernel]
    exact Inline.S8R244J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job24.block.oscillation=Inline.S8R244J24.fee from by decide +kernel]
    exact Inline.S8R244J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job25.block.oscillation=Inline.S8R244J25.fee from by decide +kernel]
    exact Inline.S8R244J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job26.block.oscillation=Inline.S8R244J26.fee from by decide +kernel]
    exact Inline.S8R244J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job27.block.oscillation=Inline.S8R244J27.fee from by decide +kernel]
    exact Inline.S8R244J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job28.block.oscillation=Inline.S8R244J28.fee from by decide +kernel]
    exact Inline.S8R244J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job29.block.oscillation=Inline.S8R244J29.fee from by decide +kernel]
    exact Inline.S8R244J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job30.block.oscillation=Inline.S8R244J30.fee from by decide +kernel]
    exact Inline.S8R244J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job31.block.oscillation=Inline.S8R244J31.fee from by decide +kernel]
    exact Inline.S8R244J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job32.block.oscillation=Inline.S8R244J32.fee from by decide +kernel]
    exact Inline.S8R244J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job33.block.oscillation=Inline.S8R244J33.fee from by decide +kernel]
    exact Inline.S8R244J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job34.block.oscillation=Inline.S8R244J34.fee from by decide +kernel]
    exact Inline.S8R244J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job35.block.oscillation=Inline.S8R244J35.fee from by decide +kernel]
    exact Inline.S8R244J35.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job36.block.oscillation=Inline.S8R244J36.fee from by decide +kernel]
    exact Inline.S8R244J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job37.block.oscillation=Inline.S8R244J37.fee from by decide +kernel]
    exact Inline.S8R244J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job38.block.oscillation=Inline.S8R244J38.fee from by decide +kernel]
    exact Inline.S8R244J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job39.block.oscillation=Inline.S8R244J39.fee from by decide +kernel]
    exact Inline.S8R244J39.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job40.block.oscillation=Inline.S8R244J40.fee from by decide +kernel]
    exact Inline.S8R244J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job41.block.oscillation=Inline.S8R244J41.fee from by decide +kernel]
    exact Inline.S8R244J41.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job42.block.oscillation=Inline.S8R244J42.fee from by decide +kernel]
    exact Inline.S8R244J42.full pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded244.job43.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded244.job43.block.oscillation=Inline.S8R244J43.fee from by decide +kernel]
    exact Inline.S8R244J43.full pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R244Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R244Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R244Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R244Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J16
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job16
abbrev fee : ℚ := (7580399/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[16]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (244/1:ℚ) (3960125388888888888888895771/107114814814814814814815000:ℚ) (17033801/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (244/1:ℚ) (3960125388888888888888895771/107114814814814814814815000:ℚ) (17033801/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J16
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J17
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job17
abbrev fee : ℚ := (9108133/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (244/1:ℚ) (141331667833333333333333579031/3856133333333333333333340000:ℚ) (16791901/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (244/1:ℚ) (141331667833333333333333579031/3856133333333333333333340000:ℚ) (16791901/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J18
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job18
abbrev fee : ℚ := (1547423/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (244/1:ℚ) (69586674833333333333333454353/1928066666666666666666670000:ℚ) (2070003/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (244/1:ℚ) (69586674833333333333333454353/1928066666666666666666670000:ℚ) (2070003/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J19
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job19
abbrev fee : ℚ := (9318819/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (244/1:ℚ) (45980167833333333333333413327/1285377777777777777777780000:ℚ) (16337497/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (244/1:ℚ) (45980167833333333333333413327/1285377777777777777777780000:ℚ) (16337497/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J20
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job20
abbrev fee : ℚ := (9460093/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (244/1:ℚ) (17030615166666666666666696307/482016666666666666666667500:ℚ) (4030927/25000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (244/1:ℚ) (17030615166666666666666696307/482016666666666666666667500:ℚ) (4030927/25000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J21
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job21
abbrev fee : ℚ := (4826939/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (244/1:ℚ) (134549339166666666666666900931/3856133333333333333333340000:ℚ) (7959049/50000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (244/1:ℚ) (134549339166666666666666900931/3856133333333333333333340000:ℚ) (7959049/50000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J22
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job22
abbrev fee : ℚ := (7033143/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (244/1:ℚ) (21988047500000000000000038301/642688888888888888888890000:ℚ) (98251/625000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (244/1:ℚ) (21988047500000000000000038301/642688888888888888888890000:ℚ) (98251/625000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J23
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job23
abbrev fee : ℚ := (7484079/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (244/1:ℚ) (3494790022522522522522528613/104219819819819819819820000:ℚ) (3882357/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (244/1:ℚ) (3494790022522522522522528613/104219819819819819819820000:ℚ) (3882357/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J24
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job24
abbrev fee : ℚ := (4118567/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (244/1:ℚ) (31671544166666666666666721889/964033333333333333333335000:ℚ) (613819/4000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (244/1:ℚ) (31671544166666666666666721889/964033333333333333333335000:ℚ) (613819/4000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J25
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job25
abbrev fee : ℚ := (9594133/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (244/1:ℚ) (4595004537037037037037045053/142819753086419753086420000:ℚ) (15167909/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (244/1:ℚ) (4595004537037037037037045053/142819753086419753086420000:ℚ) (15167909/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J26
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job26
abbrev fee : ℚ := (5081371/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (244/1:ℚ) (60722034166666666666666772653/1928066666666666666666670000:ℚ) (937273/6250000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (244/1:ℚ) (60722034166666666666666772653/1928066666666666666666670000:ℚ) (937273/6250000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J27
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job27
abbrev fee : ℚ := (7303643/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (942720950833333333333334980073/30849066666666666666666720000:ℚ) (17390133/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (942720950833333333333334980073/30849066666666666666666720000:ℚ) (17390133/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J28
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job28
abbrev fee : ℚ := (835389/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (244/1:ℚ) (34138982129629629629629689299/1142558024691358024691360000:ℚ) (14611209/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (244/1:ℚ) (34138982129629629629629689299/1142558024691358024691360000:ℚ) (14611209/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J29
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job29
abbrev fee : ℚ := (2570671/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (911268300833333333333334926573/30849066666666666666666720000:ℚ) (10223501/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (911268300833333333333334926573/30849066666666666666666720000:ℚ) (10223501/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J30
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job30
abbrev fee : ℚ := (289711/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (900784084166666666666668242073/30849066666666666666666720000:ℚ) (10170481/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (900784084166666666666668242073/30849066666666666666666720000:ℚ) (10170481/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J31
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job31
abbrev fee : ℚ := (827693/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (244/1:ℚ) (296766622500000000000000519191/10283022222222222222222240000:ℚ) (10118277/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (244/1:ℚ) (296766622500000000000000519191/10283022222222222222222240000:ℚ) (10118277/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J32
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job32
abbrev fee : ℚ := (478073/1250000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (879815650833333333333334873073/30849066666666666666666720000:ℚ) (10066869/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (244/1:ℚ) (879815650833333333333334873073/30849066666666666666666720000:ℚ) (10066869/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J33
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job33
abbrev fee : ℚ := (4454567/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (869331434166666666666668188573/30849066666666666666666720000:ℚ) (10016237/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (869331434166666666666668188573/30849066666666666666666720000:ℚ) (10016237/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J34
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job34
abbrev fee : ℚ := (8854719/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (848363000833333333333334819573/30849066666666666666666720000:ℚ) (7047049/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (244/1:ℚ) (848363000833333333333334819573/30849066666666666666666720000:ℚ) (7047049/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J35
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job35
abbrev fee : ℚ := (9764711/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (244/1:ℚ) (832636675833333333333334792823/30849066666666666666666720000:ℚ) (12086513/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (244/1:ℚ) (832636675833333333333334792823/30849066666666666666666720000:ℚ) (12086513/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J36
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job36
abbrev fee : ℚ := (594697/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (244/1:ℚ) (792537355166666666666668057123/30849066666666666666666720000:ℚ) (979749/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (244/1:ℚ) (792537355166666666666668057123/30849066666666666666666720000:ℚ) (979749/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J37
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job37
abbrev fee : ℚ := (2826947/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (244/1:ℚ) (260684379500000000000000457541/10283022222222222222222240000:ℚ) (9750797/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (244/1:ℚ) (260684379500000000000000457541/10283022222222222222222240000:ℚ) (9750797/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J38
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job38
abbrev fee : ℚ := (3363613/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (244/1:ℚ) (771568921833333333333334688123/30849066666666666666666720000:ℚ) (1940953/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (244/1:ℚ) (771568921833333333333334688123/30849066666666666666666720000:ℚ) (1940953/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J39
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job39
abbrev fee : ℚ := (642559/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (244/1:ℚ) (255442271166666666666667115291/10283022222222222222222240000:ℚ) (683061/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (244/1:ℚ) (255442271166666666666667115291/10283022222222222222222240000:ℚ) (683061/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J40
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job40
abbrev fee : ℚ := (4372833/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (244/1:ℚ) (755842596833333333333334661373/30849066666666666666666720000:ℚ) (2409231/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (244/1:ℚ) (755842596833333333333334661373/30849066666666666666666720000:ℚ) (2409231/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J41
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job41
abbrev fee : ℚ := (5213109/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (244/1:ℚ) (745358380166666666666667976873/30849066666666666666666720000:ℚ) (9592479/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (244/1:ℚ) (745358380166666666666667976873/30849066666666666666666720000:ℚ) (9592479/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J42
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job42
abbrev fee : ℚ := (6218069/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (244/1:ℚ) (244958054500000000000000430791/10283022222222222222222240000:ℚ) (9548643/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (244/1:ℚ) (244958054500000000000000430791/10283022222222222222222240000:ℚ) (9548643/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J42
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J43
abbrev r := ClosedCusp.ActualS8Row240.row
abbrev job := ClosedCusp.ActualS8Row240.job43
abbrev fee : ℚ := (7419957/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row240.plan.jobs[43]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (244/1:ℚ) (724389946833333333333334607873/30849066666666666666666720000:ℚ) (9505403/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 41
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (724389946833333333333334607873/3849963520000000000000006656000:ℚ) (244/1:ℚ) (724389946833333333333334607873/30849066666666666666666720000:ℚ) (9505403/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R240J43
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R240Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded240.plan
abbrev r:=ClosedCusp.Funded240.r
def slots : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job16.block.oscillation=Inline.S8R240J16.fee from by decide +kernel]
    exact Inline.S8R240J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job17.block.oscillation=Inline.S8R240J17.fee from by decide +kernel]
    exact Inline.S8R240J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job18.block.oscillation=Inline.S8R240J18.fee from by decide +kernel]
    exact Inline.S8R240J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job19.block.oscillation=Inline.S8R240J19.fee from by decide +kernel]
    exact Inline.S8R240J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job20.block.oscillation=Inline.S8R240J20.fee from by decide +kernel]
    exact Inline.S8R240J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job21.block.oscillation=Inline.S8R240J21.fee from by decide +kernel]
    exact Inline.S8R240J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job22.block.oscillation=Inline.S8R240J22.fee from by decide +kernel]
    exact Inline.S8R240J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job23.block.oscillation=Inline.S8R240J23.fee from by decide +kernel]
    exact Inline.S8R240J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job24.block.oscillation=Inline.S8R240J24.fee from by decide +kernel]
    exact Inline.S8R240J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job25.block.oscillation=Inline.S8R240J25.fee from by decide +kernel]
    exact Inline.S8R240J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job26.block.oscillation=Inline.S8R240J26.fee from by decide +kernel]
    exact Inline.S8R240J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job27.block.oscillation=Inline.S8R240J27.fee from by decide +kernel]
    exact Inline.S8R240J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job28.block.oscillation=Inline.S8R240J28.fee from by decide +kernel]
    exact Inline.S8R240J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job29.block.oscillation=Inline.S8R240J29.fee from by decide +kernel]
    exact Inline.S8R240J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job30.block.oscillation=Inline.S8R240J30.fee from by decide +kernel]
    exact Inline.S8R240J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job31.block.oscillation=Inline.S8R240J31.fee from by decide +kernel]
    exact Inline.S8R240J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job32.block.oscillation=Inline.S8R240J32.fee from by decide +kernel]
    exact Inline.S8R240J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job33.block.oscillation=Inline.S8R240J33.fee from by decide +kernel]
    exact Inline.S8R240J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job34.block.oscillation=Inline.S8R240J34.fee from by decide +kernel]
    exact Inline.S8R240J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job35.block.oscillation=Inline.S8R240J35.fee from by decide +kernel]
    exact Inline.S8R240J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job36.block.oscillation=Inline.S8R240J36.fee from by decide +kernel]
    exact Inline.S8R240J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job37.block.oscillation=Inline.S8R240J37.fee from by decide +kernel]
    exact Inline.S8R240J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job38.block.oscillation=Inline.S8R240J38.fee from by decide +kernel]
    exact Inline.S8R240J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job39.block.oscillation=Inline.S8R240J39.fee from by decide +kernel]
    exact Inline.S8R240J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job40.block.oscillation=Inline.S8R240J40.fee from by decide +kernel]
    exact Inline.S8R240J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job41.block.oscillation=Inline.S8R240J41.fee from by decide +kernel]
    exact Inline.S8R240J41.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job42.block.oscillation=Inline.S8R240J42.fee from by decide +kernel]
    exact Inline.S8R240J42.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded240.job43.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded240.job43.block.oscillation=Inline.S8R240J43.fee from by decide +kernel]
    exact Inline.S8R240J43.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R240Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R240Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R240Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R240Funded
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J16
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job16
abbrev fee : ℚ := (434893/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[16]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (240/1:ℚ) (312849905722222222222222765909/8569185185185185185185200000:ℚ) (17033847/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3960125388888888888888895771/13367928888888888888888912000:ℚ) (3960125388888888888888895771/13367928888888888888888912000:ℚ) (240/1:ℚ) (312849905722222222222222765909/8569185185185185185185200000:ℚ) (17033847/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J16
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J17
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job17
abbrev fee : ℚ := (1042523/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[17]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (240/1:ℚ) (11165201758833333333333352743449/308490666666666666666667200000:ℚ) (2098993/12500000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (141331667833333333333333579031/481245440000000000000000832000:ℚ) (141331667833333333333333579031/481245440000000000000000832000:ℚ) (240/1:ℚ) (11165201758833333333333352743449/308490666666666666666667200000:ℚ) (2098993/12500000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J17
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J18
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job18
abbrev fee : ℚ := (4437221/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[18]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (240/1:ℚ) (5497347311833333333333342893887/154245333333333333333333600000:ℚ) (258751/1562500:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (69586674833333333333333454353/240622720000000000000000416000:ℚ) (69586674833333333333333454353/240622720000000000000000416000:ℚ) (240/1:ℚ) (5497347311833333333333342893887/154245333333333333333333600000:ℚ) (258751/1562500:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J18
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J19
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job19
abbrev fee : ℚ := (2665801/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[19]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (240/1:ℚ) (3632433258833333333333339652833/102830222222222222222222400000:ℚ) (3267507/20000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (45980167833333333333333413327/160415146666666666666666944000:ℚ) (45980167833333333333333413327/160415146666666666666666944000:ℚ) (240/1:ℚ) (3632433258833333333333339652833/102830222222222222222222400000:ℚ) (3267507/20000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J19
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J20
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job20
abbrev fee : ℚ := (2706017/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[20]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (240/1:ℚ) (1345418598166666666666669008253/38561333333333333333333400000:ℚ) (16123743/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (17030615166666666666666696307/60155680000000000000000104000:ℚ) (17030615166666666666666696307/60155680000000000000000104000:ℚ) (240/1:ℚ) (1345418598166666666666669008253/38561333333333333333333400000:ℚ) (16123743/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J20
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J21
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job21
abbrev fee : ℚ := (1104569/1000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[21]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (240/1:ℚ) (10629397794166666666666685173549/308490666666666666666667200000:ℚ) (15918131/100000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (10349949166666666666666684687/37018880000000000000000064000:ℚ) (10349949166666666666666684687/37018880000000000000000064000:ℚ) (240/1:ℚ) (10629397794166666666666685173549/308490666666666666666667200000:ℚ) (15918131/100000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J21
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J22
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job22
abbrev fee : ℚ := (4041853/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[22]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (240/1:ℚ) (1737055752500000000000003025779/51415111111111111111111200000:ℚ) (15720191/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (21988047500000000000000038301/80207573333333333333333472000:ℚ) (21988047500000000000000038301/80207573333333333333333472000:ℚ) (240/1:ℚ) (1737055752500000000000003025779/51415111111111111111111200000:ℚ) (15720191/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J22
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J23
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job23
abbrev fee : ℚ := (8601493/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[23]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (240/1:ℚ) (276088411779279279279279760427/8337585585585585585585600000:ℚ) (15529457/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (3519802779279279279279285413/13006633513513513513513536000:ℚ) (3494790022522522522522528613/13006633513513513513513536000:ℚ) (240/1:ℚ) (276088411779279279279279760427/8337585585585585585585600000:ℚ) (15529457/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J23
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J24
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job24
abbrev fee : ℚ := (9462109/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[24]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (240/1:ℚ) (2502051989166666666666671029231/77122666666666666666666800000:ℚ) (7672751/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (32134280166666666666666722689/120311360000000000000000208000:ℚ) (31671544166666666666666721889/120311360000000000000000208000:ℚ) (240/1:ℚ) (2502051989166666666666671029231/77122666666666666666666800000:ℚ) (7672751/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J24
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J25
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job25
abbrev fee : ℚ := (11002169/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[25]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (240/1:ℚ) (363005358425925925925926559187/11425580246913580246913600000:ℚ) (7583967/50000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (1565944919753086419753089151/5941301728395061728395072000:ℚ) (1531668179012345679012348351/5941301728395061728395072000:ℚ) (240/1:ℚ) (363005358425925925925926559187/11425580246913580246913600000:ℚ) (7583967/50000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J25
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J26
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job26
abbrev fee : ℚ := (581747/500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[26]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (240/1:ℚ) (4797040699166666666666675039587/154245333333333333333333600000:ℚ) (1874549/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (62341610166666666666666775453/240622720000000000000000416000:ℚ) (60722034166666666666666772653/240622720000000000000000416000:ℚ) (240/1:ℚ) (4797040699166666666666675039587/154245333333333333333333600000:ℚ) (1874549/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J26
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J27
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job27
abbrev fee : ℚ := (16621227/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[27]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (74474955115833333333333463425767/2467925333333333333333337600000:ℚ) (2173769/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (972336054833333333333335031273/3849963520000000000000006656000:ℚ) (942720950833333333333334980073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (74474955115833333333333463425767/2467925333333333333333337600000:ℚ) (2173769/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J27
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J28
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job28
abbrev fee : ℚ := (240639/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[28]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (240/1:ℚ) (2696979588240740740740745454621/91404641975308641975308800000:ℚ) (1461123/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (34138982129629629629629689299/142591241481481481481481728000:ℚ) (34138982129629629629629689299/142591241481481481481481728000:ℚ) (240/1:ℚ) (2696979588240740740740745454621/91404641975308641975308800000:ℚ) (1461123/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J28
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J29
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job29
abbrev fee : ℚ := (184551/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[29]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (71990195765833333333333459199267/2467925333333333333333337600000:ℚ) (1022353/10000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (911268300833333333333334926573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (71990195765833333333333459199267/2467925333333333333333337600000:ℚ) (1022353/10000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J29
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J30
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job30
abbrev fee : ℚ := (3317301/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[30]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (71161942649166666666666791123767/2467925333333333333333337600000:ℚ) (2542627/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (900784084166666666666668242073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (71161942649166666666666791123767/2467925333333333333333337600000:ℚ) (2542627/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J30
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J31
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job31
abbrev fee : ℚ := (3779197/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[31]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (240/1:ℚ) (23444563177500000000000041016089/822641777777777777777779200000:ℚ) (316197/3125000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (296766622500000000000000519191/1283321173333333333333335552000:ℚ) (240/1:ℚ) (23444563177500000000000041016089/822641777777777777777779200000:ℚ) (316197/3125000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J31
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J32
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job32
abbrev fee : ℚ := (1088151/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[32]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (69505436415833333333333454972767/2467925333333333333333337600000:ℚ) (2013379/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (879815650833333333333334873073/3849963520000000000000006656000:ℚ) (240/1:ℚ) (69505436415833333333333454972767/2467925333333333333333337600000:ℚ) (2013379/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J32
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J33
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job33
abbrev fee : ℚ := (5054989/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[33]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (68677183299166666666666786897267/2467925333333333333333337600000:ℚ) (10016263/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (869331434166666666666668188573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (68677183299166666666666786897267/2467925333333333333333337600000:ℚ) (10016263/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J33
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J34
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job34
abbrev fee : ℚ := (9994321/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[34]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (67020677065833333333333450746267/2467925333333333333333337600000:ℚ) (3523529/25000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (848363000833333333333334819573/3849963520000000000000006656000:ℚ) (240/1:ℚ) (67020677065833333333333450746267/2467925333333333333333337600000:ℚ) (3523529/25000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J34
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J35
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job35
abbrev fee : ℚ := (2196033/2000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[35]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (240/1:ℚ) (65778297390833333333333448633017/2467925333333333333333337600000:ℚ) (12086533/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (832636675833333333333334792823/3849963520000000000000006656000:ℚ) (240/1:ℚ) (65778297390833333333333448633017/2467925333333333333333337600000:ℚ) (12086533/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J35
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J36
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job36
abbrev fee : ℚ := (2717057/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[36]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (240/1:ℚ) (62610451058166666666666776512717/2467925333333333333333337600000:ℚ) (9797513/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (792537355166666666666668057123/3849963520000000000000006656000:ℚ) (240/1:ℚ) (62610451058166666666666776512717/2467925333333333333333337600000:ℚ) (9797513/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J36
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J37
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job37
abbrev fee : ℚ := (201339/625000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[37]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (240/1:ℚ) (20594065980500000000000036145739/822641777777777777777779200000:ℚ) (487541/5000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (260684379500000000000000457541/1283321173333333333333335552000:ℚ) (240/1:ℚ) (20594065980500000000000036145739/822641777777777777777779200000:ℚ) (487541/5000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J37
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J38
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job38
abbrev fee : ℚ := (956061/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[38]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (240/1:ℚ) (60953944824833333333333440361717/2467925333333333333333337600000:ℚ) (9704787/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (771568921833333333333334688123/3849963520000000000000006656000:ℚ) (240/1:ℚ) (60953944824833333333333440361717/2467925333333333333333337600000:ℚ) (9704787/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J38
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J39
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job39
abbrev fee : ℚ := (2918941/10000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[39]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (240/1:ℚ) (20179939422166666666666702107989/822641777777777777777779200000:ℚ) (6830641/100000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (255442271166666666666667115291/1283321173333333333333335552000:ℚ) (240/1:ℚ) (20179939422166666666666702107989/822641777777777777777779200000:ℚ) (6830641/100000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J39
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J40
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job40
abbrev fee : ℚ := (2477527/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[40]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (240/1:ℚ) (59711565149833333333333438248467/2467925333333333333333337600000:ℚ) (1927389/20000000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (755842596833333333333334661373/3849963520000000000000006656000:ℚ) (240/1:ℚ) (59711565149833333333333438248467/2467925333333333333333337600000:ℚ) (1927389/20000000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J40
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J41
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job41
abbrev fee : ℚ := (23577/40000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[41]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (240/1:ℚ) (58883312033166666666666770172967/2467925333333333333333337600000:ℚ) (3837/40000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (745358380166666666666667976873/3849963520000000000000006656000:ℚ) (240/1:ℚ) (58883312033166666666666770172967/2467925333333333333333337600000:ℚ) (3837/40000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J41
namespace PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J42
abbrev r := ClosedCusp.ActualS8Row237.row
abbrev job := ClosedCusp.ActualS8Row237.job42
abbrev fee : ℚ := (1753811/2500000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row237.plan.jobs[42]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (240/1:ℚ) (19351686305500000000000034032489/822641777777777777777779200000:ℚ) (1193583/12500000:ℚ) (5/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 40
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (18842927269230769230769263907/98717013333333333333333504000:ℚ) (18842927269230769230769263907/98717013333333333333333504000:ℚ) (240/1:ℚ) (19351686305500000000000034032489/822641777777777777777779200000:ℚ) (1193583/12500000:ℚ) (5/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.PackedS8.Inline.S8R237J42
end
namespace PrimeAlternative.SmoothSquares.PackedS8.R237Funded
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev plan:=ClosedCusp.Funded237.plan
abbrev r:=ClosedCusp.Funded237.r
def slots : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
private theorem covers : ∀ k:Fin plan.jobs.length,Uniform.square plan.jobs[k.val]=true → k.val∈slots := by decide +kernel
theorem squares (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (hb : plan.jobs[j]?=some b) (sq : Uniform.square b=true) : OscillationJob r b := by
  obtain ⟨len, _⟩ := List.getElem?_eq_some_iff.mp hb
  have mem : j∈slots := by
    apply covers ⟨j,len⟩
    rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
  simp only [slots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job16.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job16.block.oscillation=Inline.S8R237J16.fee from by decide +kernel]
    exact Inline.S8R237J16.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job17.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job17.block.oscillation=Inline.S8R237J17.fee from by decide +kernel]
    exact Inline.S8R237J17.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job18.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job18.block.oscillation=Inline.S8R237J18.fee from by decide +kernel]
    exact Inline.S8R237J18.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job19.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job19.block.oscillation=Inline.S8R237J19.fee from by decide +kernel]
    exact Inline.S8R237J19.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job20.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job20.block.oscillation=Inline.S8R237J20.fee from by decide +kernel]
    exact Inline.S8R237J20.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job21.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job21.block.oscillation=Inline.S8R237J21.fee from by decide +kernel]
    exact Inline.S8R237J21.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job22.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job22.block.oscillation=Inline.S8R237J22.fee from by decide +kernel]
    exact Inline.S8R237J22.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job23.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job23.block.oscillation=Inline.S8R237J23.fee from by decide +kernel]
    exact Inline.S8R237J23.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job24.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job24.block.oscillation=Inline.S8R237J24.fee from by decide +kernel]
    exact Inline.S8R237J24.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job25.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job25.block.oscillation=Inline.S8R237J25.fee from by decide +kernel]
    exact Inline.S8R237J25.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job26.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job26.block.oscillation=Inline.S8R237J26.fee from by decide +kernel]
    exact Inline.S8R237J26.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job27.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job27.block.oscillation=Inline.S8R237J27.fee from by decide +kernel]
    exact Inline.S8R237J27.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job28.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job28.block.oscillation=Inline.S8R237J28.fee from by decide +kernel]
    exact Inline.S8R237J28.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job29.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job29.block.oscillation=Inline.S8R237J29.fee from by decide +kernel]
    exact Inline.S8R237J29.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job30.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job30.block.oscillation=Inline.S8R237J30.fee from by decide +kernel]
    exact Inline.S8R237J30.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job31.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job31.block.oscillation=Inline.S8R237J31.fee from by decide +kernel]
    exact Inline.S8R237J31.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job32.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job32.block.oscillation=Inline.S8R237J32.fee from by decide +kernel]
    exact Inline.S8R237J32.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job33.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job33.block.oscillation=Inline.S8R237J33.fee from by decide +kernel]
    exact Inline.S8R237J33.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job34.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job34.block.oscillation=Inline.S8R237J34.fee from by decide +kernel]
    exact Inline.S8R237J34.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job35.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job35.block.oscillation=Inline.S8R237J35.fee from by decide +kernel]
    exact Inline.S8R237J35.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job36.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job36.block.oscillation=Inline.S8R237J36.fee from by decide +kernel]
    exact Inline.S8R237J36.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job37.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job37.block.oscillation=Inline.S8R237J37.fee from by decide +kernel]
    exact Inline.S8R237J37.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job38.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job38.block.oscillation=Inline.S8R237J38.fee from by decide +kernel]
    exact Inline.S8R237J38.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job39.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job39.block.oscillation=Inline.S8R237J39.fee from by decide +kernel]
    exact Inline.S8R237J39.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job40.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job40.block.oscillation=Inline.S8R237J40.fee from by decide +kernel]
    exact Inline.S8R237J40.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job41.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job41.block.oscillation=Inline.S8R237J41.fee from by decide +kernel]
    exact Inline.S8R237J41.paid pe n hn hc
  · rw [List.getElem?_eq_getElem (by decide +kernel)] at hb
    cases hb;intro n hn hc
    change _ ≤ r.unitMass n*(ClosedCusp.Funded237.job42.block.oscillation:ℝ)
    rw [show ClosedCusp.Funded237.job42.block.oscillation=Inline.S8R237J42.fee from by decide +kernel]
    exact Inline.S8R237J42.paid pe n hn hc
#print axioms squares
end PrimeAlternative.SmoothSquares.PackedS8.R237Funded
namespace PrimeAlternative.SmoothSquares.Flexible.R237Funded
abbrev squares := PrimeAlternative.SmoothSquares.PackedS8.R237Funded.squares
#print axioms squares
end PrimeAlternative.SmoothSquares.Flexible.R237Funded
