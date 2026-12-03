import PrimeAlternative.SmoothSquares.Flexible.Range
import S8.RealRows.ActualS8Row268
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.S8R268J54
abbrev r := ClosedCusp.ActualS8Row268.row
abbrev job := ClosedCusp.ActualS8Row268.job54
abbrev fee : ℚ := (655658429306623/1000000000000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row268.plan.jobs[54]?=some job := by rfl
theorem receipt : Flexible.Range.GE.check r adjusted (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) (272/1:ℚ) (3370429483666666666666672527179/77122666666666666666666800000:ℚ) (1799191/10000000:ℚ) (6/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 48
  exact Flexible.Range.GE.physical pe r row.1 row.2 adjusted (50304917666666666666666754137/160415146666666666666666944000:ℚ) (50304917666666666666666754137/160415146666666666666666944000:ℚ) (272/1:ℚ) (3370429483666666666666672527179/77122666666666666666666800000:ℚ) (1799191/10000000:ℚ) (6/1:ℚ) receipt
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.S8R268J54
end
