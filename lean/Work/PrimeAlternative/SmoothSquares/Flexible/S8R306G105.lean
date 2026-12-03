import PrimeAlternative.SmoothSquares.Direct
import S8.RealRows.ActualS8Row306
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
noncomputable section
namespace PrimeAlternative.SmoothSquares.Flexible.S8R306J105
abbrev r := ClosedCusp.ActualS8Row306.row
abbrev job := ClosedCusp.ActualS8Row306.job105
abbrev fee : ℚ := (5117841/5000000000:ℚ)
abbrev adjusted : OuterBlock := {job.block with oscillation:=fee}
theorem original : job.model=.square (120328928333333333333333551897/962490880000000000000001664000:ℚ) (120328928333333333333333551897/962490880000000000000001664000:ℚ) 1 := by decide +kernel
theorem member : ClosedCusp.ActualS8Row306.plan.jobs[105]?=some job := by rfl
def prof : MovingLcm.Profile := ⟨#[
  (1,(17757293/50000000:ℚ)),
  (1,(134937543/100000000:ℚ)),
  (2,(38765681/12500000:ℚ)),
  (2,(304685919/50000000:ℚ)),
  (2,(70188579/6250000:ℚ)),
  (2,(1993041021/100000000:ℚ)),
  (2,(138442083/4000000:ℚ)),
  (2,(1186532451/20000000:ℚ)),
  (4,(951214583/10000000:ℚ)),
  (4,(7382128571/50000000:ℚ)),
  (4,(1428391517/6250000:ℚ)),
  (4,(551892503/1562500:ℚ)),
  (4,(54688099667/100000000:ℚ)),
  (4,(1690134831/2000000:ℚ)),
  (4,(130455340227/100000000:ℚ)),
  (4,(100644219289/50000000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ)),
  (0,(8103740439/3125000:ℚ))],(8103740439/3125000:ℚ)⟩
theorem receipt : Direct.finiteCheck prof 3 r adjusted (120328928333333333333333551897/962490880000000000000001664000:ℚ) (120328928333333333333333551897/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2045591781666666666666670382249/102830222222222222222222400000:ℚ) (6540497/100000000:ℚ) (15/1:ℚ)=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : OnRow r fun n=>job.model.paysOscillation r n adjusted := by
  rw [original]
  have row:=ClosedCusp.S8RowBasis.geometry 52
  intro n hn hc
  have lower : (((306/1:ℚ)):ℝ) ≤ logX n := by rw [←show r.lo=(306/1:ℚ) from by decide +kernel];exact hc.1
  have upper : logX n ≤ (((325/1:ℚ)):ℝ) := hc.2 _ (by decide +kernel)
  exact Direct.finite_physical prof 3 pe r row.1 row.2 adjusted (120328928333333333333333551897/962490880000000000000001664000:ℚ) (120328928333333333333333551897/962490880000000000000001664000:ℚ) (306/1:ℚ) (325/1:ℚ) (2045591781666666666666670382249/102830222222222222222222400000:ℚ) (6540497/100000000:ℚ) (15/1:ℚ) receipt n hn hc lower upper
#print axioms paid
end PrimeAlternative.SmoothSquares.Flexible.S8R306J105
end
