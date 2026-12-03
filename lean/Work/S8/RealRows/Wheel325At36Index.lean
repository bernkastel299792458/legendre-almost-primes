import S8.RealRows.Remainder
import S8.RealRows.Wheel325At36
namespace ClosedCusp.HighWheel.Wheel325At36
open LegendreP2.Skeleton ActualS8Row325
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(156,0),(156,1),(157,0),(157,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K0
  rcases hp with rfl | hp
  · have e : job156=b := Option.some.inj jb
    subst b
    change job156.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ156K1
  rcases hp with rfl | hp
  · have e : job157=b := Option.some.inj jb
    subst b
    change job157.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ157K0
  subst pair
  have e : job157=b := Option.some.inj jb
  subst b
  change job157.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ157K1
#print axioms indexed
end ClosedCusp.HighWheel.Wheel325At36
