import S8.RealRows.Remainder
import S8.RealRows.Wheel325At12
namespace ClosedCusp.HighWheel.Wheel325At12
open LegendreP2.Skeleton ActualS8Row325
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(140,0),(141,0),(141,1),(142,0),(143,0),(143,1),(144,0),(145,0),(145,1),(146,0),(146,1),(147,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job140=b := Option.some.inj jb
    subst b
    change job140.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ140K0
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K0
  rcases hp with rfl | hp
  · have e : job141=b := Option.some.inj jb
    subst b
    change job141.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ141K1
  rcases hp with rfl | hp
  · have e : job142=b := Option.some.inj jb
    subst b
    change job142.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ142K0
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K0
  rcases hp with rfl | hp
  · have e : job143=b := Option.some.inj jb
    subst b
    change job143.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ143K1
  rcases hp with rfl | hp
  · have e : job144=b := Option.some.inj jb
    subst b
    change job144.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ144K0
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K0
  rcases hp with rfl | hp
  · have e : job145=b := Option.some.inj jb
    subst b
    change job145.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ145K1
  rcases hp with rfl | hp
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K0
  rcases hp with rfl | hp
  · have e : job146=b := Option.some.inj jb
    subst b
    change job146.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ146K1
  subst pair
  have e : job147=b := Option.some.inj jb
  subst b
  change job147.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ147K0
#print axioms indexed
end ClosedCusp.HighWheel.Wheel325At12
