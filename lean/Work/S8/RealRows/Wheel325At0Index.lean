import S8.RealRows.Remainder
import S8.RealRows.Wheel325At0
namespace ClosedCusp.HighWheel.Wheel325At0
open LegendreP2.Skeleton ActualS8Row325
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(132,1),(133,0),(134,0),(134,1),(135,0),(135,1),(136,0),(137,0),(137,1),(138,0),(139,0),(139,1)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job132=b := Option.some.inj jb
    subst b
    change job132.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ132K1
  rcases hp with rfl | hp
  · have e : job133=b := Option.some.inj jb
    subst b
    change job133.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ133K0
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K0
  rcases hp with rfl | hp
  · have e : job134=b := Option.some.inj jb
    subst b
    change job134.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ134K1
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K0
  rcases hp with rfl | hp
  · have e : job135=b := Option.some.inj jb
    subst b
    change job135.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ135K1
  rcases hp with rfl | hp
  · have e : job136=b := Option.some.inj jb
    subst b
    change job136.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ136K0
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K0
  rcases hp with rfl | hp
  · have e : job137=b := Option.some.inj jb
    subst b
    change job137.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ137K1
  rcases hp with rfl | hp
  · have e : job138=b := Option.some.inj jb
    subst b
    change job138.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ138K0
  rcases hp with rfl | hp
  · have e : job139=b := Option.some.inj jb
    subst b
    change job139.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ139K0
  subst pair
  have e : job139=b := Option.some.inj jb
  subst b
  change job139.block.steps[1]?=some s at st
  simpa only [st,Option.getD_some] using paidJ139K1
#print axioms indexed
end ClosedCusp.HighWheel.Wheel325At0
