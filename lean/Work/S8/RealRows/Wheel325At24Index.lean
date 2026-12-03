import S8.RealRows.Remainder
import S8.RealRows.Wheel325At24
namespace ClosedCusp.HighWheel.Wheel325At24
open LegendreP2.Skeleton ActualS8Row325
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List (ℕ×ℕ) := [(148,0),(148,1),(149,0),(150,0),(150,1),(151,0),(152,0),(152,1),(153,0),(154,0),(154,1),(155,0)]
theorem indexed : HighRemainder.Heights row plan indices := by
  intro pair hp b s jb st
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | hp
  · have e : job148=b := Option.some.inj jb
    subst b
    change job148.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ148K0
  rcases hp with rfl | hp
  · have e : job148=b := Option.some.inj jb
    subst b
    change job148.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ148K1
  rcases hp with rfl | hp
  · have e : job149=b := Option.some.inj jb
    subst b
    change job149.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ149K0
  rcases hp with rfl | hp
  · have e : job150=b := Option.some.inj jb
    subst b
    change job150.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ150K0
  rcases hp with rfl | hp
  · have e : job150=b := Option.some.inj jb
    subst b
    change job150.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ150K1
  rcases hp with rfl | hp
  · have e : job151=b := Option.some.inj jb
    subst b
    change job151.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ151K0
  rcases hp with rfl | hp
  · have e : job152=b := Option.some.inj jb
    subst b
    change job152.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ152K0
  rcases hp with rfl | hp
  · have e : job152=b := Option.some.inj jb
    subst b
    change job152.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ152K1
  rcases hp with rfl | hp
  · have e : job153=b := Option.some.inj jb
    subst b
    change job153.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ153K0
  rcases hp with rfl | hp
  · have e : job154=b := Option.some.inj jb
    subst b
    change job154.block.steps[0]?=some s at st
    simpa only [st,Option.getD_some] using paidJ154K0
  rcases hp with rfl | hp
  · have e : job154=b := Option.some.inj jb
    subst b
    change job154.block.steps[1]?=some s at st
    simpa only [st,Option.getD_some] using paidJ154K1
  subst pair
  have e : job155=b := Option.some.inj jb
  subst b
  change job155.block.steps[0]?=some s at st
  simpa only [st,Option.getD_some] using paidJ155K0
#print axioms indexed
end ClosedCusp.HighWheel.Wheel325At24
