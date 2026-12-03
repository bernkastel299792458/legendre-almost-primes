import S8.RealRows.Wheel325At0Index
import S8.RealRows.Wheel325At12Index
import S8.RealRows.Wheel325At24Index
import S8.RealRows.Wheel325At36Index
namespace ClosedCusp.Wheel325All
open LegendreP2.Skeleton ActualS8Row325
set_option maxHeartbeats 0
def indices := [HighWheel.Wheel325At0.indices, HighWheel.Wheel325At12.indices, HighWheel.Wheel325At24.indices, HighWheel.Wheel325At36.indices].flatten
theorem paid : HighRemainder.Heights row plan indices := by
  intro i hi b s jb st
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact HighWheel.Wheel325At0.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.Wheel325At12.indexed i mem b s jb st
  rcases hg with rfl | hg
  · exact HighWheel.Wheel325At24.indexed i mem b s jb st
  subst g
  exact HighWheel.Wheel325At36.indexed i mem b s jb st
#print axioms paid
end ClosedCusp.Wheel325All
