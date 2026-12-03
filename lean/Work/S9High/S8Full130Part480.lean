import S9High.S8Full130Fee480
import S9High.S8Full130Fee488
import S9High.S8Full130Fee496
import S9High.S8Full130Fee504
import S9High.S8Full130Fee512
import S9High.S8Full130Fee520
import S9High.S8Full130Fee528
import S9High.S8Full130Fee536
import S9High.S8Full130Fee544
import S9High.S8Full130Fee552
import S9High.S8Full130Fee560
import S9High.S8Full130Fee568
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront480 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front480) : PrimeHeightJob row job s := by
  simp only [front480,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee480.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee488.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee496.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee504.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee512.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee520.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee528.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee536.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee544.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee552.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee560.paid pe
  subst s
  exact S8Full130Fee568.paid pe
#print axioms paidfront480
end ClosedCusp.S8Full130
