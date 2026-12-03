import S9High.S8Full130Fee1440
import S9High.S8Full130Fee1448
import S9High.S8Full130Fee1456
import S9High.S8Full130Fee1464
import S9High.S8Full130Fee1472
import S9High.S8Full130Fee1480
import S9High.S8Full130Fee1488
import S9High.S8Full130Fee1496
import S9High.S8Full130Fee1504
import S9High.S8Full130Fee1512
import S9High.S8Full130Fee1520
import S9High.S8Full130Fee1528
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1440 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1440) : PrimeHeightJob row job s := by
  simp only [front1440,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1440.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1448.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1456.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1464.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1472.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1480.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1488.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1496.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1504.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1512.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1520.paid pe
  subst s
  exact S8Full130Fee1528.paid pe
#print axioms paidfront1440
end ClosedCusp.S8Full130
