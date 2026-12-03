import S9High.S8Full130Fee1536
import S9High.S8Full130Fee1544
import S9High.S8Full130Fee1552
import S9High.S8Full130Fee1560
import S9High.S8Full130Fee1568
import S9High.S8Full130Fee1576
import S9High.S8Full130Fee1584
import S9High.S8Full130Fee1592
import S9High.S8Full130Fee1600
import S9High.S8Full130Fee1608
import S9High.S8Full130Fee1616
import S9High.S8Full130Fee1624
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1536 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1536) : PrimeHeightJob row job s := by
  simp only [front1536,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1536.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1544.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1552.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1560.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1568.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1576.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1584.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1592.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1600.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1608.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1616.paid pe
  subst s
  exact S8Full130Fee1624.paid pe
#print axioms paidfront1536
end ClosedCusp.S8Full130
