import S9High.S8Full130Fee672
import S9High.S8Full130Fee680
import S9High.S8Full130Fee688
import S9High.S8Full130Fee696
import S9High.S8Full130Fee704
import S9High.S8Full130Fee712
import S9High.S8Full130Fee720
import S9High.S8Full130Fee728
import S9High.S8Full130Fee736
import S9High.S8Full130Fee744
import S9High.S8Full130Fee752
import S9High.S8Full130Fee760
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront672 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front672) : PrimeHeightJob row job s := by
  simp only [front672,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee672.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee680.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee688.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee696.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee704.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee712.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee720.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee728.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee736.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee744.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee752.paid pe
  subst s
  exact S8Full130Fee760.paid pe
#print axioms paidfront672
end ClosedCusp.S8Full130
