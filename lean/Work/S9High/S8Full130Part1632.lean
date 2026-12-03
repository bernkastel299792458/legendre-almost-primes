import S9High.S8Full130Fee1632
import S9High.S8Full130Fee1640
import S9High.S8Full130Fee1648
import S9High.S8Full130Fee1656
import S9High.S8Full130Fee1664
import S9High.S8Full130Fee1672
import S9High.S8Full130Fee1680
import S9High.S8Full130Fee1688
import S9High.S8Full130Fee1696
import S9High.S8Full130Fee1704
import S9High.S8Full130Fee1712
import S9High.S8Full130Fee1720
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1632 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1632) : PrimeHeightJob row job s := by
  simp only [front1632,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1632.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1640.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1648.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1656.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1664.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1672.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1680.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1688.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1696.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1704.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1712.paid pe
  subst s
  exact S8Full130Fee1720.paid pe
#print axioms paidfront1632
end ClosedCusp.S8Full130
