import S9High.S8Full130Fee1728
import S9High.S8Full130Fee1736
import S9High.S8Full130Fee1744
import S9High.S8Full130Fee1752
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1728 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1728) : PrimeHeightJob row job s := by
  simp only [front1728,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1728.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1736.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1744.paid pe
  subst s
  exact S8Full130Fee1752.paid pe
#print axioms paidfront1728
end ClosedCusp.S8Full130
