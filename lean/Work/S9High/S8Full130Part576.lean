import S9High.S8Full130Fee576
import S9High.S8Full130Fee584
import S9High.S8Full130Fee592
import S9High.S8Full130Fee600
import S9High.S8Full130Fee608
import S9High.S8Full130Fee616
import S9High.S8Full130Fee624
import S9High.S8Full130Fee632
import S9High.S8Full130Fee640
import S9High.S8Full130Fee648
import S9High.S8Full130Fee656
import S9High.S8Full130Fee664
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront576 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front576) : PrimeHeightJob row job s := by
  simp only [front576,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee576.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee584.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee592.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee600.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee608.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee616.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee624.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee632.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee640.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee648.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee656.paid pe
  subst s
  exact S8Full130Fee664.paid pe
#print axioms paidfront576
end ClosedCusp.S8Full130
