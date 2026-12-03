import S9High.S8Full130Fee960
import S9High.S8Full130Fee968
import S9High.S8Full130Fee976
import S9High.S8Full130Fee984
import S9High.S8Full130Fee992
import S9High.S8Full130Fee1000
import S9High.S8Full130Fee1008
import S9High.S8Full130Fee1016
import S9High.S8Full130Fee1024
import S9High.S8Full130Fee1032
import S9High.S8Full130Fee1040
import S9High.S8Full130Fee1048
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront960 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front960) : PrimeHeightJob row job s := by
  simp only [front960,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee960.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee968.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee976.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee984.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee992.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1000.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1008.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1016.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1024.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1032.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1040.paid pe
  subst s
  exact S8Full130Fee1048.paid pe
#print axioms paidfront960
end ClosedCusp.S8Full130
