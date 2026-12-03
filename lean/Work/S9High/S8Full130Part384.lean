import S9High.S8Full130Fee384
import S9High.S8Full130Fee392
import S9High.S8Full130Fee400
import S9High.S8Full130Fee408
import S9High.S8Full130Fee416
import S9High.S8Full130Fee424
import S9High.S8Full130Fee432
import S9High.S8Full130Fee440
import S9High.S8Full130Fee448
import S9High.S8Full130Fee456
import S9High.S8Full130Fee464
import S9High.S8Full130Fee472
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront384 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front384) : PrimeHeightJob row job s := by
  simp only [front384,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee384.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee392.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee400.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee408.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee416.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee424.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee432.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee440.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee448.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee456.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee464.paid pe
  subst s
  exact S8Full130Fee472.paid pe
#print axioms paidfront384
end ClosedCusp.S8Full130
