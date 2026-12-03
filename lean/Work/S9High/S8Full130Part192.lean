import S9High.S8Full130Fee192
import S9High.S8Full130Fee200
import S9High.S8Full130Fee208
import S9High.S8Full130Fee216
import S9High.S8Full130Fee224
import S9High.S8Full130Fee232
import S9High.S8Full130Fee240
import S9High.S8Full130Fee248
import S9High.S8Full130Fee256
import S9High.S8Full130Fee264
import S9High.S8Full130Fee272
import S9High.S8Full130Fee280
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront192 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front192) : PrimeHeightJob row job s := by
  simp only [front192,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee192.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee200.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee208.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee216.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee224.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee232.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee240.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee248.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee256.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee264.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee272.paid pe
  subst s
  exact S8Full130Fee280.paid pe
#print axioms paidfront192
end ClosedCusp.S8Full130
