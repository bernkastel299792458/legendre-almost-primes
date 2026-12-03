import S9High.S8Full130Fee288
import S9High.S8Full130Fee296
import S9High.S8Full130Fee304
import S9High.S8Full130Fee312
import S9High.S8Full130Fee320
import S9High.S8Full130Fee328
import S9High.S8Full130Fee336
import S9High.S8Full130Fee344
import S9High.S8Full130Fee352
import S9High.S8Full130Fee360
import S9High.S8Full130Fee368
import S9High.S8Full130Fee376
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront288 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front288) : PrimeHeightJob row job s := by
  simp only [front288,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee288.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee296.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee304.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee312.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee320.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee328.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee336.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee344.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee352.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee360.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee368.paid pe
  subst s
  exact S8Full130Fee376.paid pe
#print axioms paidfront288
end ClosedCusp.S8Full130
