import S9High.S8Full130Fee1344
import S9High.S8Full130Fee1352
import S9High.S8Full130Fee1360
import S9High.S8Full130Fee1368
import S9High.S8Full130Fee1376
import S9High.S8Full130Fee1384
import S9High.S8Full130Fee1392
import S9High.S8Full130Fee1400
import S9High.S8Full130Fee1408
import S9High.S8Full130Fee1416
import S9High.S8Full130Fee1424
import S9High.S8Full130Fee1432
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1344 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1344) : PrimeHeightJob row job s := by
  simp only [front1344,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1344.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1352.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1360.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1368.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1376.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1384.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1392.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1400.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1408.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1416.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1424.paid pe
  subst s
  exact S8Full130Fee1432.paid pe
#print axioms paidfront1344
end ClosedCusp.S8Full130
