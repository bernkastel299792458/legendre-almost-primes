import S9High.S8Full130Fee1152
import S9High.S8Full130Fee1160
import S9High.S8Full130Fee1168
import S9High.S8Full130Fee1176
import S9High.S8Full130Fee1184
import S9High.S8Full130Fee1192
import S9High.S8Full130Fee1200
import S9High.S8Full130Fee1208
import S9High.S8Full130Fee1216
import S9High.S8Full130Fee1224
import S9High.S8Full130Fee1232
import S9High.S8Full130Fee1240
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1152 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1152) : PrimeHeightJob row job s := by
  simp only [front1152,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1152.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1160.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1168.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1176.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1184.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1192.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1200.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1208.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1216.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1224.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1232.paid pe
  subst s
  exact S8Full130Fee1240.paid pe
#print axioms paidfront1152
end ClosedCusp.S8Full130
