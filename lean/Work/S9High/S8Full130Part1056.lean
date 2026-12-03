import S9High.S8Full130Fee1056
import S9High.S8Full130Fee1064
import S9High.S8Full130Fee1072
import S9High.S8Full130Fee1080
import S9High.S8Full130Fee1088
import S9High.S8Full130Fee1096
import S9High.S8Full130Fee1104
import S9High.S8Full130Fee1112
import S9High.S8Full130Fee1120
import S9High.S8Full130Fee1128
import S9High.S8Full130Fee1136
import S9High.S8Full130Fee1144
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1056 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1056) : PrimeHeightJob row job s := by
  simp only [front1056,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1056.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1064.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1072.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1080.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1088.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1096.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1104.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1112.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1120.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1128.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1136.paid pe
  subst s
  exact S8Full130Fee1144.paid pe
#print axioms paidfront1056
end ClosedCusp.S8Full130
