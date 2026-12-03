import S9High.S8Full130Fee96
import S9High.S8Full130Fee104
import S9High.S8Full130Fee112
import S9High.S8Full130Fee120
import S9High.S8Full130Fee128
import S9High.S8Full130Fee136
import S9High.S8Full130Fee144
import S9High.S8Full130Fee152
import S9High.S8Full130Fee160
import S9High.S8Full130Fee168
import S9High.S8Full130Fee176
import S9High.S8Full130Fee184
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront96 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front96) : PrimeHeightJob row job s := by
  simp only [front96,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee96.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee104.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee112.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee120.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee128.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee136.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee144.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee152.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee160.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee168.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee176.paid pe
  subst s
  exact S8Full130Fee184.paid pe
#print axioms paidfront96
end ClosedCusp.S8Full130
