import S9High.FlexTree
import S8.S8RawGeometry
import S9High.S8Full135Data
import S9High.S8Full135Fee96
import S9High.S8Full135Fee104
import S9High.S8Full135Fee112
import S9High.S8Full135Fee120
import S9High.S8Full135Fee128
import S9High.S8Full135Fee136
import S9High.S8Full135Fee144
import S9High.S8Full135Fee152
import S9High.S8Full135Fee160
import S9High.S8Full135Fee168
import S9High.S8Full135Fee176
import S9High.S8Full135Fee184
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Batch135
open S8Full135
theorem paidfront96 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front96) : PrimeHeightJob row job s := by
  simp only [front96,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full135Fee96.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee104.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee112.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee120.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee128.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee136.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee144.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee152.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee160.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee168.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee176.paid pe
  subst s
  exact S8Full135Fee184.paid pe

#print axioms paidfront96
end ClosedCusp.S8Batch135
