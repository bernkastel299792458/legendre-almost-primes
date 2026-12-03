import S9High.S8Full130Fee864
import S9High.S8Full130Fee872
import S9High.S8Full130Fee880
import S9High.S8Full130Fee888
import S9High.S8Full130Fee896
import S9High.S8Full130Fee904
import S9High.S8Full130Fee912
import S9High.S8Full130Fee920
import S9High.S8Full130Fee928
import S9High.S8Full130Fee936
import S9High.S8Full130Fee944
import S9High.S8Full130Fee952
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront864 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front864) : PrimeHeightJob row job s := by
  simp only [front864,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee864.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee872.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee880.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee888.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee896.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee904.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee912.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee920.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee928.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee936.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee944.paid pe
  subst s
  exact S8Full130Fee952.paid pe
#print axioms paidfront864
end ClosedCusp.S8Full130
