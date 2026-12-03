import S9High.S8Full130Fee0
import S9High.S8Full130Fee8
import S9High.S8Full130Fee16
import S9High.S8Full130Fee24
import S9High.S8Full130Fee32
import S9High.S8Full130Fee40
import S9High.S8Full130Fee48
import S9High.S8Full130Fee56
import S9High.S8Full130Fee64
import S9High.S8Full130Fee72
import S9High.S8Full130Fee80
import S9High.S8Full130Fee88
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront0 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front0) : PrimeHeightJob row job s := by
  simp only [front0,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee0.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee8.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee16.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee24.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee32.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee40.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee48.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee56.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee64.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee72.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee80.paid pe
  subst s
  exact S8Full130Fee88.paid pe
#print axioms paidfront0
end ClosedCusp.S8Full130
