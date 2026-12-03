import S9High.FlexTree
import S8.S8RawGeometry
import S9High.S8Full135Data
import S9High.S8Full135Fee0
import S9High.S8Full135Fee8
import S9High.S8Full135Fee16
import S9High.S8Full135Fee24
import S9High.S8Full135Fee32
import S9High.S8Full135Fee40
import S9High.S8Full135Fee48
import S9High.S8Full135Fee56
import S9High.S8Full135Fee64
import S9High.S8Full135Fee72
import S9High.S8Full135Fee80
import S9High.S8Full135Fee88
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Batch135
open S8Full135
theorem paidfront0 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front0) : PrimeHeightJob row job s := by
  simp only [front0,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full135Fee0.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee8.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee16.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee24.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee32.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee40.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee48.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee56.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee64.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee72.paid pe
  rcases hs with rfl | hs
  · exact S8Full135Fee80.paid pe
  subst s
  exact S8Full135Fee88.paid pe

#print axioms paidfront0
end ClosedCusp.S8Batch135
