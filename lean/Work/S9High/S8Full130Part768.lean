import S9High.S8Full130Fee768
import S9High.S8Full130Fee776
import S9High.S8Full130Fee784
import S9High.S8Full130Fee792
import S9High.S8Full130Fee800
import S9High.S8Full130Fee808
import S9High.S8Full130Fee816
import S9High.S8Full130Fee824
import S9High.S8Full130Fee832
import S9High.S8Full130Fee840
import S9High.S8Full130Fee848
import S9High.S8Full130Fee856
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront768 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front768) : PrimeHeightJob row job s := by
  simp only [front768,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee768.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee776.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee784.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee792.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee800.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee808.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee816.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee824.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee832.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee840.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee848.paid pe
  subst s
  exact S8Full130Fee856.paid pe
#print axioms paidfront768
end ClosedCusp.S8Full130
