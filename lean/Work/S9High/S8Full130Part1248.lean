import S9High.S8Full130Fee1248
import S9High.S8Full130Fee1256
import S9High.S8Full130Fee1264
import S9High.S8Full130Fee1272
import S9High.S8Full130Fee1280
import S9High.S8Full130Fee1288
import S9High.S8Full130Fee1296
import S9High.S8Full130Fee1304
import S9High.S8Full130Fee1312
import S9High.S8Full130Fee1320
import S9High.S8Full130Fee1328
import S9High.S8Full130Fee1336
import S9High.S8Full130Data
namespace ClosedCusp.S8Full130
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paidfront1248 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1248) : PrimeHeightJob row job s := by
  simp only [front1248,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact S8Full130Fee1248.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1256.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1264.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1272.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1280.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1288.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1296.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1304.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1312.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1320.paid pe
  rcases hs with rfl | hs
  · exact S8Full130Fee1328.paid pe
  subst s
  exact S8Full130Fee1336.paid pe
#print axioms paidfront1248
end ClosedCusp.S8Full130
