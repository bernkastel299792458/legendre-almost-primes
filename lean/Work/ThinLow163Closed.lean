import ThinLow163Group0
import ThinLow163Group288
import ThinLow163Group728
import ThinLow163Group1296
import ThinLow163Group1584
import ThinLow163Group1872
import Wheel.S8Grid163Registration
namespace ClosedCusp.ThinLow163Closed
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 350000
set_option Elab.async false
open ThinLow163Plan
theorem frontPaid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front) : PrimeHeightJob row job s := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatten.mp hs
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThinLow163Group0.paid pe s hs
  · exact ThinLow163Group288.paid pe s hs
  · exact ThinLow163Group728.paid pe s hs
  · exact ThinLow163Group1296.paid pe s hs
  · exact ThinLow163Group1584.paid pe s hs
  · exact ThinLow163Group1872.paid pe s hs
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (on : row.Contains (logX n)) : Good n :=
  GrantRows.good pe row (S8RowBasis.mem 9) (goal (frontPaid pe) (fun s h => S8Grid163.paid s h)) n hn on
#print axioms good
end ClosedCusp.ThinLow163Closed
