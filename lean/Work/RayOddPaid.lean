import RayOddCensus
import RSpan950_0
import RSpan950_3
import RSpan950_6
import RSpan950_9
import RSpan950_12
import RSpan950_15
namespace K1Next.Wide.RayOdd.Paid
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def indices : List ℕ := [0,1,2,3,4,5,6,78,79,80,81,82,83,84,85,86]
theorem before (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (mem : j∈indices) (n : ℕ) (hn : 1≤n)
    (hc : Ray.r.Contains (logX n)) (hi : logX n≤4300) : (Census.job j).model.paysOscillation Ray.r n (Census.job j).block := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tiles.RBridge950_0.before pe n hn hc hi
  · exact Tiles.RBridge950_1.before pe n hn hc hi
  · exact Tiles.RBridge950_2.before pe n hn hc hi
  · exact Tiles.RBridge950_3.before pe n hn hc hi
  · exact Tiles.RBridge950_4.before pe n hn hc hi
  · exact Tiles.RBridge950_5.before pe n hn hc hi
  · exact Tiles.RBridge950_6.before pe n hn hc hi
  · exact Tiles.RBridge950_78.before pe n hn hc hi
  · exact Tiles.RBridge950_79.before pe n hn hc hi
  · exact Tiles.RBridge950_80.before pe n hn hc hi
  · exact Tiles.RBridge950_81.before pe n hn hc hi
  · exact Tiles.RBridge950_82.before pe n hn hc hi
  · exact Tiles.RBridge950_83.before pe n hn hc hi
  · exact Tiles.RBridge950_84.before pe n hn hc hi
  · exact Tiles.RBridge950_85.before pe n hn hc hi
  · exact Tiles.RBridge950_86.before pe n hn hc hi
theorem allPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (mem : j∈indices) : OscillationJob Ray.r (Census.job j) := by
  have eq : indices=Census.rows.map (·.idx) := by decide +kernel
  intro n hn hc
  by_cases hi : logX n≤4300
  · exact before pe j mem n hn hc hi
  · rw [eq] at mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact Census.paid pe v hv n hn hc (le_of_not_ge hi)
#print axioms allPaid
end
end K1Next.Wide.RayOdd.Paid
