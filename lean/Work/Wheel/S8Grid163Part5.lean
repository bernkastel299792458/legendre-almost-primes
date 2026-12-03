import Wheel.S8Grid163Cap1
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2224 : List (ℕ×ℕ) := [(30,8),(32,9),(33,10),(34,10)]
theorem paid2224 : PrimeHeightJob row job cell2224 := by
  have inc : box2224 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2224.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2224 rfl (by decide +kernel) (by decide +kernel)
private def box2232 : List (ℕ×ℕ) := [(26,7),(27,8),(28,8)]
theorem paid2232 : PrimeHeightJob row job cell2232 := by
  have inc : box2232 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2232.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2232 rfl (by decide +kernel) (by decide +kernel)
private def box2240 : List (ℕ×ℕ) := [(20,6),(22,7)]
theorem paid2240 : PrimeHeightJob row job cell2240 := by
  have inc : box2240 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2240.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2240 rfl (by decide +kernel) (by decide +kernel)
private def box2248 : List (ℕ×ℕ) := [(16,5),(17,6),(18,6)]
theorem paid2248 : PrimeHeightJob row job cell2248 := by
  have inc : box2248 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2248.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2248 rfl (by decide +kernel) (by decide +kernel)
private def box2256 : List (ℕ×ℕ) := [(12,4),(14,5)]
theorem paid2256 : PrimeHeightJob row job cell2256 := by
  have inc : box2256 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2256.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2256 rfl (by decide +kernel) (by decide +kernel)
private def box2264 : List (ℕ×ℕ) := [(11,4),(12,4)]
theorem paid2264 : PrimeHeightJob row job cell2264 := by
  have inc : box2264 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2264.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2264 rfl (by decide +kernel) (by decide +kernel)
private def box2272 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem paid2272 : PrimeHeightJob row job cell2272 := by
  have inc : box2272 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2272.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2272 rfl (by decide +kernel) (by decide +kernel)
private def box2280 : List (ℕ×ℕ) := [(6,2),(7,3),(8,3)]
theorem paid2280 : PrimeHeightJob row job cell2280 := by
  have inc : box2280 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2280.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2280 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2280
end ClosedCusp.S8Grid163
