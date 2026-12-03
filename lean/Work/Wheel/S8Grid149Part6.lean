import Wheel.S8Grid149Cap1
namespace ClosedCusp.S8Grid149
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2256 : List (ℕ×ℕ) := [(12,4)]
theorem paid2256 : PrimeHeightJob row job cell2256 := by
  have inc : box2256 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2256.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2256 rfl (by decide +kernel) (by decide +kernel)
private def box2264 : List (ℕ×ℕ) := [(8,3),(10,4)]
theorem paid2264 : PrimeHeightJob row job cell2264 := by
  have inc : box2264 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2264.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2264 rfl (by decide +kernel) (by decide +kernel)
private def box2272 : List (ℕ×ℕ) := [(8,3)]
theorem paid2272 : PrimeHeightJob row job cell2272 := by
  have inc : box2272 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2272.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2272 rfl (by decide +kernel) (by decide +kernel)
private def box2280 : List (ℕ×ℕ) := [(6,2),(7,3)]
theorem paid2280 : PrimeHeightJob row job cell2280 := by
  have inc : box2280 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2280.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2280 rfl (by decide +kernel) (by decide +kernel)
private def box2288 : List (ℕ×ℕ) := [(5,2),(6,2)]
theorem paid2288 : PrimeHeightJob row job cell2288 := by
  have inc : box2288 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2288.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2288 rfl (by decide +kernel) (by decide +kernel)
private def box2296 : List (ℕ×ℕ) := [(5,2)]
theorem paid2296 : PrimeHeightJob row job cell2296 := by
  have inc : box2296 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2296.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2296 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2296
end ClosedCusp.S8Grid149
