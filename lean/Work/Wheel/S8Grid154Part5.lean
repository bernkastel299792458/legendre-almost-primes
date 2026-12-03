import Wheel.S8Grid154Cap1
namespace ClosedCusp.S8Grid154
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2208 : List (ℕ×ℕ) := [(36,10),(42,11),(43,12),(44,12),(45,12),(46,12)]
theorem paid2208 : PrimeHeightJob row job cell2208 := by
  have inc : box2208 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2208.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2208 rfl (by decide +kernel) (by decide +kernel)
private def box2216 : List (ℕ×ℕ) := [(30,8),(32,9),(35,10),(36,10),(37,11)]
theorem paid2216 : PrimeHeightJob row job cell2216 := by
  have inc : box2216 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2216.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2216 rfl (by decide +kernel) (by decide +kernel)
private def box2224 : List (ℕ×ℕ) := [(26,7),(28,8),(29,8),(30,8)]
theorem paid2224 : PrimeHeightJob row job cell2224 := by
  have inc : box2224 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2224.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2224 rfl (by decide +kernel) (by decide +kernel)
private def box2232 : List (ℕ×ℕ) := [(20,6),(23,7),(24,7)]
theorem paid2232 : PrimeHeightJob row job cell2232 := by
  have inc : box2232 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2232.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2232 rfl (by decide +kernel) (by decide +kernel)
private def box2240 : List (ℕ×ℕ) := [(16,5),(19,6),(20,6)]
theorem paid2240 : PrimeHeightJob row job cell2240 := by
  have inc : box2240 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2240.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2240 rfl (by decide +kernel) (by decide +kernel)
private def box2248 : List (ℕ×ℕ) := [(12,4),(15,5),(16,5)]
theorem paid2248 : PrimeHeightJob row job cell2248 := by
  have inc : box2248 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2248.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2248 rfl (by decide +kernel) (by decide +kernel)
private def box2256 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem paid2256 : PrimeHeightJob row job cell2256 := by
  have inc : box2256 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2256.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2256 rfl (by decide +kernel) (by decide +kernel)
private def box2264 : List (ℕ×ℕ) := [(8,3),(10,4),(11,4)]
theorem paid2264 : PrimeHeightJob row job cell2264 := by
  have inc : box2264 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2264.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2264 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2264
end ClosedCusp.S8Grid154
