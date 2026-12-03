import Wheel.S8Grid149Cap1
namespace ClosedCusp.S8Grid149
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2192 : List (ℕ×ℕ) := [(48,12),(50,13),(56,14),(57,15),(59,15),(60,15),(61,16),(63,16)]
theorem paid2192 : PrimeHeightJob row job cell2192 := by
  have inc : box2192 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2192.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2192 rfl (by decide +kernel) (by decide +kernel)
private def box2200 : List (ℕ×ℕ) := [(42,11),(47,12),(48,12),(50,13),(51,14)]
theorem paid2200 : PrimeHeightJob row job cell2200 := by
  have inc : box2200 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2200.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2200 rfl (by decide +kernel) (by decide +kernel)
private def box2208 : List (ℕ×ℕ) := [(32,9),(36,10),(38,11),(40,11),(41,11),(42,11)]
theorem paid2208 : PrimeHeightJob row job cell2208 := by
  have inc : box2208 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2208.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2208 rfl (by decide +kernel) (by decide +kernel)
private def box2216 : List (ℕ×ℕ) := [(26,7),(30,8),(31,9),(32,9),(33,10),(34,10)]
theorem paid2216 : PrimeHeightJob row job cell2216 := by
  have inc : box2216 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2216.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2216 rfl (by decide +kernel) (by decide +kernel)
private def box2224 : List (ℕ×ℕ) := [(26,7),(27,8),(28,8)]
theorem paid2224 : PrimeHeightJob row job cell2224 := by
  have inc : box2224 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2224.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2224 rfl (by decide +kernel) (by decide +kernel)
private def box2232 : List (ℕ×ℕ) := [(20,6),(21,7),(22,7),(23,7)]
theorem paid2232 : PrimeHeightJob row job cell2232 := by
  have inc : box2232 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2232.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2232 rfl (by decide +kernel) (by decide +kernel)
private def box2240 : List (ℕ×ℕ) := [(16,5),(17,6),(18,6)]
theorem paid2240 : PrimeHeightJob row job cell2240 := by
  have inc : box2240 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2240.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2240 rfl (by decide +kernel) (by decide +kernel)
private def box2248 : List (ℕ×ℕ) := [(12,4),(14,5),(15,5)]
theorem paid2248 : PrimeHeightJob row job cell2248 := by
  have inc : box2248 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2248.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2248 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2248
end ClosedCusp.S8Grid149
