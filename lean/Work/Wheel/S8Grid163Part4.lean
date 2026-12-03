import Wheel.S8Grid163Cap1
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2160 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(193,41),(196,41),(199,42),(202,43)]
theorem paid2160 : PrimeHeightJob row job cell2160 := by
  have inc : box2160 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2160.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2160 rfl (by decide +kernel) (by decide +kernel)
private def box2168 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(155,33),(156,33),(157,34),(158,34),(160,35),(162,35)]
theorem paid2168 : PrimeHeightJob row job cell2168 := by
  have inc : box2168 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2168.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2168 rfl (by decide +kernel) (by decide +kernel)
private def box2176 : List (ℕ×ℕ) := [(100,23),(110,24),(120,26),(124,27),(126,27),(128,28),(130,28)]
theorem paid2176 : PrimeHeightJob row job cell2176 := by
  have inc : box2176 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2176.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2176 rfl (by decide +kernel) (by decide +kernel)
private def box2184 : List (ℕ×ℕ) := [(80,19),(84,20),(90,21),(94,22),(100,23),(101,24),(102,24),(104,24)]
theorem paid2184 : PrimeHeightJob row job cell2184 := by
  have inc : box2184 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2184.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2184 rfl (by decide +kernel) (by decide +kernel)
private def box2192 : List (ℕ×ℕ) := [(66,16),(70,17),(76,18),(80,19),(81,20),(82,20),(83,20)]
theorem paid2192 : PrimeHeightJob row job cell2192 := by
  have inc : box2192 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2192.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2192 rfl (by decide +kernel) (by decide +kernel)
private def box2200 : List (ℕ×ℕ) := [(56,14),(60,15),(64,16),(65,16),(66,16),(67,17)]
theorem paid2200 : PrimeHeightJob row job cell2200 := by
  have inc : box2200 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2200.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2200 rfl (by decide +kernel) (by decide +kernel)
private def box2208 : List (ℕ×ℕ) := [(42,11),(48,12),(50,13),(52,14),(53,14)]
theorem paid2208 : PrimeHeightJob row job cell2208 := by
  have inc : box2208 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2208.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2208 rfl (by decide +kernel) (by decide +kernel)
private def box2216 : List (ℕ×ℕ) := [(36,10),(42,11),(43,12)]
theorem paid2216 : PrimeHeightJob row job cell2216 := by
  have inc : box2216 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2216.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 165 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2216 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2216
end ClosedCusp.S8Grid163
