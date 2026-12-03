import Wheel.S8Grid140Cap1
namespace ClosedCusp.S8Grid140
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2144 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(149,32),(152,32),(156,33),(158,34),(162,35),(168,36),(169,37)]
theorem paid2144 : PrimeHeightJob row job cell2144 := by
  have inc : box2144 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2144.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2144 rfl (by decide +kernel) (by decide +kernel)
private def box2152 : List (ℕ×ℕ) := [(100,23),(110,24),(114,25),(120,26),(123,27),(128,28),(130,28),(133,29),(138,30)]
theorem paid2152 : PrimeHeightJob row job cell2152 := by
  have inc : box2152 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2152.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2152 rfl (by decide +kernel) (by decide +kernel)
private def box2160 : List (ℕ×ℕ) := [(84,20),(90,21),(94,22),(100,23),(102,24),(105,24),(109,24),(110,24),(114,25)]
theorem paid2160 : PrimeHeightJob row job cell2160 := by
  have inc : box2160 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2160.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2160 rfl (by decide +kernel) (by decide +kernel)
private def box2168 : List (ℕ×ℕ) := [(70,17),(76,18),(80,19),(84,20),(87,21),(90,21),(93,22)]
theorem paid2168 : PrimeHeightJob row job cell2168 := by
  have inc : box2168 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2168.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2168 rfl (by decide +kernel) (by decide +kernel)
private def box2176 : List (ℕ×ℕ) := [(56,14),(60,15),(66,16),(69,17),(70,17),(72,18),(74,18),(76,18),(77,19)]
theorem paid2176 : PrimeHeightJob row job cell2176 := by
  have inc : box2176 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2176.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2176 rfl (by decide +kernel) (by decide +kernel)
private def box2184 : List (ℕ×ℕ) := [(50,13),(56,14),(57,15),(59,15),(60,15),(61,16),(63,16)]
theorem paid2184 : PrimeHeightJob row job cell2184 := by
  have inc : box2184 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2184.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2184 rfl (by decide +kernel) (by decide +kernel)
private def box2192 : List (ℕ×ℕ) := [(42,11),(47,12),(48,12),(49,13),(50,13),(52,14)]
theorem paid2192 : PrimeHeightJob row job cell2192 := by
  have inc : box2192 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2192.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2192 rfl (by decide +kernel) (by decide +kernel)
private def box2200 : List (ℕ×ℕ) := [(32,9),(36,10),(39,11),(40,11),(41,11),(42,11)]
theorem paid2200 : PrimeHeightJob row job cell2200 := by
  have inc : box2200 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2200.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2200 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2200
end ClosedCusp.S8Grid140
