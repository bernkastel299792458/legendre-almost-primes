import Wheel.S8Grid154Cap1
namespace ClosedCusp.S8Grid154
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2144 : List (ℕ×ℕ) := [(182,38),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46),(226,47),(230,47),(234,48),(242,49),(250,51)]
theorem paid2144 : PrimeHeightJob row job cell2144 := by
  have inc : box2144 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2144.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2144 rfl (by decide +kernel) (by decide +kernel)
private def box2152 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(182,38),(184,39),(186,39),(190,41),(196,41),(202,43)]
theorem paid2152 : PrimeHeightJob row job cell2152 := by
  have inc : box2152 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2152.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2152 rfl (by decide +kernel) (by decide +kernel)
private def box2160 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(149,32),(152,32),(154,33),(156,33),(158,34),(162,35),(163,36)]
theorem paid2160 : PrimeHeightJob row job cell2160 := by
  have inc : box2160 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2160.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2160 rfl (by decide +kernel) (by decide +kernel)
private def box2168 : List (ℕ×ℕ) := [(100,23),(110,24),(120,26),(121,27),(124,27),(128,28),(130,28),(132,29)]
theorem paid2168 : PrimeHeightJob row job cell2168 := by
  have inc : box2168 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2168.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2168 rfl (by decide +kernel) (by decide +kernel)
private def box2176 : List (ℕ×ℕ) := [(80,19),(84,20),(90,21),(94,22),(98,23),(100,23),(101,24),(104,24),(107,24)]
theorem paid2176 : PrimeHeightJob row job cell2176 := by
  have inc : box2176 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2176.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2176 rfl (by decide +kernel) (by decide +kernel)
private def box2184 : List (ℕ×ℕ) := [(66,16),(70,17),(76,18),(80,19),(82,20),(84,20),(86,21)]
theorem paid2184 : PrimeHeightJob row job cell2184 := by
  have inc : box2184 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2184.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2184 rfl (by decide +kernel) (by decide +kernel)
private def box2192 : List (ℕ×ℕ) := [(56,14),(60,15),(65,16),(66,16),(68,17),(70,17)]
theorem paid2192 : PrimeHeightJob row job cell2192 := by
  have inc : box2192 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2192.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2192 rfl (by decide +kernel) (by decide +kernel)
private def box2200 : List (ℕ×ℕ) := [(42,11),(48,12),(50,13),(53,14),(54,14),(55,14),(56,14)]
theorem paid2200 : PrimeHeightJob row job cell2200 := by
  have inc : box2200 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2200.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 158 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2200 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2200
end ClosedCusp.S8Grid154
