import Wheel.S8Grid149Cap1
namespace ClosedCusp.S8Grid149
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2128 : List (ℕ×ℕ) := [(230,47),(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(290,58),(296,58),(300,59),(303,60),(310,61),(317,62),(324,63),(332,65)]
theorem paid2128 : PrimeHeightJob row job cell2128 := by
  have inc : box2128 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2128.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2128 rfl (by decide +kernel) (by decide +kernel)
private def box2136 : List (ℕ×ℕ) := [(188,40),(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(237,48),(242,49),(246,50),(247,51),(258,52),(260,52),(269,54)]
theorem paid2136 : PrimeHeightJob row job cell2136 := by
  have inc : box2136 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2136.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2136 rfl (by decide +kernel) (by decide +kernel)
private def box2144 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(182,38),(186,39),(188,40),(193,41),(196,41),(200,42),(201,43),(210,43),(216,45),(219,47)]
theorem paid2144 : PrimeHeightJob row job cell2144 := by
  have inc : box2144 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2144.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2144 rfl (by decide +kernel) (by decide +kernel)
private def box2152 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(164,36),(168,36),(171,37),(176,37),(178,38)]
theorem paid2152 : PrimeHeightJob row job cell2152 := by
  have inc : box2152 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2152.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2152 rfl (by decide +kernel) (by decide +kernel)
private def box2160 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(129,28),(130,28),(134,29),(136,29),(139,30),(144,31)]
theorem paid2160 : PrimeHeightJob row job cell2160 := by
  have inc : box2160 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2160.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2160 rfl (by decide +kernel) (by decide +kernel)
private def box2168 : List (ℕ×ℕ) := [(84,20),(90,21),(94,22),(100,23),(105,24),(109,24),(110,24),(113,25),(117,26)]
theorem paid2168 : PrimeHeightJob row job cell2168 := by
  have inc : box2168 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2168.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2168 rfl (by decide +kernel) (by decide +kernel)
private def box2176 : List (ℕ×ℕ) := [(70,17),(76,18),(80,19),(84,20),(86,21),(89,21),(90,21),(92,22),(94,22),(95,23)]
theorem paid2176 : PrimeHeightJob row job cell2176 := by
  have inc : box2176 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2176.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2176 rfl (by decide +kernel) (by decide +kernel)
private def box2184 : List (ℕ×ℕ) := [(56,14),(60,15),(66,16),(70,17),(73,18),(75,18),(76,18),(78,19)]
theorem paid2184 : PrimeHeightJob row job cell2184 := by
  have inc : box2184 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2184.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 154 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2184 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2184
end ClosedCusp.S8Grid149
