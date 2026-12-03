import Wheel.S8Grid135Cap1
namespace ClosedCusp.S8Grid135
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2096 : List (ℕ×ℕ) := [(310,61),(318,62),(330,64),(346,66),(350,67),(362,69),(372,71),(378,72),(380,73),(388,74),(390,74),(392,75),(396,76),(398,77),(408,78),(410,78),(422,80),(426,81),(430,82),(432,82),(440,84),(450,86),(452,87)]
theorem paid2096 : PrimeHeightJob row job cell2096 := by
  have inc : box2096 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2096.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2096 rfl (by decide +kernel) (by decide +kernel)
private def box2104 : List (ℕ×ℕ) := [(266,53),(272,55),(278,56),(288,57),(296,58),(300,59),(304,60),(310,61),(318,62),(322,63),(330,64),(336,65),(338,66),(346,66),(354,68),(355,69),(366,70),(373,72)]
theorem paid2104 : PrimeHeightJob row job cell2104 := by
  have inc : box2104 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2104.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2104 rfl (by decide +kernel) (by decide +kernel)
private def box2112 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(242,49),(252,51),(260,52),(266,53),(268,54),(270,54),(272,55),(278,56),(280,57),(288,57),(294,58),(304,60),(308,61)]
theorem paid2112 : PrimeHeightJob row job cell2112 := by
  have inc : box2112 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2112.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2112 rfl (by decide +kernel) (by decide +kernel)
private def box2120 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46),(222,47),(230,47),(232,48),(242,49),(243,50),(255,52)]
theorem paid2120 : PrimeHeightJob row job cell2120 := by
  have inc : box2120 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2120.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2120 rfl (by decide +kernel) (by decide +kernel)
private def box2128 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(182,38),(184,39),(186,39),(188,40),(193,41),(196,41),(201,43),(210,43)]
theorem paid2128 : PrimeHeightJob row job cell2128 := by
  have inc : box2128 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2128.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2128 rfl (by decide +kernel) (by decide +kernel)
private def box2136 : List (ℕ×ℕ) := [(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(153,33),(156,33),(158,34),(160,35),(162,35),(167,36),(168,36),(174,37)]
theorem paid2136 : PrimeHeightJob row job cell2136 := by
  have inc : box2136 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2136.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2136 rfl (by decide +kernel) (by decide +kernel)
private def box2144 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(127,28),(130,28),(132,29),(136,29),(138,30),(144,31)]
theorem paid2144 : PrimeHeightJob row job cell2144 := by
  have inc : box2144 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2144.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2144 rfl (by decide +kernel) (by decide +kernel)
private def box2152 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(106,24),(110,24),(114,25),(119,26)]
theorem paid2152 : PrimeHeightJob row job cell2152 := by
  have inc : box2152 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2152.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2152 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2152
end ClosedCusp.S8Grid135
