import Wheel.S8Grid130Cap1
namespace ClosedCusp.S8Grid130
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2080 : List (ℕ×ℕ) := [(378,72),(392,75),(410,78),(422,80),(426,81),(432,82),(438,83),(440,84),(446,85),(450,86),(452,87),(454,88),(462,88),(470,89),(476,90),(479,91),(480,91),(482,92),(504,94),(506,95),(518,98),(534,100)]
theorem paid2080 : PrimeHeightJob row job cell2080 := by
  have inc : box2080 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2080.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2080 rfl (by decide +kernel) (by decide +kernel)
private def box2088 : List (ℕ×ℕ) := [(304,60),(310,61),(318,62),(324,63),(330,64),(346,66),(354,68),(362,69),(366,70),(372,71),(378,72),(379,73),(380,73),(390,74),(392,75),(396,76),(398,77),(400,78),(410,78),(421,80),(422,80),(432,82),(440,84),(444,85)]
theorem paid2088 : PrimeHeightJob row job cell2088 := by
  have inc : box2088 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2088.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2088 rfl (by decide +kernel) (by decide +kernel)
private def box2096 : List (ℕ×ℕ) := [(260,52),(270,54),(278,56),(288,57),(296,58),(300,59),(310,61),(317,62),(318,62),(324,63),(333,65),(346,66),(351,68),(366,70),(369,71)]
theorem paid2096 : PrimeHeightJob row job cell2096 := by
  have inc : box2096 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2096.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2096 rfl (by decide +kernel) (by decide +kernel)
private def box2104 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(242,49),(252,51),(260,52),(265,53),(266,53),(270,54),(278,56),(292,58),(296,58),(307,61)]
theorem paid2104 : PrimeHeightJob row job cell2104 := by
  have inc : box2104 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2104.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2104 rfl (by decide +kernel) (by decide +kernel)
private def box2112 : List (ℕ×ℕ) := [(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46),(221,47),(230,47),(232,48),(242,49),(243,50),(255,52)]
theorem paid2112 : PrimeHeightJob row job cell2112 := by
  have inc : box2112 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2112.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2112 rfl (by decide +kernel) (by decide +kernel)
private def box2120 : List (ℕ×ℕ) := [(156,33),(158,34),(162,35),(168,36),(176,37),(182,38),(185,39),(186,39),(188,40),(194,41),(196,41),(203,43),(210,43),(212,44)]
theorem paid2120 : PrimeHeightJob row job cell2120 := by
  have inc : box2120 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2120.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2120 rfl (by decide +kernel) (by decide +kernel)
private def box2128 : List (ℕ×ℕ) := [(130,28),(136,29),(140,30),(146,31),(152,32),(155,33),(156,33),(158,34),(162,35),(168,36),(169,37),(176,37),(177,38)]
theorem paid2128 : PrimeHeightJob row job cell2128 := by
  have inc : box2128 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2128.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2128 rfl (by decide +kernel) (by decide +kernel)
private def box2136 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(129,28),(130,28),(135,29),(136,29),(140,30),(141,31),(146,31),(147,32)]
theorem paid2136 : PrimeHeightJob row job cell2136 := by
  have inc : box2136 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2136.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2136 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2136
end ClosedCusp.S8Grid130
