import Wheel.S8Grid140Cap1
namespace ClosedCusp.S8Grid140
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2080 : List (ℕ×ℕ) := [(560,105),(576,108),(594,110),(596,111),(608,113),(612,114),(620,115),(630,116),(634,117),(642,118),(650,120),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(699,129),(708,130),(714,131),(720,132),(726,133),(738,135),(744,136),(762,139),(779,143),(788,143),(812,148),(823,151)]
theorem paid2080 : PrimeHeightJob row job cell2080 := by
  have inc : box2080 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2080.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2080 rfl (by decide +kernel) (by decide +kernel)
private def box2088 : List (ℕ×ℕ) := [(462,88),(476,90),(482,92),(492,93),(506,95),(510,96),(518,98),(534,100),(546,102),(552,103),(554,104),(564,106),(566,107),(576,108),(577,109),(594,110),(596,111),(608,113),(620,115),(630,116),(640,118),(650,120),(672,124),(675,125)]
theorem paid2088 : PrimeHeightJob row job cell2088 := by
  have inc : box2088 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2088.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2088 rfl (by decide +kernel) (by decide +kernel)
private def box2096 : List (ℕ×ℕ) := [(390,74),(398,77),(410,78),(420,79),(422,80),(432,82),(438,83),(440,84),(446,85),(450,86),(452,87),(462,88),(470,89),(475,90),(476,90),(480,91),(482,92),(492,93),(500,94),(504,94),(518,98),(524,99),(526,100),(540,101),(553,104)]
theorem paid2096 : PrimeHeightJob row job cell2096 := by
  have inc : box2096 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2096.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2096 rfl (by decide +kernel) (by decide +kernel)
private def box2104 : List (ℕ×ℕ) := [(318,62),(330,64),(346,66),(350,67),(362,69),(372,71),(378,72),(380,73),(390,74),(392,75),(396,76),(398,77),(410,78),(412,79),(422,80),(426,81),(432,82),(440,84),(450,86),(454,88)]
theorem paid2104 : PrimeHeightJob row job cell2104 := by
  have inc : box2104 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2104.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2104 rfl (by decide +kernel) (by decide +kernel)
private def box2112 : List (ℕ×ℕ) := [(266,53),(272,55),(278,56),(288,57),(296,58),(300,59),(310,61),(318,62),(323,63),(324,63),(336,65),(339,66),(346,66),(355,69),(366,70),(372,71)]
theorem paid2112 : PrimeHeightJob row job cell2112 := by
  have inc : box2112 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2112.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2112 rfl (by decide +kernel) (by decide +kernel)
private def box2120 : List (ℕ×ℕ) := [(216,45),(218,46),(230,47),(240,48),(242,49),(246,50),(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(279,57),(288,57),(292,58),(304,60),(305,61)]
theorem paid2120 : PrimeHeightJob row job cell2120 := by
  have inc : box2120 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2120.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2120 rfl (by decide +kernel) (by decide +kernel)
private def box2128 : List (ℕ×ℕ) := [(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(218,46),(220,47),(230,47),(240,48),(242,49),(251,51)]
theorem paid2128 : PrimeHeightJob row job cell2128 := by
  have inc : box2128 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2128.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2128 rfl (by decide +kernel) (by decide +kernel)
private def box2136 : List (ℕ×ℕ) := [(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(181,38),(182,38),(186,39),(189,41),(196,41),(197,42),(206,43)]
theorem paid2136 : PrimeHeightJob row job cell2136 := by
  have inc : box2136 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2136.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2136 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2136
end ClosedCusp.S8Grid140
