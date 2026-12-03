import Wheel.S8Grid140Cap1
namespace ClosedCusp.S8Grid140
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2016 : List (ℕ×ℕ) := [(2582,436),(2630,445),(2686,454),(2740,462),(2746,463),(2780,468),(2820,474),(2826,475),(2882,483),(2910,486),(2934,489),(2952,493),(2982,496),(3002,502),(3024,505),(3084,512),(3110,517),(3116,518),(3140,523),(3150,524),(3162,529),(3180,531),(3182,532),(3204,534),(3216,537),(3222,538),(3236,539),(3246,541),(3276,544),(3278,545),(3281,546),(3290,548),(3324,551),(3348,558),(3354,559),(3360,560),(3394,564),(3416,567),(3438,570),(3458,574),(3510,578),(3511,579),(3512,579),(3572,590),(3618,595),(3648,600),(3736,613),(3757,617),(3840,628),(3960,645),(4021,658)]
theorem paid2016 : PrimeHeightJob row job cell2016 := by
  have inc : box2016 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2016.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2016 rfl (by decide +kernel) (by decide +kernel)
private def box2024 : List (ℕ×ℕ) := [(2126,366),(2172,373),(2226,381),(2274,387),(2296,390),(2326,395),(2370,402),(2380,404),(2430,409),(2450,413),(2456,415),(2476,418),(2502,426),(2532,430),(2536,431),(2556,433),(2568,435),(2582,436),(2586,437),(2602,441),(2618,444),(2630,445),(2636,446),(2640,447),(2670,451),(2680,453),(2694,456),(2704,458),(2712,458),(2722,460),(2740,462),(2762,465),(2802,471),(2808,472),(2846,479),(2889,484),(2892,484),(2910,486),(2982,496),(2986,498),(3056,509),(3086,513),(3136,522),(3210,535),(3290,548),(3297,549)]
theorem paid2024 : PrimeHeightJob row job cell2024 := by
  have inc : box2024 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2024.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2024 rfl (by decide +kernel) (by decide +kernel)
private def box2032 : List (ℕ×ℕ) := [(1764,308),(1806,315),(1832,322),(1866,325),(1876,327),(1892,330),(1932,335),(1966,342),(1970,343),(1988,345),(2000,348),(2004,349),(2016,351),(2034,354),(2036,355),(2060,357),(2076,360),(2086,361),(2100,362),(2102,363),(2120,365),(2126,366),(2132,367),(2148,369),(2172,373),(2178,374),(2186,375),(2194,377),(2202,379),(2226,381),(2229,382),(2246,383),(2284,388),(2296,390),(2310,391),(2370,402),(2376,403),(2377,404),(2444,412),(2466,417),(2496,425),(2535,431),(2562,434),(2636,446),(2704,458)]
theorem paid2032 : PrimeHeightJob row job cell2032 := by
  have inc : box2032 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2032.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2032 rfl (by decide +kernel) (by decide +kernel)
private def box2040 : List (ℕ×ℕ) := [(1482,258),(1535,267),(1538,272),(1562,276),(1568,278),(1584,281),(1606,284),(1610,285),(1630,287),(1650,289),(1652,290),(1662,291),(1682,294),(1696,297),(1722,300),(1726,301),(1730,302),(1750,305),(1756,306),(1760,307),(1772,310),(1784,313),(1802,314),(1806,315),(1824,319),(1830,321),(1832,322),(1837,323),(1854,324),(1866,325),(1872,326),(1876,327),(1896,331),(1922,334),(1932,335),(1956,339),(1962,341),(1966,342),(1994,347),(2010,350),(2020,352),(2060,357),(2064,358),(2083,361),(2116,364),(2178,374),(2218,380)]
theorem paid2040 : PrimeHeightJob row job cell2040 := by
  have inc : box2040 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2040.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2040 rfl (by decide +kernel) (by decide +kernel)
private def box2048 : List (ℕ×ℕ) := [(1220,215),(1268,223),(1286,226),(1332,232),(1340,233),(1362,237),(1392,243),(1398,244),(1404,245),(1442,251),(1456,253),(1470,256),(1476,257),(1500,262),(1502,263),(1512,264),(1515,265),(1535,267),(1546,274),(1562,276),(1572,279),(1580,280),(1584,281),(1590,282),(1606,284),(1610,285),(1630,287),(1652,290),(1662,291),(1696,297),(1711,300),(1734,303),(1770,309),(1812,316),(1819,318)]
theorem paid2048 : PrimeHeightJob row job cell2048 := by
  have inc : box2048 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2048.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2048 rfl (by decide +kernel) (by decide +kernel)
private def box2056 : List (ℕ×ℕ) := [(994,177),(1016,181),(1036,185),(1046,186),(1068,189),(1092,193),(1106,195),(1122,198),(1134,201),(1136,202),(1148,203),(1164,205),(1172,206),(1180,207),(1186,208),(1194,210),(1202,212),(1218,214),(1220,215),(1232,217),(1238,218),(1248,219),(1249,220),(1262,221),(1266,222),(1284,225),(1302,227),(1304,228),(1325,232),(1332,232),(1344,234),(1362,237),(1376,241),(1386,242),(1406,246),(1410,246),(1442,251),(1470,256),(1491,261)]
theorem paid2056 : PrimeHeightJob row job cell2056 := by
  have inc : box2056 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2056.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2056 rfl (by decide +kernel) (by decide +kernel)
private def box2064 : List (ℕ×ℕ) := [(816,149),(828,151),(842,153),(860,156),(872,158),(876,159),(886,160),(900,162),(902,163),(908,164),(912,165),(930,166),(932,167),(942,169),(960,171),(966,172),(968,173),(980,175),(990,176),(994,177),(1008,179),(1010,180),(1020,182),(1026,184),(1029,185),(1036,185),(1050,187),(1070,190),(1080,191),(1090,193),(1092,193),(1116,197),(1136,202),(1148,203),(1155,205),(1164,205),(1194,210),(1223,216)]
theorem paid2064 : PrimeHeightJob row job cell2064 := by
  have inc : box2064 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2064.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2064 rfl (by decide +kernel) (by decide +kernel)
private def box2072 : List (ℕ×ℕ) := [(678,125),(692,128),(714,131),(732,134),(738,135),(750,137),(768,140),(770,141),(788,143),(792,144),(800,145),(806,146),(810,147),(816,149),(818,150),(828,151),(842,153),(848,154),(852,155),(866,157),(872,158),(876,159),(886,160),(897,162),(900,162),(908,164),(936,168),(949,170),(968,173),(1003,179)]
theorem paid2072 : PrimeHeightJob row job cell2072 := by
  have inc : box2072 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2072.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 145 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2072 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2072
end ClosedCusp.S8Grid140
