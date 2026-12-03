import Wheel.S8Grid145Cap1
namespace ClosedCusp.S8Grid145
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2032 : List (ℕ×ℕ) := [(2260,386),(2318,393),(2376,403),(2440,411),(2454,414),(2483,420),(2484,422),(2502,426),(2506,427),(2528,429),(2532,430),(2568,435),(2582,436),(2586,437),(2598,440),(2602,441),(2614,443),(2636,446),(2640,447),(2646,449),(2650,450),(2674,452),(2680,453),(2694,456),(2722,460),(2736,461),(2750,464),(2772,466),(2774,467),(2792,469),(2828,476),(2846,479),(2847,480),(2880,482),(2910,486),(2946,491),(2948,492),(2994,500),(2997,501),(3010,503),(3086,513),(3092,514),(3152,526),(3156,527),(3222,538),(3320,550),(3323,551)]
theorem paid2032 : PrimeHeightJob row job cell2032 := by
  have inc : box2032 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2032.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2032 rfl (by decide +kernel) (by decide +kernel)
private def box2040 : List (ℕ×ℕ) := [(1850,323),(1890,329),(1936,336),(1940,337),(1966,342),(1982,344),(1994,347),(2016,351),(2020,352),(2024,353),(2036,355),(2050,356),(2060,357),(2072,359),(2086,361),(2100,362),(2126,366),(2136,368),(2154,370),(2160,371),(2172,373),(2186,375),(2202,379),(2226,381),(2284,388),(2296,390),(2310,391),(2318,393),(2332,397),(2342,398),(2370,402),(2410,408),(2430,409),(2451,414),(2456,415),(2483,420),(2532,430),(2552,432),(2578,436),(2618,444),(2694,456),(2710,458)]
theorem paid2040 : PrimeHeightJob row job cell2040 := by
  have inc : box2040 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2040.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2040 rfl (by decide +kernel) (by decide +kernel)
private def box2048 : List (ℕ×ℕ) := [(1535,267),(1566,277),(1580,280),(1590,282),(1602,283),(1630,287),(1662,291),(1672,292),(1682,294),(1688,295),(1706,299),(1722,300),(1734,303),(1742,304),(1750,305),(1756,306),(1764,308),(1782,312),(1784,313),(1806,315),(1816,317),(1824,319),(1832,322),(1850,323),(1854,324),(1876,327),(1890,329),(1892,330),(1896,331),(1909,334),(1932,335),(1936,336),(1962,341),(1982,344),(1994,347),(2005,350),(2020,352),(2060,357),(2072,359),(2105,364),(2116,364),(2178,374),(2210,380)]
theorem paid2048 : PrimeHeightJob row job cell2048 := by
  have inc : box2048 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2048.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2048 rfl (by decide +kernel) (by decide +kernel)
private def box2056 : List (ℕ×ℕ) := [(1266,222),(1320,230),(1322,231),(1364,239),(1370,240),(1376,241),(1412,247),(1430,249),(1436,250),(1456,253),(1460,255),(1470,256),(1490,260),(1496,261),(1500,262),(1512,264),(1535,267),(1542,273),(1546,274),(1562,276),(1564,277),(1572,279),(1580,280),(1584,281),(1590,282),(1606,284),(1630,287),(1636,288),(1640,289),(1662,291),(1682,294),(1696,297),(1719,300),(1734,303),(1770,309),(1803,315)]
theorem paid2056 : PrimeHeightJob row job cell2056 := by
  have inc : box2056 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2056.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2056 rfl (by decide +kernel) (by decide +kernel)
private def box2064 : List (ℕ×ℕ) := [(1020,182),(1036,185),(1056,188),(1068,189),(1084,192),(1092,193),(1116,197),(1130,200),(1134,201),(1148,203),(1152,204),(1164,205),(1172,206),(1180,207),(1190,209),(1194,210),(1212,213),(1218,214),(1230,216),(1238,218),(1248,219),(1266,222),(1278,224),(1281,225),(1286,226),(1302,227),(1314,229),(1341,234),(1344,234),(1364,239),(1376,241),(1392,243),(1404,245),(1422,248),(1456,253),(1470,256)]
theorem paid2064 : PrimeHeightJob row job cell2064 := by
  have inc : box2064 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2064.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2064 rfl (by decide +kernel) (by decide +kernel)
private def box2072 : List (ℕ×ℕ) := [(838,152),(852,155),(866,157),(876,159),(886,160),(890,161),(902,163),(908,164),(912,165),(930,166),(932,167),(936,168),(942,169),(952,170),(960,171),(966,172),(968,173),(980,175),(990,176),(994,177),(1008,179),(1010,180),(1020,182),(1022,183),(1026,184),(1036,185),(1046,186),(1049,187),(1050,187),(1070,190),(1080,191),(1092,193),(1097,194),(1098,194),(1116,197),(1124,199),(1147,203),(1148,203),(1186,208),(1199,211)]
theorem paid2072 : PrimeHeightJob row job cell2072 := by
  have inc : box2072 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2072.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2072 rfl (by decide +kernel) (by decide +kernel)
private def box2080 : List (ℕ×ℕ) := [(686,127),(702,129),(714,131),(720,132),(732,134),(744,136),(750,137),(756,138),(768,140),(770,141),(776,142),(788,143),(792,144),(800,145),(806,146),(812,148),(818,150),(828,151),(838,152),(842,153),(852,155),(859,156),(860,156),(866,157),(886,160),(897,162),(908,164),(912,165),(936,168),(937,169),(968,173),(978,175)]
theorem paid2080 : PrimeHeightJob row job cell2080 := by
  have inc : box2080 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2080.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2080 rfl (by decide +kernel) (by decide +kernel)
private def box2088 : List (ℕ×ℕ) := [(564,106),(576,108),(586,109),(594,110),(596,111),(608,113),(620,115),(630,116),(634,117),(642,118),(648,119),(650,120),(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(692,128),(702,129),(704,130),(708,130),(720,132),(726,133),(734,135),(744,136),(762,139),(765,140),(788,143),(798,145)]
theorem paid2088 : PrimeHeightJob row job cell2088 := by
  have inc : box2088 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2088.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 149 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2088 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2088
end ClosedCusp.S8Grid145
