import Wheel.S8Grid130Cap1
namespace ClosedCusp.S8Grid130
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2016 : List (ℕ×ℕ) := [(1535,267),(1572,279),(1622,286),(1630,287),(1680,293),(1688,295),(1730,302),(1734,303),(1760,307),(1770,309),(1776,311),(1812,316),(1828,320),(1830,321),(1850,323),(1876,327),(1890,329),(1892,330),(1896,331),(1898,332),(1907,334),(1932,335),(1940,337),(1958,340),(1962,341),(1992,346),(1994,347),(2020,352),(2036,355),(2041,356),(2060,357),(2102,363),(2116,364),(2178,374),(2184,375),(2256,385),(2337,398)]
theorem paid2016 : PrimeHeightJob row job cell2016 := by
  have inc : box2016 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2016.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2016 rfl (by decide +kernel) (by decide +kernel)
private def box2024 : List (ℕ×ℕ) := [(1314,229),(1376,241),(1386,242),(1448,252),(1470,256),(1502,263),(1526,265),(1530,266),(1535,267),(1542,273),(1546,274),(1552,275),(1562,276),(1572,279),(1580,280),(1584,281),(1590,282),(1594,283),(1602,283),(1606,284),(1630,287),(1636,288),(1662,291),(1688,295),(1692,296),(1696,297),(1703,299),(1734,303),(1742,304),(1770,309),(1802,314),(1812,316),(1819,318),(1850,323),(1892,330),(1943,338)]
theorem paid2024 : PrimeHeightJob row job cell2024 := by
  have inc : box2024 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2024.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2024 rfl (by decide +kernel) (by decide +kernel)
private def box2032 : List (ℕ×ℕ) := [(1084,192),(1124,199),(1136,202),(1172,206),(1212,213),(1220,215),(1238,218),(1254,220),(1268,223),(1278,224),(1284,225),(1304,228),(1314,229),(1332,232),(1344,234),(1346,235),(1362,237),(1370,240),(1386,242),(1398,244),(1412,247),(1420,248),(1430,249),(1436,250),(1460,255),(1488,259),(1490,260),(1515,265),(1530,266),(1542,273),(1552,275),(1566,277),(1572,279),(1580,280),(1590,282),(1606,284),(1616,286)]
theorem paid2032 : PrimeHeightJob row job cell2032 := by
  have inc : box2032 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2032.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2032 rfl (by decide +kernel) (by decide +kernel)
private def box2040 : List (ℕ×ℕ) := [(890,161),(908,164),(932,167),(952,170),(966,172),(976,174),(998,178),(1008,179),(1020,182),(1026,184),(1046,186),(1056,188),(1068,189),(1080,191),(1092,193),(1110,196),(1113,197),(1116,197),(1124,199),(1134,201),(1136,202),(1148,203),(1152,204),(1164,205),(1172,206),(1185,208),(1194,210),(1200,211),(1218,214),(1232,217),(1238,218),(1262,221),(1266,222),(1302,227),(1340,233),(1343,234)]
theorem paid2040 : PrimeHeightJob row job cell2040 := by
  have inc : box2040 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2040.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2040 rfl (by decide +kernel) (by decide +kernel)
private def box2048 : List (ℕ×ℕ) := [(750,137),(770,141),(800,145),(816,149),(818,150),(838,152),(848,154),(852,155),(860,156),(866,157),(876,159),(886,160),(900,162),(902,163),(908,164),(912,165),(930,166),(952,170),(966,172),(976,174),(989,176),(998,178),(1020,182),(1026,184),(1046,186),(1051,188),(1080,191),(1116,197),(1117,198)]
theorem paid2048 : PrimeHeightJob row job cell2048 := by
  have inc : box2048 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2048.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2048 rfl (by decide +kernel) (by decide +kernel)
private def box2056 : List (ℕ×ℕ) := [(630,116),(650,120),(660,122),(662,123),(672,124),(680,126),(692,128),(702,129),(708,130),(714,131),(726,133),(732,134),(738,135),(744,136),(750,137),(756,138),(768,140),(770,141),(776,142),(777,143),(788,143),(792,144),(800,145),(806,146),(812,148),(816,149),(825,151),(828,151),(842,153),(848,154),(860,156),(872,158),(875,159),(876,159),(900,162),(928,166)]
theorem paid2056 : PrimeHeightJob row job cell2056 := by
  have inc : box2056 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2056.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2056 rfl (by decide +kernel) (by decide +kernel)
private def box2064 : List (ℕ×ℕ) := [(524,99),(540,101),(554,104),(564,106),(566,107),(576,108),(586,109),(594,110),(596,111),(608,113),(612,114),(620,115),(630,116),(634,117),(642,118),(650,120),(656,121),(662,123),(672,124),(678,125),(680,126),(688,128),(692,128),(702,129),(708,130),(726,133),(729,134),(744,136),(768,140),(772,142)]
theorem paid2064 : PrimeHeightJob row job cell2064 := by
  have inc : box2064 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2064.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2064 rfl (by decide +kernel) (by decide +kernel)
private def box2072 : List (ℕ×ℕ) := [(440,84),(450,86),(462,88),(476,90),(480,91),(482,92),(492,93),(504,94),(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(540,101),(543,102),(546,102),(554,104),(564,106),(566,107),(574,108),(576,108),(586,109),(594,110),(607,113),(608,113),(630,116),(642,118)]
theorem paid2072 : PrimeHeightJob row job cell2072 := by
  have inc : box2072 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2072.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 135 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2072 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2072
end ClosedCusp.S8Grid130
