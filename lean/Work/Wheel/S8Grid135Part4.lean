import Wheel.S8Grid135Cap1
namespace ClosedCusp.S8Grid135
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def box2032 : List (ℕ×ℕ) := [(1398,244),(1460,255),(1482,258),(1530,266),(1535,267),(1538,272),(1552,275),(1566,277),(1568,278),(1572,279),(1580,280),(1602,283),(1622,286),(1630,287),(1650,289),(1652,290),(1672,292),(1688,295),(1692,296),(1700,298),(1722,300),(1723,301),(1730,302),(1750,305),(1760,307),(1770,309),(1772,310),(1802,314),(1816,317),(1820,318),(1824,319),(1838,323),(1850,323),(1866,325),(1882,328),(1922,334),(1960,341),(1962,341),(2000,348),(2036,355),(2086,361),(2090,362)]
theorem paid2032 : PrimeHeightJob row job cell2032 := by
  have inc : box2032 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2032.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2032 rfl (by decide +kernel) (by decide +kernel)
private def box2040 : List (ℕ×ℕ) := [(1152,204),(1200,211),(1220,215),(1254,220),(1262,221),(1302,227),(1314,229),(1320,230),(1344,234),(1364,239),(1386,242),(1392,243),(1422,248),(1430,249),(1456,253),(1476,257),(1482,258),(1490,260),(1522,265),(1530,266),(1542,273),(1552,275),(1566,277),(1572,279),(1580,280),(1590,282),(1602,283),(1606,284),(1621,286),(1630,287),(1662,291),(1696,297),(1726,301)]
theorem paid2040 : PrimeHeightJob row job cell2040 := by
  have inc : box2040 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2040.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2040 rfl (by decide +kernel) (by decide +kernel)
private def box2048 : List (ℕ×ℕ) := [(952,170),(980,175),(1008,179),(1010,180),(1026,184),(1046,186),(1050,187),(1056,188),(1080,191),(1084,192),(1106,195),(1116,197),(1122,198),(1124,199),(1130,200),(1134,201),(1148,203),(1152,204),(1164,205),(1180,207),(1186,208),(1187,209),(1190,209),(1202,212),(1218,214),(1220,215),(1232,217),(1238,218),(1254,220),(1261,221),(1262,221),(1286,226),(1320,230),(1332,232),(1341,234),(1356,236),(1392,243),(1425,249)]
theorem paid2048 : PrimeHeightJob row job cell2048 := by
  have inc : box2048 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2048.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2048 rfl (by decide +kernel) (by decide +kernel)
private def box2056 : List (ℕ×ℕ) := [(792,144),(812,148),(828,151),(842,153),(848,154),(852,155),(866,157),(872,158),(886,160),(900,162),(908,164),(912,165),(930,166),(932,167),(936,168),(942,169),(960,171),(968,173),(976,174),(985,176),(990,176),(994,177),(1008,179),(1010,180),(1016,181),(1022,183),(1036,185),(1045,186),(1046,186),(1056,188),(1080,191),(1084,192),(1109,196),(1116,197),(1148,203),(1177,207)]
theorem paid2056 : PrimeHeightJob row job cell2056 := by
  have inc : box2056 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2056.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2056 rfl (by decide +kernel) (by decide +kernel)
private def box2064 : List (ℕ×ℕ) := [(660,122),(678,125),(686,127),(702,129),(720,132),(726,133),(732,134),(738,135),(744,136),(756,138),(762,139),(768,140),(776,142),(788,143),(800,145),(812,148),(816,149),(818,150),(828,151),(838,152),(842,153),(852,155),(860,156),(866,157),(886,160),(908,164),(912,165),(917,166),(936,168),(968,173),(972,174)]
theorem paid2064 : PrimeHeightJob row job cell2064 := by
  have inc : box2064 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2064.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2064 rfl (by decide +kernel) (by decide +kernel)
private def box2072 : List (ℕ×ℕ) := [(552,103),(564,106),(566,107),(576,108),(594,110),(596,111),(600,112),(608,113),(620,115),(630,116),(634,117),(648,119),(650,120),(656,121),(662,123),(672,124),(678,125),(679,126),(680,126),(686,127),(692,128),(708,130),(714,131),(718,132),(726,133),(738,135),(744,136),(759,139),(762,139),(788,143),(802,146)]
theorem paid2072 : PrimeHeightJob row job cell2072 := by
  have inc : box2072 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2072.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2072 rfl (by decide +kernel) (by decide +kernel)
private def box2080 : List (ℕ×ℕ) := [(452,87),(462,88),(476,90),(480,91),(492,93),(506,95),(510,96),(516,97),(518,98),(524,99),(534,100),(540,101),(546,102),(554,104),(560,105),(563,106),(564,106),(566,107),(576,108),(586,109),(594,110),(595,111),(608,113),(628,116),(630,116),(650,120),(663,124)]
theorem paid2080 : PrimeHeightJob row job cell2080 := by
  have inc : box2080 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2080.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2080 rfl (by decide +kernel) (by decide +kernel)
private def box2088 : List (ℕ×ℕ) := [(380,73),(396,76),(398,77),(420,79),(422,80),(438,83),(440,84),(446,85),(450,86),(452,87),(462,88),(468,89),(470,89),(476,90),(480,91),(482,92),(492,93),(493,94),(504,94),(518,98),(519,99),(540,101),(547,103)]
theorem paid2088 : PrimeHeightJob row job cell2088 := by
  have inc : box2088 ⊆ caps1 := List.Sublist.subset (by decide +kernel : box2088.Sublist caps1)
  exact RowWheel.cap_paid (domain:=primes.wheel) (fun c hc => sound1 c (inc hc))
    row (by decide +kernel) degree 140 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job cell2088 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2088
end ClosedCusp.S8Grid135
