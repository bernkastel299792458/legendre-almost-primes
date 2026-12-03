import S8.MiddleRows.R203.B00
import S8.MiddleRows.R203.B02
import S8.MiddleRows.R203.B04
import S8.MiddleRows.R203.B06
import S8.MiddleRows.R203.B07
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R203.Wheel01
section
section
namespace ClosedCusp.Aux203LightWAt1892t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At203To204Span3 Aux203WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1988
def C1988 : List (ℕ×ℕ) := [(249364,30010),(250596,30282),(253244,30431),(255137,30753),(257933,30983),(261300,31322),(263743,31731),(266888,32028),(270706,32410),(274918,32873),(279438,33385),(281014,33642)]
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1321084080980000000 294683000000 766766380000000
theorem paid1988 : PrimeHeightJob row job step1988 := by
  have caps : p1307.wheel.CapTable C1988 := SumWheel293.capDivisor _ (by decide +kernel) C1988 [(50,405),(112,405),(29,406),(115,406),(79,407),(15,408),(125,408),(112,409),(76,410),(70,411),(81,412),(123,412)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1990
def C1990 : List (ℕ×ℕ) := [(232113,28154),(234297,28319),(235909,28585),(238243,28782),(241220,29067),(243346,29430),(246229,29689),(249562,30041),(253342,30448),(257500,30909),(261825,31416),(262317,31498)]
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1318869937648000000 294006000000 766178899000000
theorem paid1990 : PrimeHeightJob row job step1990 := by
  have caps : p1307.wheel.CapTable C1990 := SumWheel293.capDivisor _ (by decide +kernel) C1990 [(118,400),(71,401),(120,401),(78,402),(7,403),(117,403),(98,404),(61,405),(42,406),(50,407),(64,408),(95,408)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1992
def qs1992 : List (ℕ×ℕ) := [(1732,26976),(1934,27763),(2100,28632),(0,29580)]
def C1992 := absTableU 4 55447 qs1992
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1344728501143000000 293331000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1307.wheel.CapTable C1992 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 55447 qs1992 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
def qs1994 : List (ℕ×ℕ) := [(1608,25298),(1778,26030),(1880,26837),(112,27698),(0,27750)]
def C1994 := absTableU 4 51761 qs1994
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1341820590601000000 292658000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1307.wheel.CapTable C1994 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 51761 qs1994 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
def qs1996 : List (ℕ×ℕ) := [(1512,23740),(1672,24434),(1802,25200),(0,26018)]
def C1996 := absTableU 4 48352 qs1996
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1339943444836000000 291987000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1307.wheel.CapTable C1996 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 48352 qs1996 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
def qs1998 : List (ℕ×ℕ) := [(1434,22270),(1585,22930),(1605,23658),(0,24402)]
def C1998 := absTableU 4 45165 qs1998
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1337207382510000000 291318000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1307.wheel.CapTable C1998 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 45165 qs1998 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2000
def qs2000 : List (ℕ×ℕ) := [(1338,20896),(1475,21520),(1485,22199),(0,22880)]
def C2000 := absTableU 4 42178 qs2000
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1334987561966000000 290651000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1307.wheel.CapTable C2000 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 42178 qs2000 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
def qs2002 : List (ℕ×ℕ) := [(1237,19595),(1365,20161),(1426,20790),(0,21462)]
def C2002 := absTableU 4 39356 qs2002
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1331932055676000000 289986000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1307.wheel.CapTable C2002 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 39356 qs2002 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux203LightWAt1892t2302Part6
end
section
namespace ClosedCusp.Aux203LightWAt1892t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At203To204Span3 Aux203WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2004
def qs2004 : List (ℕ×ℕ) := [(1156,18384),(1274,18938),(1283,19535),(0,20120)]
def C2004 := absTableU 4 36784 qs2004
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1329599125640000000 289324000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1307.wheel.CapTable C2004 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 36784 qs2004 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
def qs2006 : List (ℕ×ℕ) := [(1109,17253),(1241,17773),(1102,18348),(0,18874)]
def C2006 := absTableU 4 34350 qs2006
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1327189701638000000 288663000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1307.wheel.CapTable C2006 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 34350 qs2006 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2008
def qs2008 : List (ℕ×ℕ) := [(1042,16191),(1152,16676),(1028,17218),(0,17704)]
def C2008 := absTableU 4 32065 qs2008
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1324953389998000000 288004000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1307.wheel.CapTable C2008 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 32065 qs2008 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
def qs2010 : List (ℕ×ℕ) := [(959,15192),(1046,15647),(985,16147),(0,16598)]
def C2010 := absTableU 4 29949 qs2010
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1322136442647000000 287348000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1307.wheel.CapTable C2010 := QuotientTable.certify_fast p1307 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1307 29949 qs2010 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
def qs2012 : List (ℕ×ℕ) := [(1822,14190),(2019,14625),(1696,15098),(0,15506)]
def C2012 := absTableU 2 55960 qs2012
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1313741748371000000 286693000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1307.wheel.CapTable C2012 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 55960 qs2012 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
def qs2014 : List (ℕ×ℕ) := [(1679,13309),(1838,13705),(1669,14142),(0,14541)]
def C2014 := absTableU 2 52219 qs2014
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1310551803933000000 286040000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1307.wheel.CapTable C2014 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 52219 qs2014 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2016
def qs2016 : List (ℕ×ℕ) := [(1636,12496),(1741,12872),(1439,13291),(0,13626)]
def C2016 := absTableU 2 48769 qs2016
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1308665221589000000 285389000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1307.wheel.CapTable C2016 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 48769 qs2016 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
def qs2018 : List (ℕ×ℕ) := [(1507,11727),(1651,12090),(1284,12487),(0,12786)]
def C2018 := absTableU 2 45578 qs2018
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1306051255435000000 284741000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1307.wheel.CapTable C2018 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 45578 qs2018 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux203LightWAt1892t2302Part7
end
section
namespace ClosedCusp.Aux203LightWAt1892t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At203To204Span3 Aux203WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2020
def qs2020 : List (ℕ×ℕ) := [(1400,10996),(1553,11332),(1202,11705),(0,11995)]
def C2020 := absTableU 2 42537 qs2020
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1302465553042000000 284094000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1307.wheel.CapTable C2020 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 42537 qs2020 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
def qs2022 : List (ℕ×ℕ) := [(1298,10316),(1454,10632),(1112,10980),(0,11250)]
def C2022 := absTableU 2 39721 qs2022
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1299350147249000000 283449000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1307.wheel.CapTable C2022 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 39721 qs2022 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
def qs2024 : List (ℕ×ℕ) := [(1225,9684),(1364,9977),(1004,10304),(0,10547)]
def C2024 := absTableU 2 37092 qs2024
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1296548710273000000 282806000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1307.wheel.CapTable C2024 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 37092 qs2024 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
def qs2026 : List (ℕ×ℕ) := [(1167,9092),(1274,9373),(879,9687),(0,9897)]
def C2026 := absTableU 2 34658 qs2026
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1294529907907000000 282165000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1307.wheel.CapTable C2026 := QuotientTable.certify_fast p1307 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1307 34658 qs2026 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1307 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1307.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
def qs2028 : List (ℕ×ℕ) := [(1101,8531),(1197,8799),(773,9099),(0,9288)]
def C2028 := absTableU 2 32380 qs2028
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1291258198792000000 281526000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p113.wheel.CapTable C2028 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32380 qs2028 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
def qs2030 : List (ℕ×ℕ) := [(1035,8004),(1123,8256),(689,8540),(0,8706)]
def C2030 := absTableU 2 30245 qs2030
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1287958124940000000 280889000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p113.wheel.CapTable C2030 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30245 qs2030 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
def qs2032 : List (ℕ×ℕ) := [(76,7316),(8,7334),(44,7337),(14,7354),(48,7359),(22,7366),(2,7368),(55,7369),(6,7381),(12,7383),(16,7387),(37,7393),(3,7401),(11,7403),(0,7407),(52,7408),(3,7418),(11,7420),(8,7425),(9,7428),(37,7430),(1,7438),(26,7439),(27,7441),(4,7446),(4,7447),(22,7449),(2,7454),(13,7455),(31,7457),(6,7467),(35,7469),(5,7479),(24,7481),(11,7485),(13,7488),(18,7491),(36,7496),(15,7503),(2,7510),(3,7511),(1,7513),(6,7514),(41,7516),(9,7524),(6,7528),(3,7530),(8,7531),(7,7533),(12,7535),(14,7539),(7,7542),(20,7544),(21,7548),(2,7552),(7,7553),(8,7556),(10,7558),(2,7560),(3,7561),(3,7562),(15,7564),(17,7569),(10,7573),(1,7576),(14,7577),(3,7580),(20,7582),(8,7590),(19,7593),(0,7596),(6,7597),(6,7601),(0,7603),(14,7604),(11,7607),(9,7608),(1,7609),(5,7610),(43,7612),(0,7619),(10,7621),(2,7624),(9,7625),(8,7629),(5,7631),(9,7633),(1,7637),(2,7639),(1,7640),(0,7641),(26,7642),(7,7647),(4,7648),(12,7649),(2,7652),(9,7653),(1,7654),(2,7655),(9,7656),(2,7660),(3,7661),(41,7662),(7,7665),(1,7667),(2,7669),(6,7670),(7,7672),(18,7674),(1,7678),(2,7679),(0,7680),(1,7681),(16,7682),(4,7685),(1,7687),(3,7688),(10,7690),(3,7693),(21,7695),(7,7698),(10,7699),(2,7702),(11,7703),(8,7707),(6,7708),(24,7710),(3,7717),(5,7719),(16,7720),(19,7722),(2,7726),(10,7727),(2,7730),(2,7731),(3,7733),(34,7735),(3,7738),(1,7739),(14,7740),(9,7746),(10,7750),(1,7752),(3,7754),(7,7755),(22,7758),(35,7763),(13,7768),(12,7769),(4,7776),(0,7779),(4,7780),(3,7781),(5,7783),(5,7784),(26,7785),(7,7793),(17,7794),(11,7798),(3,7799),(5,7801),(6,7802),(13,7803),(7,7805),(0,7807),(5,7808),(5,7810),(1,7812),(9,7813),(36,7819),(0,7826),(17,7826),(33,7831),(4,7836),(25,7837),(3,7843),(8,7845),(9,7849),(4,7849),(1,7850),(7,7851),(28,7852),(22,7857),(9,7864),(8,7867),(0,7869),(14,7870),(24,7875),(6,7880),(24,7883),(10,7887),(14,7891),(5,7897),(20,7897),(19,7902),(17,7906),(25,7912),(5,7920),(0,7921),(10,7922),(1,7924),(64,7925),(10,7936),(9,7938),(14,7940),(1,7944),(25,7945),(31,7947),(22,7959),(10,7966),(45,7967),(16,7980),(2,7985),(11,7987),(9,7990),(29,7994),(24,7999),(44,8007),(4,8019),(16,8019),(11,8024),(36,8026),(14,8034),(12,8039),(43,8040),(55,8055),(24,8063),(48,8067),(26,8083),(90,8087),(8,8119),(8,8120),(91,8121),(91,8147),(9,8163),(0,8165)]
private def wheel2032At0Qs : List (ℕ×ℕ) := [(76,7316),(8,7334),(44,7337),(14,7354),(48,7359),(22,7366),(2,7368),(55,7369),(6,7381),(12,7383),(16,7387),(37,7393),(3,7401),(11,7403),(0,7407),(52,7408)]
private def wheel2032At0Caps := absTableU 2 27436 wheel2032At0Qs
private theorem wheel2032At0 : p109.wheel.CapTable wheel2032At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27436 wheel2032At0Qs (by decide +kernel)
private def wheel2032At16Qs : List (ℕ×ℕ) := [(3,7418),(11,7420),(8,7425),(9,7428),(37,7430),(1,7438),(26,7439),(27,7441),(4,7446),(4,7447),(22,7449),(2,7454),(13,7455),(31,7457),(6,7467),(35,7469)]
private def wheel2032At16Caps := absTableU 2 27858 wheel2032At16Qs
private theorem wheel2032At16 : p109.wheel.CapTable wheel2032At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27858 wheel2032At16Qs (by decide +kernel)
private def wheel2032At32Qs : List (ℕ×ℕ) := [(5,7479),(24,7481),(11,7485),(13,7488),(18,7491),(36,7496),(15,7503),(2,7510),(3,7511),(1,7513),(6,7514),(41,7516),(9,7524),(6,7528),(3,7530),(8,7531)]
private def wheel2032At32Caps := absTableU 2 28113 wheel2032At32Qs
private theorem wheel2032At32 : p109.wheel.CapTable wheel2032At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28113 wheel2032At32Qs (by decide +kernel)
private def wheel2032At48Qs : List (ℕ×ℕ) := [(7,7533),(12,7535),(14,7539),(7,7542),(20,7544),(21,7548),(2,7552),(7,7553),(8,7556),(10,7558),(2,7560),(3,7561),(3,7562),(15,7564),(17,7569),(10,7573)]
private def wheel2032At48Caps := absTableU 2 28330 wheel2032At48Qs
private theorem wheel2032At48 : p109.wheel.CapTable wheel2032At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28330 wheel2032At48Qs (by decide +kernel)
private def wheel2032At64Qs : List (ℕ×ℕ) := [(1,7576),(14,7577),(3,7580),(20,7582),(8,7590),(19,7593),(0,7596),(6,7597),(6,7601),(0,7603),(14,7604),(11,7607),(9,7608),(1,7609),(5,7610),(43,7612)]
private def wheel2032At64Caps := absTableU 2 28504 wheel2032At64Qs
private theorem wheel2032At64 : p109.wheel.CapTable wheel2032At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28504 wheel2032At64Qs (by decide +kernel)
private def wheel2032At80Qs : List (ℕ×ℕ) := [(0,7619),(10,7621),(2,7624),(9,7625),(8,7629),(5,7631),(9,7633),(1,7637),(2,7639),(1,7640),(0,7641),(26,7642),(7,7647),(4,7648),(12,7649),(2,7652)]
private def wheel2032At80Caps := absTableU 2 28680 wheel2032At80Qs
private theorem wheel2032At80 : p109.wheel.CapTable wheel2032At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28680 wheel2032At80Qs (by decide +kernel)
private def wheel2032At96Qs : List (ℕ×ℕ) := [(9,7653),(1,7654),(2,7655),(9,7656),(2,7660),(3,7661),(41,7662),(7,7665),(1,7667),(2,7669),(6,7670),(7,7672),(18,7674),(1,7678),(2,7679),(0,7680)]
private def wheel2032At96Caps := absTableU 2 28794 wheel2032At96Qs
private theorem wheel2032At96 : p109.wheel.CapTable wheel2032At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28794 wheel2032At96Qs (by decide +kernel)
private def wheel2032At112Qs : List (ℕ×ℕ) := [(1,7681),(16,7682),(4,7685),(1,7687),(3,7688),(10,7690),(3,7693),(21,7695),(7,7698),(10,7699),(2,7702),(11,7703),(8,7707),(6,7708),(24,7710),(3,7717)]
private def wheel2032At112Caps := absTableU 2 28921 wheel2032At112Qs
private theorem wheel2032At112 : p109.wheel.CapTable wheel2032At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28921 wheel2032At112Qs (by decide +kernel)
private def wheel2032At128Qs : List (ℕ×ℕ) := [(5,7719),(16,7720),(19,7722),(2,7726),(10,7727),(2,7730),(2,7731),(3,7733),(34,7735),(3,7738),(1,7739),(14,7740),(9,7746),(10,7750),(1,7752),(3,7754)]
private def wheel2032At128Caps := absTableU 2 29067 wheel2032At128Qs
private theorem wheel2032At128 : p109.wheel.CapTable wheel2032At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29067 wheel2032At128Qs (by decide +kernel)
private def wheel2032At144Qs : List (ℕ×ℕ) := [(7,7755),(22,7758),(35,7763),(13,7768),(12,7769),(4,7776),(0,7779),(4,7780),(3,7781),(5,7783),(5,7784),(26,7785),(7,7793),(17,7794),(11,7798),(3,7799)]
private def wheel2032At144Caps := absTableU 2 29217 wheel2032At144Qs
private theorem wheel2032At144 : p109.wheel.CapTable wheel2032At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29217 wheel2032At144Qs (by decide +kernel)
private def wheel2032At160Qs : List (ℕ×ℕ) := [(5,7801),(6,7802),(13,7803),(7,7805),(0,7807),(5,7808),(5,7810),(1,7812),(9,7813),(36,7819),(0,7826),(17,7826),(33,7831),(4,7836),(25,7837),(3,7843)]
private def wheel2032At160Caps := absTableU 2 29407 wheel2032At160Qs
private theorem wheel2032At160 : p109.wheel.CapTable wheel2032At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29407 wheel2032At160Qs (by decide +kernel)
private def wheel2032At176Qs : List (ℕ×ℕ) := [(8,7845),(9,7849),(4,7849),(1,7850),(7,7851),(28,7852),(22,7857),(9,7864),(8,7867),(0,7869),(14,7870),(24,7875),(6,7880),(24,7883),(10,7887),(14,7891)]
private def wheel2032At176Caps := absTableU 2 29592 wheel2032At176Qs
private theorem wheel2032At176 : p109.wheel.CapTable wheel2032At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29592 wheel2032At176Qs (by decide +kernel)
private def wheel2032At192Qs : List (ℕ×ℕ) := [(5,7897),(20,7897),(19,7902),(17,7906),(25,7912),(5,7920),(0,7921),(10,7922),(1,7924),(64,7925),(10,7936),(9,7938),(14,7940),(1,7944),(25,7945),(31,7947)]
private def wheel2032At192Caps := absTableU 2 29796 wheel2032At192Qs
private theorem wheel2032At192 : p109.wheel.CapTable wheel2032At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29796 wheel2032At192Qs (by decide +kernel)
private def wheel2032At208Qs : List (ℕ×ℕ) := [(22,7959),(10,7966),(45,7967),(16,7980),(2,7985),(11,7987),(9,7990),(29,7994),(24,7999),(44,8007),(4,8019),(16,8019),(11,8024),(36,8026),(14,8034),(12,8039)]
private def wheel2032At208Caps := absTableU 2 30068 wheel2032At208Qs
private theorem wheel2032At208 : p109.wheel.CapTable wheel2032At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30068 wheel2032At208Qs (by decide +kernel)
private def wheel2032At224Qs : List (ℕ×ℕ) := [(43,8040),(55,8055),(24,8063),(48,8067),(26,8083),(90,8087),(8,8119),(8,8120),(91,8121),(91,8147),(9,8163),(0,8165)]
private def wheel2032At224Caps := absTableU 2 30389 wheel2032At224Qs
private theorem wheel2032At224 : p109.wheel.CapTable wheel2032At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30389 wheel2032At224Qs (by decide +kernel)
def C2032 : List (ℕ×ℕ) := [wheel2032At0Caps,wheel2032At16Caps,wheel2032At32Caps,wheel2032At48Caps,wheel2032At64Caps,wheel2032At80Caps,wheel2032At96Caps,wheel2032At112Caps,wheel2032At128Caps,wheel2032At144Caps,wheel2032At160Caps,wheel2032At176Caps,wheel2032At192Caps,wheel2032At208Caps,wheel2032At224Caps].flatten
private theorem caps2032 : p109.wheel.CapTable C2032 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2032At0 item hit
  · exact wheel2032At16 item hit
  · exact wheel2032At32 item hit
  · exact wheel2032At48 item hit
  · exact wheel2032At64 item hit
  · exact wheel2032At80 item hit
  · exact wheel2032At96 item hit
  · exact wheel2032At112 item hit
  · exact wheel2032At128 item hit
  · exact wheel2032At144 item hit
  · exact wheel2032At160 item hit
  · exact wheel2032At176 item hit
  · exact wheel2032At192 item hit
  · exact wheel2032At208 item hit
  · exact wheel2032At224 item hit
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1245819695414000000 280254000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p109.wheel.CapTable C2032 := caps2032
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
def qs2034 : List (ℕ×ℕ) := [(45,6864),(55,6873),(5,6884),(48,6886),(4,6898),(14,6902),(20,6905),(6,6913),(1,6916),(50,6917),(6,6924),(17,6925),(32,6929),(7,6938),(17,6940),(20,6945),(15,6949),(8,6952),(2,6954),(3,6956),(40,6958),(7,6966),(0,6969),(7,6970),(11,6971),(20,6973),(20,6977),(15,6980),(6,6984),(27,6986),(0,6994),(29,6995),(13,6999),(0,7002),(14,7003),(3,7005),(3,7007),(25,7009),(12,7019),(1,7021),(4,7022),(8,7023),(8,7025),(13,7027),(2,7031),(6,7033),(22,7035),(8,7040),(3,7041),(14,7044),(21,7048),(12,7054),(3,7056),(4,7058),(3,7059),(5,7061),(22,7063),(6,7069),(19,7071),(2,7076),(20,7078),(6,7082),(2,7083),(16,7084),(4,7085),(16,7086),(2,7090),(3,7091),(34,7094),(1,7097),(0,7098),(1,7099),(2,7100),(6,7102),(20,7104),(1,7109),(5,7110),(12,7112),(2,7115),(7,7116),(11,7117),(0,7121),(14,7122),(19,7124),(2,7128),(2,7129),(3,7131),(1,7133),(34,7134),(3,7140),(4,7141),(2,7142),(4,7144),(5,7146),(1,7149),(4,7150),(16,7152),(4,7155),(0,7157),(8,7158),(2,7159),(1,7160),(0,7161),(13,7162),(2,7166),(5,7167),(0,7168),(19,7169),(2,7173),(2,7175),(9,7176),(7,7178),(8,7179),(5,7181),(0,7183),(12,7184),(1,7186),(1,7188),(11,7189),(2,7190),(2,7191),(3,7192),(2,7193),(13,7194),(3,7197),(1,7198),(0,7199),(32,7200),(2,7203),(1,7205),(3,7206),(2,7207),(10,7208),(6,7215),(28,7216),(5,7220),(2,7222),(2,7223),(14,7224),(14,7229),(6,7233),(1,7234),(6,7235),(9,7239),(6,7242),(3,7243),(28,7244),(11,7249),(2,7251),(12,7253),(1,7254),(15,7255),(5,7257),(5,7259),(14,7260),(16,7264),(0,7269),(5,7270),(2,7273),(0,7275),(30,7276),(5,7279),(16,7280),(3,7283),(3,7284),(14,7286),(2,7289),(11,7291),(16,7292),(8,7296),(20,7300),(4,7303),(3,7305),(8,7306),(14,7308),(8,7311),(7,7314),(6,7318),(0,7320),(1,7322),(5,7323),(6,7324),(6,7324),(6,7326),(2,7329),(22,7330),(15,7332),(6,7337),(7,7340),(2,7342),(8,7343),(11,7347),(2,7351),(5,7352),(11,7355),(20,7359),(19,7363),(6,7364),(0,7365),(7,7366),(11,7367),(2,7367),(2,7368),(2,7369),(20,7371),(27,7374),(13,7380),(5,7385),(3,7387),(11,7387),(14,7391),(1,7394),(25,7396),(4,7401),(6,7404),(2,7405),(1,7406),(14,7408),(53,7410),(20,7425),(15,7431),(4,7433),(4,7434),(1,7436),(34,7437),(5,7440),(14,7442),(13,7445),(8,7447),(5,7451),(15,7451),(33,7455),(30,7464),(3,7470),(0,7472),(3,7473),(42,7474),(29,7484),(4,7492),(9,7495),(23,7496),(10,7498),(29,7501),(13,7514),(12,7518),(51,7519),(7,7533),(29,7535),(1,7543),(4,7544),(61,7545),(21,7558),(3,7564),(51,7565),(22,7579),(17,7586),(49,7594),(43,7607),(48,7615),(11,7626),(31,7630),(93,7644),(0,7664)]
private def wheel2034At0Qs : List (ℕ×ℕ) := [(45,6864),(55,6873),(5,6884),(48,6886),(4,6898),(14,6902),(20,6905),(6,6913),(1,6916),(50,6917),(6,6924),(17,6925),(32,6929),(7,6938),(17,6940),(20,6945)]
private def wheel2034At0Caps := absTableU 2 25590 wheel2034At0Qs
private theorem wheel2034At0 : p109.wheel.CapTable wheel2034At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25590 wheel2034At0Qs (by decide +kernel)
private def wheel2034At16Qs : List (ℕ×ℕ) := [(15,6949),(8,6952),(2,6954),(3,6956),(40,6958),(7,6966),(0,6969),(7,6970),(11,6971),(20,6973),(20,6977),(15,6980),(6,6984),(27,6986),(0,6994),(29,6995)]
private def wheel2034At16Caps := absTableU 2 25953 wheel2034At16Qs
private theorem wheel2034At16 : p109.wheel.CapTable wheel2034At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25953 wheel2034At16Qs (by decide +kernel)
private def wheel2034At32Qs : List (ℕ×ℕ) := [(13,6999),(0,7002),(14,7003),(3,7005),(3,7007),(25,7009),(12,7019),(1,7021),(4,7022),(8,7023),(8,7025),(13,7027),(2,7031),(6,7033),(22,7035),(8,7040)]
private def wheel2034At32Caps := absTableU 2 26179 wheel2034At32Qs
private theorem wheel2034At32 : p109.wheel.CapTable wheel2034At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26179 wheel2034At32Qs (by decide +kernel)
private def wheel2034At48Qs : List (ℕ×ℕ) := [(3,7041),(14,7044),(21,7048),(12,7054),(3,7056),(4,7058),(3,7059),(5,7061),(22,7063),(6,7069),(19,7071),(2,7076),(20,7078),(6,7082),(2,7083),(16,7084)]
private def wheel2034At48Caps := absTableU 2 26337 wheel2034At48Qs
private theorem wheel2034At48 : p109.wheel.CapTable wheel2034At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26337 wheel2034At48Qs (by decide +kernel)
private def wheel2034At64Qs : List (ℕ×ℕ) := [(4,7085),(16,7086),(2,7090),(3,7091),(34,7094),(1,7097),(0,7098),(1,7099),(2,7100),(6,7102),(20,7104),(1,7109),(5,7110),(12,7112),(2,7115),(7,7116)]
private def wheel2034At64Caps := absTableU 2 26511 wheel2034At64Qs
private theorem wheel2034At64 : p109.wheel.CapTable wheel2034At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26511 wheel2034At64Qs (by decide +kernel)
private def wheel2034At80Qs : List (ℕ×ℕ) := [(11,7117),(0,7121),(14,7122),(19,7124),(2,7128),(2,7129),(3,7131),(1,7133),(34,7134),(3,7140),(4,7141),(2,7142),(4,7144),(5,7146),(1,7149),(4,7150)]
private def wheel2034At80Caps := absTableU 2 26643 wheel2034At80Qs
private theorem wheel2034At80 : p109.wheel.CapTable wheel2034At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26643 wheel2034At80Qs (by decide +kernel)
private def wheel2034At96Qs : List (ℕ×ℕ) := [(16,7152),(4,7155),(0,7157),(8,7158),(2,7159),(1,7160),(0,7161),(13,7162),(2,7166),(5,7167),(0,7168),(19,7169),(2,7173),(2,7175),(9,7176),(7,7178)]
private def wheel2034At96Caps := absTableU 2 26768 wheel2034At96Qs
private theorem wheel2034At96 : p109.wheel.CapTable wheel2034At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26768 wheel2034At96Qs (by decide +kernel)
private def wheel2034At112Qs : List (ℕ×ℕ) := [(8,7179),(5,7181),(0,7183),(12,7184),(1,7186),(1,7188),(11,7189),(2,7190),(2,7191),(3,7192),(2,7193),(13,7194),(3,7197),(1,7198),(0,7199),(32,7200)]
private def wheel2034At112Caps := absTableU 2 26874 wheel2034At112Qs
private theorem wheel2034At112 : p109.wheel.CapTable wheel2034At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26874 wheel2034At112Qs (by decide +kernel)
private def wheel2034At128Qs : List (ℕ×ℕ) := [(2,7203),(1,7205),(3,7206),(2,7207),(10,7208),(6,7215),(28,7216),(5,7220),(2,7222),(2,7223),(14,7224),(14,7229),(6,7233),(1,7234),(6,7235),(9,7239)]
private def wheel2034At128Caps := absTableU 2 26986 wheel2034At128Qs
private theorem wheel2034At128 : p109.wheel.CapTable wheel2034At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26986 wheel2034At128Qs (by decide +kernel)
private def wheel2034At144Qs : List (ℕ×ℕ) := [(6,7242),(3,7243),(28,7244),(11,7249),(2,7251),(12,7253),(1,7254),(15,7255),(5,7257),(5,7259),(14,7260),(16,7264),(0,7269),(5,7270),(2,7273),(0,7275)]
private def wheel2034At144Caps := absTableU 2 27113 wheel2034At144Qs
private theorem wheel2034At144 : p109.wheel.CapTable wheel2034At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27113 wheel2034At144Qs (by decide +kernel)
private def wheel2034At160Qs : List (ℕ×ℕ) := [(30,7276),(5,7279),(16,7280),(3,7283),(3,7284),(14,7286),(2,7289),(11,7291),(16,7292),(8,7296),(20,7300),(4,7303),(3,7305),(8,7306),(14,7308),(8,7311)]
private def wheel2034At160Caps := absTableU 2 27254 wheel2034At160Qs
private theorem wheel2034At160 : p109.wheel.CapTable wheel2034At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27254 wheel2034At160Qs (by decide +kernel)
private def wheel2034At176Qs : List (ℕ×ℕ) := [(7,7314),(6,7318),(0,7320),(1,7322),(5,7323),(6,7324),(6,7324),(6,7326),(2,7329),(22,7330),(15,7332),(6,7337),(7,7340),(2,7342),(8,7343),(11,7347)]
private def wheel2034At176Caps := absTableU 2 27435 wheel2034At176Qs
private theorem wheel2034At176 : p109.wheel.CapTable wheel2034At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27435 wheel2034At176Qs (by decide +kernel)
private def wheel2034At192Qs : List (ℕ×ℕ) := [(2,7351),(5,7352),(11,7355),(20,7359),(19,7363),(6,7364),(0,7365),(7,7366),(11,7367),(2,7367),(2,7368),(2,7369),(20,7371),(27,7374),(13,7380),(5,7385)]
private def wheel2034At192Caps := absTableU 2 27561 wheel2034At192Qs
private theorem wheel2034At192 : p109.wheel.CapTable wheel2034At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27561 wheel2034At192Qs (by decide +kernel)
private def wheel2034At208Qs : List (ℕ×ℕ) := [(3,7387),(11,7387),(14,7391),(1,7394),(25,7396),(4,7401),(6,7404),(2,7405),(1,7406),(14,7408),(53,7410),(20,7425),(15,7431),(4,7433),(4,7434),(1,7436)]
private def wheel2034At208Caps := absTableU 2 27729 wheel2034At208Qs
private theorem wheel2034At208 : p109.wheel.CapTable wheel2034At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27729 wheel2034At208Qs (by decide +kernel)
private def wheel2034At224Qs : List (ℕ×ℕ) := [(34,7437),(5,7440),(14,7442),(13,7445),(8,7447),(5,7451),(15,7451),(33,7455),(30,7464),(3,7470),(0,7472),(3,7473),(42,7474),(29,7484),(4,7492),(9,7495)]
private def wheel2034At224Caps := absTableU 2 27923 wheel2034At224Qs
private theorem wheel2034At224 : p109.wheel.CapTable wheel2034At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27923 wheel2034At224Qs (by decide +kernel)
private def wheel2034At240Qs : List (ℕ×ℕ) := [(23,7496),(10,7498),(29,7501),(13,7514),(12,7518),(51,7519),(7,7533),(29,7535),(1,7543),(4,7544),(61,7545),(21,7558),(3,7564),(51,7565),(22,7579),(17,7586)]
private def wheel2034At240Caps := absTableU 2 28186 wheel2034At240Qs
private theorem wheel2034At240 : p109.wheel.CapTable wheel2034At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28186 wheel2034At240Qs (by decide +kernel)
private def wheel2034At256Qs : List (ℕ×ℕ) := [(49,7594),(43,7607),(48,7615),(11,7626),(31,7630),(93,7644),(0,7664)]
private def wheel2034At256Caps := absTableU 2 28556 wheel2034At256Qs
private theorem wheel2034At256 : p109.wheel.CapTable wheel2034At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28556 wheel2034At256Qs (by decide +kernel)
def C2034 : List (ℕ×ℕ) := [wheel2034At0Caps,wheel2034At16Caps,wheel2034At32Caps,wheel2034At48Caps,wheel2034At64Caps,wheel2034At80Caps,wheel2034At96Caps,wheel2034At112Caps,wheel2034At128Caps,wheel2034At144Caps,wheel2034At160Caps,wheel2034At176Caps,wheel2034At192Caps,wheel2034At208Caps,wheel2034At224Caps,wheel2034At240Caps,wheel2034At256Caps].flatten
private theorem caps2034 : p109.wheel.CapTable C2034 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2034At0 item hit
  · exact wheel2034At16 item hit
  · exact wheel2034At32 item hit
  · exact wheel2034At48 item hit
  · exact wheel2034At64 item hit
  · exact wheel2034At80 item hit
  · exact wheel2034At96 item hit
  · exact wheel2034At112 item hit
  · exact wheel2034At128 item hit
  · exact wheel2034At144 item hit
  · exact wheel2034At160 item hit
  · exact wheel2034At176 item hit
  · exact wheel2034At192 item hit
  · exact wheel2034At208 item hit
  · exact wheel2034At224 item hit
  · exact wheel2034At240 item hit
  · exact wheel2034At256 item hit
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1242630812456000000 279621000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p109.wheel.CapTable C2034 := caps2034
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux203LightWAt1892t2302Part8
end
section
namespace ClosedCusp.Aux203LightWAt1892t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At203To204Span3 Aux203WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(73,6443),(8,6461),(70,6464),(8,6481),(12,6482),(41,6487),(4,6500),(18,6502),(16,6506),(20,6512),(5,6517),(4,6519),(29,6520),(16,6528),(7,6533),(14,6534),(1,6538),(34,6539),(5,6547),(5,6549),(34,6552),(2,6557),(27,6558),(11,6564),(14,6565),(5,6569),(4,6571),(13,6572),(24,6576),(8,6581),(2,6585),(15,6586),(4,6591),(8,6593),(2,6594),(14,6595),(23,6600),(0,6607),(16,6608),(23,6615),(8,6616),(12,6619),(4,6620),(2,6622),(3,6623),(8,6624),(5,6626),(17,6628),(2,6632),(5,6634),(18,6637),(13,6641),(10,6644),(3,6646),(10,6648),(3,6649),(5,6650),(0,6652),(20,6653),(21,6659),(3,6662),(8,6664),(7,6665),(7,6667),(0,6670),(4,6671),(2,6672),(11,6673),(10,6674),(1,6677),(2,6678),(26,6679),(12,6681),(13,6684),(0,6685),(5,6687),(2,6690),(1,6691),(5,6692),(21,6694),(5,6700),(4,6701),(14,6702),(5,6707),(10,6708),(3,6711),(20,6712),(8,6715),(2,6720),(2,6722),(0,6724),(33,6725),(6,6729),(0,6731),(2,6732),(1,6733),(1,6734),(1,6735),(16,6736),(17,6737),(5,6742),(16,6744),(1,6749),(1,6750),(3,6751),(10,6753),(3,6756),(16,6758),(0,6764),(1,6765),(5,6767),(3,6768),(8,6769),(10,6772),(9,6773),(1,6774),(0,6775),(7,6776),(0,6778),(1,6779),(2,6780),(3,6781),(17,6782),(1,6785),(5,6786),(19,6788),(0,6791),(0,6792),(5,6793),(4,6795),(2,6796),(5,6797),(3,6798),(4,6800),(7,6802),(1,6804),(1,6805),(11,6806),(0,6808),(1,6809),(2,6810),(10,6811),(9,6814),(14,6815),(6,6819),(2,6821),(5,6822),(1,6824),(2,6825),(6,6826),(17,6828),(1,6833),(8,6834),(2,6836),(4,6837),(1,6839),(10,6840),(4,6842),(1,6844),(2,6845),(9,6846),(2,6849),(4,6850),(1,6852),(20,6853),(8,6856),(8,6858),(6,6860),(25,6861),(1,6864),(21,6865),(10,6867),(2,6871),(7,6872),(3,6873),(18,6874),(32,6877),(3,6884),(14,6885),(5,6887),(5,6889),(0,6891),(10,6892),(7,6894),(4,6896),(7,6899),(17,6904),(8,6907),(4,6911),(14,6913),(3,6919),(23,6920),(28,6921),(6,6926),(19,6927),(3,6931),(1,6933),(5,6933),(0,6935),(5,6936),(32,6938),(35,6946),(19,6954),(2,6960),(6,6961),(20,6963),(1,6966),(5,6967),(20,6969),(0,6973),(3,6974),(13,6976),(35,6976),(9,6982),(6,6986),(16,6989),(48,6993),(0,7002),(34,7003),(2,7012),(9,7013),(8,7018),(19,7020),(42,7024),(31,7038),(9,7046),(14,7048),(4,7052),(5,7053),(17,7055),(3,7059),(5,7061),(75,7063),(31,7083),(14,7087),(2,7090),(1,7091),(33,7093),(7,7097),(77,7100),(38,7123),(11,7131),(35,7137),(9,7142),(75,7146),(21,7170),(65,7175),(0,7190)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(73,6443),(8,6461),(70,6464),(8,6481),(12,6482),(41,6487),(4,6500),(18,6502),(16,6506),(20,6512),(5,6517),(4,6519),(29,6520),(16,6528),(7,6533),(14,6534)]
private def wheel2036At0Caps := absTableU 2 23942 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23942 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(1,6538),(34,6539),(5,6547),(5,6549),(34,6552),(2,6557),(27,6558),(11,6564),(14,6565),(5,6569),(4,6571),(13,6572),(24,6576),(8,6581),(2,6585),(15,6586)]
private def wheel2036At16Caps := absTableU 2 24303 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24303 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(4,6591),(8,6593),(2,6594),(14,6595),(23,6600),(0,6607),(16,6608),(23,6615),(8,6616),(12,6619),(4,6620),(2,6622),(3,6623),(8,6624),(5,6626),(17,6628)]
private def wheel2036At32Caps := absTableU 2 24523 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24523 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(2,6632),(5,6634),(18,6637),(13,6641),(10,6644),(3,6646),(10,6648),(3,6649),(5,6650),(0,6652),(20,6653),(21,6659),(3,6662),(8,6664),(7,6665),(7,6667)]
private def wheel2036At48Caps := absTableU 2 24688 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24688 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(0,6670),(4,6671),(2,6672),(11,6673),(10,6674),(1,6677),(2,6678),(26,6679),(12,6681),(13,6684),(0,6685),(5,6687),(2,6690),(1,6691),(5,6692),(21,6694)]
private def wheel2036At64Caps := absTableU 2 24839 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24839 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(5,6700),(4,6701),(14,6702),(5,6707),(10,6708),(3,6711),(20,6712),(8,6715),(2,6720),(2,6722),(0,6724),(33,6725),(6,6729),(0,6731),(2,6732),(1,6733)]
private def wheel2036At80Caps := absTableU 2 24970 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24970 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(1,6734),(1,6735),(16,6736),(17,6737),(5,6742),(16,6744),(1,6749),(1,6750),(3,6751),(10,6753),(3,6756),(16,6758),(0,6764),(1,6765),(5,6767),(3,6768)]
private def wheel2036At96Caps := absTableU 2 25101 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25101 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(8,6769),(10,6772),(9,6773),(1,6774),(0,6775),(7,6776),(0,6778),(1,6779),(2,6780),(3,6781),(17,6782),(1,6785),(5,6786),(19,6788),(0,6791),(0,6792)]
private def wheel2036At112Caps := absTableU 2 25216 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25216 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(5,6793),(4,6795),(2,6796),(5,6797),(3,6798),(4,6800),(7,6802),(1,6804),(1,6805),(11,6806),(0,6808),(1,6809),(2,6810),(10,6811),(9,6814),(14,6815)]
private def wheel2036At128Caps := absTableU 2 25315 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25315 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(6,6819),(2,6821),(5,6822),(1,6824),(2,6825),(6,6826),(17,6828),(1,6833),(8,6834),(2,6836),(4,6837),(1,6839),(10,6840),(4,6842),(1,6844),(2,6845)]
private def wheel2036At144Caps := absTableU 2 25410 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25410 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(9,6846),(2,6849),(4,6850),(1,6852),(20,6853),(8,6856),(8,6858),(6,6860),(25,6861),(1,6864),(21,6865),(10,6867),(2,6871),(7,6872),(3,6873),(18,6874)]
private def wheel2036At160Caps := absTableU 2 25498 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25498 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(32,6877),(3,6884),(14,6885),(5,6887),(5,6889),(0,6891),(10,6892),(7,6894),(4,6896),(7,6899),(17,6904),(8,6907),(4,6911),(14,6913),(3,6919),(23,6920)]
private def wheel2036At176Caps := absTableU 2 25659 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25659 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(28,6921),(6,6926),(19,6927),(3,6931),(1,6933),(5,6933),(0,6935),(5,6936),(32,6938),(35,6946),(19,6954),(2,6960),(6,6961),(20,6963),(1,6966),(5,6967)]
private def wheel2036At192Caps := absTableU 2 25831 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25831 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(20,6969),(0,6973),(3,6974),(13,6976),(35,6976),(9,6982),(6,6986),(16,6989),(48,6993),(0,7002),(34,7003),(2,7012),(9,7013),(8,7018),(19,7020),(42,7024)]
private def wheel2036At208Caps := absTableU 2 26034 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26034 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(31,7038),(9,7046),(14,7048),(4,7052),(5,7053),(17,7055),(3,7059),(5,7061),(75,7063),(31,7083),(14,7087),(2,7090),(1,7091),(33,7093),(7,7097),(77,7100)]
private def wheel2036At224Caps := absTableU 2 26314 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26314 wheel2036At224Qs (by decide +kernel)
private def wheel2036At240Qs : List (ℕ×ℕ) := [(38,7123),(11,7131),(35,7137),(9,7142),(75,7146),(21,7170),(65,7175),(0,7190)]
private def wheel2036At240Caps := absTableU 2 26658 wheel2036At240Qs
private theorem wheel2036At240 : p109.wheel.CapTable wheel2036At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26658 wheel2036At240Qs (by decide +kernel)
def C2036 : List (ℕ×ℕ) := [wheel2036At0Caps,wheel2036At16Caps,wheel2036At32Caps,wheel2036At48Caps,wheel2036At64Caps,wheel2036At80Caps,wheel2036At96Caps,wheel2036At112Caps,wheel2036At128Caps,wheel2036At144Caps,wheel2036At160Caps,wheel2036At176Caps,wheel2036At192Caps,wheel2036At208Caps,wheel2036At224Caps,wheel2036At240Caps].flatten
private theorem caps2036 : p109.wheel.CapTable C2036 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2036At0 item hit
  · exact wheel2036At16 item hit
  · exact wheel2036At32 item hit
  · exact wheel2036At48 item hit
  · exact wheel2036At64 item hit
  · exact wheel2036At80 item hit
  · exact wheel2036At96 item hit
  · exact wheel2036At112 item hit
  · exact wheel2036At128 item hit
  · exact wheel2036At144 item hit
  · exact wheel2036At160 item hit
  · exact wheel2036At176 item hit
  · exact wheel2036At192 item hit
  · exact wheel2036At208 item hit
  · exact wheel2036At224 item hit
  · exact wheel2036At240 item hit
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1239883463323000000 278989000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(61,6044),(0,6060),(69,6061),(4,6075),(3,6077),(34,6079),(4,6094),(2,6095),(15,6096),(44,6098),(1,6105),(24,6106),(5,6114),(23,6115),(4,6121),(12,6124),(4,6126),(12,6127),(26,6132),(4,6136),(9,6137),(1,6140),(2,6141),(9,6143),(8,6145),(35,6150),(2,6155),(1,6156),(2,6159),(15,6160),(1,6166),(23,6167),(11,6170),(2,6173),(8,6174),(30,6178),(2,6182),(1,6184),(18,6185),(2,6189),(7,6191),(3,6194),(5,6196),(20,6197),(10,6200),(6,6203),(4,6206),(0,6207),(6,6209),(7,6210),(19,6212),(2,6214),(6,6215),(4,6217),(6,6218),(1,6220),(12,6221),(7,6225),(6,6227),(4,6229),(6,6230),(1,6231),(2,6232),(15,6233),(4,6235),(1,6237),(6,6239),(8,6242),(5,6245),(4,6246),(10,6248),(1,6250),(21,6252),(1,6254),(0,6256),(6,6257),(10,6258),(1,6260),(2,6261),(11,6262),(0,6263),(1,6264),(26,6265),(21,6268),(2,6272),(4,6273),(1,6275),(3,6276),(2,6277),(35,6279),(12,6285),(3,6287),(1,6288),(5,6290),(2,6292),(11,6294),(1,6297),(2,6298),(6,6299),(7,6301),(4,6303),(1,6305),(7,6306),(9,6309),(8,6310),(11,6312),(26,6317),(5,6318),(1,6319),(2,6320),(11,6321),(3,6322),(4,6324),(2,6326),(0,6327),(17,6328),(7,6331),(0,6333),(5,6334),(19,6335),(15,6340),(1,6344),(8,6345),(2,6348),(2,6350),(21,6351),(10,6353),(5,6356),(2,6358),(0,6359),(1,6360),(1,6361),(3,6362),(5,6364),(5,6366),(1,6369),(6,6370),(7,6371),(7,6372),(17,6373),(1,6377),(24,6378),(1,6382),(12,6383),(13,6386),(2,6389),(0,6392),(26,6393),(11,6398),(1,6401),(2,6402),(0,6403),(5,6404),(9,6407),(6,6409),(36,6411),(3,6417),(3,6419),(2,6420),(15,6421),(9,6425),(3,6426),(0,6427),(2,6428),(26,6429),(1,6437),(28,6438),(5,6443),(9,6444),(4,6446),(7,6448),(19,6449),(6,6455),(17,6456),(2,6461),(13,6464),(2,6467),(0,6468),(3,6469),(19,6471),(2,6477),(32,6478),(20,6482),(13,6487),(2,6492),(16,6493),(0,6496),(9,6497),(1,6501),(9,6502),(8,6505),(7,6506),(6,6508),(22,6511),(5,6517),(4,6519),(19,6520),(14,6524),(21,6530),(14,6535),(19,6539),(1,6541),(3,6542),(1,6544),(4,6545),(7,6546),(43,6549),(18,6558),(27,6563),(7,6568),(4,6569),(5,6570),(11,6572),(19,6575),(6,6581),(27,6581),(25,6591),(9,6597),(7,6601),(18,6603),(1,6610),(4,6611),(52,6613),(21,6621),(19,6627),(28,6632),(8,6642),(66,6644),(12,6660),(21,6662),(2,6666),(39,6667),(14,6677),(56,6681),(22,6693),(27,6700),(52,6706),(53,6720),(26,6734),(0,6740)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(61,6044),(0,6060),(69,6061),(4,6075),(3,6077),(34,6079),(4,6094),(2,6095),(15,6096),(44,6098),(1,6105),(24,6106),(5,6114),(23,6115),(4,6121),(12,6124)]
private def wheel2038At0Caps := absTableU 2 22345 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22345 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(4,6126),(12,6127),(26,6132),(4,6136),(9,6137),(1,6140),(2,6141),(9,6143),(8,6145),(35,6150),(2,6155),(1,6156),(2,6159),(15,6160),(1,6166),(23,6167)]
private def wheel2038At16Caps := absTableU 2 22666 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22666 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(11,6170),(2,6173),(8,6174),(30,6178),(2,6182),(1,6184),(18,6185),(2,6189),(7,6191),(3,6194),(5,6196),(20,6197),(10,6200),(6,6203),(4,6206),(0,6207)]
private def wheel2038At32Caps := absTableU 2 22836 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22836 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(6,6209),(7,6210),(19,6212),(2,6214),(6,6215),(4,6217),(6,6218),(1,6220),(12,6221),(7,6225),(6,6227),(4,6229),(6,6230),(1,6231),(2,6232),(15,6233)]
private def wheel2038At48Caps := absTableU 2 22981 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22981 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(4,6235),(1,6237),(6,6239),(8,6242),(5,6245),(4,6246),(10,6248),(1,6250),(21,6252),(1,6254),(0,6256),(6,6257),(10,6258),(1,6260),(2,6261),(11,6262)]
private def wheel2038At64Caps := absTableU 2 23101 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23101 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(0,6263),(1,6264),(26,6265),(21,6268),(2,6272),(4,6273),(1,6275),(3,6276),(2,6277),(35,6279),(12,6285),(3,6287),(1,6288),(5,6290),(2,6292),(11,6294)]
private def wheel2038At80Caps := absTableU 2 23208 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23208 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(1,6297),(2,6298),(6,6299),(7,6301),(4,6303),(1,6305),(7,6306),(9,6309),(8,6310),(11,6312),(26,6317),(5,6318),(1,6319),(2,6320),(11,6321),(3,6322)]
private def wheel2038At96Caps := absTableU 2 23353 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23353 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(4,6324),(2,6326),(0,6327),(17,6328),(7,6331),(0,6333),(5,6334),(19,6335),(15,6340),(1,6344),(8,6345),(2,6348),(2,6350),(21,6351),(10,6353),(5,6356)]
private def wheel2038At112Caps := absTableU 2 23473 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23473 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(2,6358),(0,6359),(1,6360),(1,6361),(3,6362),(5,6364),(5,6366),(1,6369),(6,6370),(7,6371),(7,6372),(17,6373),(1,6377),(24,6378),(1,6382),(12,6383)]
private def wheel2038At128Caps := absTableU 2 23607 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23607 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(13,6386),(2,6389),(0,6392),(26,6393),(11,6398),(1,6401),(2,6402),(0,6403),(5,6404),(9,6407),(6,6409),(36,6411),(3,6417),(3,6419),(2,6420),(15,6421)]
private def wheel2038At144Caps := absTableU 2 23716 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23716 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(9,6425),(3,6426),(0,6427),(2,6428),(26,6429),(1,6437),(28,6438),(5,6443),(9,6444),(4,6446),(7,6448),(19,6449),(6,6455),(17,6456),(2,6461),(13,6464)]
private def wheel2038At160Caps := absTableU 2 23866 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23866 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(2,6467),(0,6468),(3,6469),(19,6471),(2,6477),(32,6478),(20,6482),(13,6487),(2,6492),(16,6493),(0,6496),(9,6497),(1,6501),(9,6502),(8,6505),(7,6506)]
private def wheel2038At176Caps := absTableU 2 24033 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24033 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(6,6508),(22,6511),(5,6517),(4,6519),(19,6520),(14,6524),(21,6530),(14,6535),(19,6539),(1,6541),(3,6542),(1,6544),(4,6545),(7,6546),(43,6549),(18,6558)]
private def wheel2038At192Caps := absTableU 2 24192 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24192 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(27,6563),(7,6568),(4,6569),(5,6570),(11,6572),(19,6575),(6,6581),(27,6581),(25,6591),(9,6597),(7,6601),(18,6603),(1,6610),(4,6611),(52,6613),(21,6621)]
private def wheel2038At208Caps := absTableU 2 24409 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24409 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(19,6627),(28,6632),(8,6642),(66,6644),(12,6660),(21,6662),(2,6666),(39,6667),(14,6677),(56,6681),(22,6693),(27,6700),(52,6706),(53,6720),(26,6734),(0,6740)]
private def wheel2038At224Caps := absTableU 2 24668 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24668 wheel2038At224Qs (by decide +kernel)
def C2038 : List (ℕ×ℕ) := [wheel2038At0Caps,wheel2038At16Caps,wheel2038At32Caps,wheel2038At48Caps,wheel2038At64Caps,wheel2038At80Caps,wheel2038At96Caps,wheel2038At112Caps,wheel2038At128Caps,wheel2038At144Caps,wheel2038At160Caps,wheel2038At176Caps,wheel2038At192Caps,wheel2038At208Caps,wheel2038At224Caps].flatten
private theorem caps2038 : p109.wheel.CapTable C2038 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2038At0 item hit
  · exact wheel2038At16 item hit
  · exact wheel2038At32 item hit
  · exact wheel2038At48 item hit
  · exact wheel2038At64 item hit
  · exact wheel2038At80 item hit
  · exact wheel2038At96 item hit
  · exact wheel2038At112 item hit
  · exact wheel2038At128 item hit
  · exact wheel2038At144 item hit
  · exact wheel2038At160 item hit
  · exact wheel2038At176 item hit
  · exact wheel2038At192 item hit
  · exact wheel2038At208 item hit
  · exact wheel2038At224 item hit
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1236191907191000000 278360000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(70,5671),(13,5685),(39,5688),(5,5704),(26,5706),(29,5715),(3,5719),(10,5720),(48,5724),(1,5732),(9,5734),(1,5735),(30,5737),(7,5748),(14,5750),(0,5752),(10,5753),(21,5757),(1,5760),(11,5761),(21,5763),(10,5768),(17,5770),(11,5775),(23,5776),(26,5783),(11,5787),(2,5792),(9,5793),(5,5797),(7,5798),(14,5799),(36,5803),(0,5811),(10,5812),(2,5814),(8,5816),(1,5817),(11,5818),(24,5820),(13,5827),(2,5831),(0,5832),(0,5833),(5,5834),(10,5835),(22,5837),(8,5842),(1,5846),(7,5847),(2,5849),(7,5850),(2,5852),(2,5853),(2,5854),(5,5856),(18,5858),(1,5862),(24,5863),(10,5864),(0,5869),(4,5870),(0,5871),(13,5872),(0,5873),(1,5874),(2,5876),(5,5877),(8,5880),(5,5884),(2,5886),(32,5887),(8,5889),(2,5892),(7,5893),(6,5895),(9,5896),(7,5899),(0,5902),(1,5903),(11,5904),(6,5906),(2,5907),(6,5908),(2,5911),(3,5912),(18,5914),(1,5915),(8,5917),(3,5921),(1,5924),(2,5925),(2,5926),(7,5927),(1,5928),(1,5929),(6,5930),(7,5931),(9,5933),(18,5934),(6,5937),(4,5938),(22,5939),(5,5942),(7,5943),(5,5945),(14,5949),(0,5953),(1,5954),(0,5955),(13,5956),(16,5959),(4,5962),(7,5964),(14,5967),(4,5971),(12,5973),(9,5976),(1,5979),(1,5980),(6,5981),(37,5982),(6,5987),(20,5988),(4,5991),(1,5992),(2,5993),(7,5994),(6,5997),(2,6000),(26,6001),(5,6007),(0,6010),(4,6011),(19,6014),(3,6015),(2,6018),(4,6020),(6,6022),(1,6024),(14,6025),(1,6027),(33,6028),(0,6036),(17,6037),(1,6040),(6,6041),(2,6044),(5,6045),(1,6047),(1,6048),(21,6049),(14,6052),(2,6054),(2,6056),(6,6057),(4,6061),(14,6063),(12,6066),(10,6068),(2,6070),(22,6071),(8,6075),(7,6079),(4,6081),(0,6083),(3,6084),(16,6085),(25,6094),(17,6099),(5,6100),(6,6101),(20,6103),(16,6108),(0,6113),(5,6114),(8,6115),(10,6116),(6,6120),(13,6123),(0,6125),(5,6126),(37,6128),(6,6135),(26,6138),(1,6146),(0,6147),(0,6148),(18,6149),(8,6151),(12,6153),(0,6156),(17,6158),(37,6165),(8,6172),(7,6176),(4,6179),(1,6180),(22,6181),(2,6183),(20,6185),(0,6190),(17,6191),(10,6197),(27,6198),(4,6206),(29,6207),(5,6214),(23,6214),(12,6221),(4,6225),(24,6226),(20,6233),(3,6236),(48,6239),(12,6254),(1,6254),(59,6256),(17,6266),(55,6270),(19,6285),(54,6287),(74,6307),(0,6321)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(70,5671),(13,5685),(39,5688),(5,5704),(26,5706),(29,5715),(3,5719),(10,5720),(48,5724),(1,5732),(9,5734),(1,5735),(30,5737),(7,5748),(14,5750),(0,5752)]
private def wheel2040At0Caps := absTableU 2 20857 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20857 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(10,5753),(21,5757),(1,5760),(11,5761),(21,5763),(10,5768),(17,5770),(11,5775),(23,5776),(26,5783),(11,5787),(2,5792),(9,5793),(5,5797),(7,5798),(14,5799)]
private def wheel2040At16Caps := absTableU 2 21178 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21178 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(36,5803),(0,5811),(10,5812),(2,5814),(8,5816),(1,5817),(11,5818),(24,5820),(13,5827),(2,5831),(0,5832),(0,5833),(5,5834),(10,5835),(22,5837),(8,5842)]
private def wheel2040At32Caps := absTableU 2 21393 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21393 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(1,5846),(7,5847),(2,5849),(7,5850),(2,5852),(2,5853),(2,5854),(5,5856),(18,5858),(1,5862),(24,5863),(10,5864),(0,5869),(4,5870),(0,5871),(13,5872)]
private def wheel2040At48Caps := absTableU 2 21561 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21561 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(0,5873),(1,5874),(2,5876),(5,5877),(8,5880),(5,5884),(2,5886),(32,5887),(8,5889),(2,5892),(7,5893),(6,5895),(9,5896),(7,5899),(0,5902),(1,5903)]
private def wheel2040At64Caps := absTableU 2 21675 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21675 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(11,5904),(6,5906),(2,5907),(6,5908),(2,5911),(3,5912),(18,5914),(1,5915),(8,5917),(3,5921),(1,5924),(2,5925),(2,5926),(7,5927),(1,5928),(1,5929)]
private def wheel2040At80Caps := absTableU 2 21786 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21786 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(6,5930),(7,5931),(9,5933),(18,5934),(6,5937),(4,5938),(22,5939),(5,5942),(7,5943),(5,5945),(14,5949),(0,5953),(1,5954),(0,5955),(13,5956),(16,5959)]
private def wheel2040At96Caps := absTableU 2 21876 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21876 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(4,5962),(7,5964),(14,5967),(4,5971),(12,5973),(9,5976),(1,5979),(1,5980),(6,5981),(37,5982),(6,5987),(20,5988),(4,5991),(1,5992),(2,5993),(7,5994)]
private def wheel2040At112Caps := absTableU 2 22025 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22025 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(6,5997),(2,6000),(26,6001),(5,6007),(0,6010),(4,6011),(19,6014),(3,6015),(2,6018),(4,6020),(6,6022),(1,6024),(14,6025),(1,6027),(33,6028),(0,6036)]
private def wheel2040At128Caps := absTableU 2 22176 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22176 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(17,6037),(1,6040),(6,6041),(2,6044),(5,6045),(1,6047),(1,6048),(21,6049),(14,6052),(2,6054),(2,6056),(6,6057),(4,6061),(14,6063),(12,6066),(10,6068)]
private def wheel2040At144Caps := absTableU 2 22318 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22318 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(2,6070),(22,6071),(8,6075),(7,6079),(4,6081),(0,6083),(3,6084),(16,6085),(25,6094),(17,6099),(5,6100),(6,6101),(20,6103),(16,6108),(0,6113),(5,6114)]
private def wheel2040At160Caps := absTableU 2 22452 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22452 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(8,6115),(10,6116),(6,6120),(13,6123),(0,6125),(5,6126),(37,6128),(6,6135),(26,6138),(1,6146),(0,6147),(0,6148),(18,6149),(8,6151),(12,6153),(0,6156)]
private def wheel2040At176Caps := absTableU 2 22624 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22624 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(17,6158),(37,6165),(8,6172),(7,6176),(4,6179),(1,6180),(22,6181),(2,6183),(20,6185),(0,6190),(17,6191),(10,6197),(27,6198),(4,6206),(29,6207),(5,6214)]
private def wheel2040At192Caps := absTableU 2 22790 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22790 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(23,6214),(12,6221),(4,6225),(24,6226),(20,6233),(3,6236),(48,6239),(12,6254),(1,6254),(59,6256),(17,6266),(55,6270),(19,6285),(54,6287),(74,6307),(0,6321)]
private def wheel2040At208Caps := absTableU 2 23016 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23016 wheel2040At208Qs (by decide +kernel)
def C2040 : List (ℕ×ℕ) := [wheel2040At0Caps,wheel2040At16Caps,wheel2040At32Caps,wheel2040At48Caps,wheel2040At64Caps,wheel2040At80Caps,wheel2040At96Caps,wheel2040At112Caps,wheel2040At128Caps,wheel2040At144Caps,wheel2040At160Caps,wheel2040At176Caps,wheel2040At192Caps,wheel2040At208Caps].flatten
private theorem caps2040 : p109.wheel.CapTable C2040 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2040At0 item hit
  · exact wheel2040At16 item hit
  · exact wheel2040At32 item hit
  · exact wheel2040At48 item hit
  · exact wheel2040At64 item hit
  · exact wheel2040At80 item hit
  · exact wheel2040At96 item hit
  · exact wheel2040At112 item hit
  · exact wheel2040At128 item hit
  · exact wheel2040At144 item hit
  · exact wheel2040At160 item hit
  · exact wheel2040At176 item hit
  · exact wheel2040At192 item hit
  · exact wheel2040At208 item hit
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1232957995233000000 277732000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(41,5326),(26,5341),(28,5346),(0,5356),(32,5357),(22,5365),(13,5370),(34,5372),(16,5383),(0,5386),(1,5387),(12,5388),(29,5391),(1,5401),(1,5402),(1,5403),(17,5404),(19,5410),(1,5412),(12,5413),(2,5416),(11,5418),(2,5420),(4,5423),(4,5424),(1,5425),(27,5426),(11,5431),(4,5432),(0,5433),(8,5434),(20,5437),(29,5440),(1,5445),(2,5446),(5,5447),(14,5449),(1,5452),(25,5453),(1,5461),(8,5463),(2,5465),(3,5466),(5,5469),(10,5473),(0,5475),(16,5477),(26,5480),(2,5482),(0,5483),(2,5484),(2,5485),(1,5486),(2,5487),(20,5488),(8,5491),(0,5494),(1,5495),(8,5496),(25,5497),(1,5501),(4,5502),(0,5504),(7,5505),(3,5507),(4,5509),(0,5511),(15,5512),(4,5516),(1,5518),(5,5519),(12,5520),(4,5521),(2,5522),(3,5524),(1,5525),(2,5526),(0,5527),(13,5528),(21,5530),(1,5533),(2,5534),(3,5536),(2,5537),(4,5538),(5,5539),(3,5541),(2,5542),(1,5543),(5,5544),(11,5546),(7,5548),(10,5550),(1,5552),(8,5553),(0,5556),(3,5557),(4,5559),(12,5561),(2,5563),(6,5564),(0,5567),(1,5568),(16,5569),(3,5570),(10,5571),(12,5572),(12,5575),(1,5576),(3,5577),(2,5579),(1,5580),(14,5581),(0,5584),(6,5585),(1,5587),(1,5588),(2,5589),(2,5591),(14,5593),(6,5595),(4,5596),(0,5598),(10,5599),(3,5601),(4,5602),(8,5605),(0,5607),(2,5608),(14,5611),(5,5612),(4,5615),(17,5616),(6,5618),(7,5620),(14,5622),(1,5625),(6,5626),(14,5630),(2,5632),(0,5633),(4,5634),(3,5635),(5,5637),(19,5639),(5,5641),(2,5644),(5,5646),(14,5647),(2,5649),(3,5650),(4,5651),(13,5652),(1,5654),(14,5655),(1,5658),(9,5659),(4,5661),(3,5662),(2,5665),(1,5666),(2,5667),(11,5668),(21,5670),(8,5674),(8,5676),(5,5678),(17,5681),(1,5685),(30,5686),(9,5690),(1,5692),(5,5693),(4,5695),(2,5698),(4,5699),(1,5700),(0,5701),(15,5702),(5,5708),(12,5710),(6,5714),(4,5716),(22,5717),(12,5721),(4,5724),(3,5725),(9,5727),(3,5729),(2,5730),(32,5731),(2,5735),(9,5738),(1,5739),(12,5741),(5,5747),(13,5749),(11,5753),(9,5755),(2,5757),(7,5758),(0,5761),(2,5762),(16,5763),(23,5764),(27,5771),(10,5778),(2,5780),(0,5781),(22,5782),(5,5783),(2,5786),(18,5787),(16,5792),(49,5797),(10,5811),(4,5812),(1,5814),(31,5815),(8,5823),(20,5824),(5,5828),(36,5832),(10,5841),(1,5843),(18,5844),(1,5847),(42,5848),(22,5863),(24,5869),(11,5871),(19,5877),(11,5880),(50,5887),(17,5896),(16,5902),(12,5905),(39,5911),(68,5922),(0,5941)]
def C2042 := absTableU 2 19504 qs2042
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1230642969655000000 277107000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p97.wheel.CapTable C2042 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19504 qs2042 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(55,4995),(3,5010),(46,5012),(7,5024),(6,5026),(37,5028),(12,5038),(6,5040),(7,5045),(10,5051),(2,5052),(14,5053),(12,5058),(1,5059),(2,5060),(19,5061),(7,5064),(13,5067),(0,5069),(14,5070),(8,5076),(2,5079),(1,5080),(9,5082),(1,5084),(22,5085),(1,5086),(8,5087),(10,5090),(3,5092),(4,5094),(9,5095),(25,5097),(9,5103),(1,5104),(9,5105),(1,5108),(3,5109),(4,5110),(4,5112),(35,5113),(0,5118),(5,5119),(6,5121),(10,5124),(9,5126),(10,5128),(0,5132),(1,5133),(3,5134),(7,5137),(0,5138),(25,5139),(5,5144),(0,5145),(7,5146),(8,5147),(0,5150),(1,5151),(3,5152),(19,5155),(0,5158),(19,5159),(11,5162),(2,5163),(6,5164),(10,5166),(6,5168),(1,5170),(4,5171),(1,5173),(7,5174),(2,5177),(11,5178),(12,5182),(4,5183),(0,5185),(7,5186),(11,5187),(2,5190),(3,5191),(4,5193),(0,5194),(5,5195),(1,5197),(12,5198),(4,5199),(12,5201),(1,5202),(3,5203),(6,5206),(2,5208),(10,5209),(4,5211),(2,5212),(3,5213),(2,5215),(13,5216),(2,5218),(1,5219),(4,5220),(1,5221),(5,5222),(1,5224),(2,5225),(12,5226),(3,5227),(2,5229),(11,5230),(10,5232),(9,5233),(2,5235),(4,5236),(9,5237),(2,5239),(5,5240),(8,5243),(2,5245),(5,5246),(6,5248),(1,5250),(5,5251),(14,5252),(5,5253),(12,5255),(4,5258),(1,5259),(2,5260),(14,5262),(2,5265),(11,5267),(3,5269),(3,5270),(3,5271),(20,5272),(2,5275),(4,5276),(9,5277),(6,5279),(4,5281),(8,5283),(3,5286),(16,5289),(6,5293),(1,5296),(0,5297),(17,5298),(1,5300),(11,5301),(0,5304),(9,5305),(4,5308),(1,5309),(21,5310),(2,5314),(13,5316),(5,5318),(0,5320),(10,5321),(7,5324),(3,5325),(6,5325),(5,5326),(1,5330),(2,5331),(0,5332),(1,5333),(21,5334),(2,5338),(4,5339),(5,5342),(22,5343),(1,5347),(11,5348),(1,5352),(12,5353),(9,5358),(21,5363),(0,5366),(11,5367),(1,5368),(6,5369),(12,5371),(3,5372),(0,5374),(4,5375),(23,5376),(0,5382),(11,5383),(4,5384),(2,5386),(11,5388),(3,5391),(3,5393),(7,5395),(10,5398),(3,5399),(10,5401),(17,5406),(2,5411),(26,5412),(2,5416),(12,5418),(1,5421),(9,5423),(1,5425),(0,5426),(3,5427),(22,5428),(21,5431),(2,5435),(3,5436),(10,5438),(7,5440),(2,5440),(37,5441),(13,5449),(0,5452),(8,5452),(19,5457),(12,5462),(0,5466),(2,5467),(16,5469),(44,5475),(11,5482),(5,5487),(0,5489),(20,5490),(16,5492),(24,5497),(20,5501),(24,5509),(17,5517),(4,5521),(58,5521),(3,5536),(59,5537),(43,5552),(19,5567),(0,5570)]
def C2044 := absTableU 2 18203 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1226654722572000000 276483000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p97.wheel.CapTable C2044 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18203 qs2044 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(52,4690),(9,4704),(60,4705),(7,4717),(14,4718),(23,4722),(26,4730),(8,4736),(5,4740),(27,4743),(4,4746),(21,4748),(1,4757),(11,4758),(34,4761),(1,4769),(14,4770),(5,4772),(5,4774),(21,4776),(7,4782),(7,4784),(23,4787),(6,4790),(20,4793),(1,4797),(0,4798),(1,4799),(17,4800),(8,4805),(5,4807),(11,4811),(13,4814),(6,4816),(18,4817),(1,4823),(7,4824),(8,4826),(10,4828),(5,4829),(2,4830),(4,4831),(0,4833),(16,4834),(0,4836),(1,4837),(20,4838),(8,4843),(2,4848),(6,4851),(2,4852),(2,4853),(1,4855),(2,4856),(6,4857),(1,4859),(9,4860),(1,4862),(6,4863),(6,4865),(2,4866),(1,4867),(0,4868),(0,4869),(2,4870),(2,4871),(12,4872),(1,4874),(2,4875),(17,4877),(2,4879),(0,4880),(2,4881),(5,4882),(5,4884),(5,4885),(2,4886),(1,4887),(6,4888),(2,4890),(4,4891),(2,4892),(8,4893),(3,4895),(4,4896),(0,4897),(1,4898),(3,4899),(13,4900),(0,4901),(11,4902),(8,4904),(13,4906),(2,4907),(5,4909),(4,4911),(8,4915),(7,4916),(4,4917),(0,4920),(4,4921),(12,4923),(7,4924),(5,4926),(1,4929),(4,4930),(1,4931),(2,4932),(17,4933),(2,4935),(12,4936),(2,4938),(0,4939),(1,4940),(5,4941),(5,4942),(13,4945),(8,4947),(6,4951),(19,4952),(0,4954),(16,4955),(5,4956),(9,4958),(2,4960),(11,4962),(6,4967),(22,4968),(1,4971),(0,4972),(1,4973),(5,4974),(6,4976),(5,4978),(1,4979),(17,4980),(0,4983),(9,4984),(26,4985),(12,4993),(1,4995),(6,4995),(5,4998),(5,5002),(27,5003),(7,5006),(0,5009),(1,5010),(1,5011),(9,5012),(21,5015),(4,5020),(15,5021),(1,5026),(31,5026),(6,5034),(12,5035),(3,5039),(1,5040),(1,5040),(2,5043),(6,5044),(17,5047),(24,5054),(26,5059),(3,5064),(2,5065),(14,5066),(3,5069),(4,5072),(6,5073),(7,5076),(0,5078),(41,5079),(8,5087),(3,5090),(27,5091),(17,5098),(2,5102),(14,5102),(2,5105),(6,5106),(8,5108),(20,5111),(13,5115),(7,5115),(25,5118),(10,5127),(14,5129),(8,5136),(0,5138),(33,5139),(12,5147),(5,5149),(39,5152),(2,5161),(23,5161),(31,5166),(12,5175),(19,5181),(25,5184),(33,5191),(25,5200),(59,5207),(0,5223)]
def C2046 := absTableU 2 16995 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1223946143517000000 275861000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16995 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(40,4398),(12,4408),(31,4411),(3,4420),(6,4422),(44,4423),(1,4432),(8,4433),(35,4435),(4,4446),(0,4447),(56,4448),(1,4457),(10,4458),(9,4460),(25,4463),(5,4473),(1,4475),(12,4476),(24,4481),(4,4484),(3,4485),(7,4486),(9,4490),(17,4491),(4,4496),(3,4497),(3,4500),(4,4502),(0,4505),(31,4506),(6,4508),(1,4509),(5,4510),(7,4513),(1,4515),(8,4516),(11,4518),(1,4520),(20,4521),(4,4523),(7,4524),(8,4526),(4,4529),(0,4531),(3,4532),(1,4533),(8,4535),(23,4537),(12,4542),(3,4545),(3,4546),(1,4548),(9,4549),(10,4550),(5,4551),(8,4553),(6,4555),(4,4558),(1,4560),(6,4561),(6,4562),(1,4564),(26,4566),(5,4571),(0,4572),(10,4573),(0,4577),(2,4578),(11,4579),(2,4582),(2,4583),(1,4584),(0,4585),(8,4586),(17,4588),(1,4592),(4,4593),(3,4594),(0,4595),(16,4596),(3,4598),(1,4600),(3,4601),(7,4602),(11,4603),(3,4605),(1,4607),(2,4608),(2,4609),(5,4610),(0,4611),(3,4612),(6,4614),(1,4616),(2,4617),(21,4619),(0,4622),(4,4623),(2,4624),(3,4625),(1,4626),(12,4627),(19,4628),(0,4634),(1,4635),(11,4636),(2,4637),(6,4639),(1,4641),(11,4642),(0,4645),(0,4646),(15,4648),(6,4650),(8,4653),(8,4656),(2,4658),(1,4659),(0,4661),(2,4662),(10,4663),(2,4664),(17,4665),(2,4666),(1,4668),(27,4669),(1,4673),(6,4674),(0,4675),(1,4676),(2,4677),(5,4679),(6,4681),(1,4682),(16,4683),(4,4688),(2,4689),(14,4691),(2,4697),(20,4698),(5,4701),(6,4703),(0,4704),(8,4705),(8,4705),(8,4706),(9,4708),(1,4710),(6,4711),(6,4712),(3,4713),(11,4714),(11,4716),(20,4719),(3,4724),(8,4728),(1,4729),(1,4730),(1,4731),(20,4732),(3,4735),(6,4737),(3,4740),(2,4742),(25,4744),(15,4745),(10,4752),(0,4755),(3,4757),(12,4759),(11,4762),(12,4764),(6,4766),(4,4769),(23,4771),(1,4776),(6,4777),(1,4779),(18,4780),(7,4784),(36,4787),(8,4795),(12,4797),(6,4801),(8,4802),(8,4805),(15,4807),(1,4814),(49,4814),(2,4826),(0,4827),(4,4827),(24,4828),(23,4833),(15,4839),(23,4842),(13,4853),(17,4858),(36,4864),(22,4874),(2,4879),(29,4880),(54,4889),(0,4902)]
def C2048 := absTableU 2 15856 qs2048
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1219633447811000000 275241000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p97.wheel.CapTable C2048 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15856 qs2048 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(37,4128),(7,4140),(25,4142),(1,4151),(19,4152),(9,4155),(17,4160),(5,4162),(20,4163),(26,4169),(2,4174),(21,4175),(5,4182),(4,4184),(3,4186),(7,4187),(11,4188),(19,4191),(1,4195),(2,4196),(1,4197),(3,4198),(1,4200),(26,4201),(0,4207),(0,4208),(1,4209),(1,4211),(1,4212),(21,4214),(0,4217),(1,4218),(13,4219),(7,4221),(9,4224),(6,4226),(12,4228),(1,4231),(3,4232),(1,4233),(2,4234),(1,4235),(16,4236),(2,4237),(1,4238),(0,4239),(17,4240),(7,4242),(0,4244),(1,4245),(9,4246),(4,4249),(2,4251),(1,4252),(2,4253),(9,4254),(2,4255),(9,4256),(5,4257),(1,4259),(11,4260),(9,4261),(7,4263),(0,4265),(4,4266),(0,4268),(19,4269),(14,4271),(6,4274),(11,4276),(2,4278),(2,4279),(14,4280),(13,4284),(0,4288),(7,4289),(6,4291),(1,4294),(3,4295),(4,4297),(5,4298),(8,4300),(4,4301),(0,4302),(2,4303),(11,4304),(6,4307),(7,4309),(5,4311),(11,4312),(1,4313),(1,4314),(2,4315),(14,4316),(2,4319),(7,4321),(3,4323),(2,4325),(2,4326),(1,4327),(5,4328),(5,4329),(6,4330),(1,4332),(2,4334),(0,4335),(14,4337),(1,4339),(2,4340),(9,4341),(1,4342),(20,4343),(0,4346),(8,4347),(4,4348),(3,4350),(4,4351),(3,4352),(2,4354),(1,4355),(22,4356),(6,4361),(2,4364),(0,4365),(9,4366),(3,4367),(7,4368),(3,4372),(2,4374),(0,4375),(14,4376),(9,4377),(6,4380),(0,4381),(7,4382),(10,4384),(3,4387),(9,4388),(8,4391),(6,4393),(2,4395),(3,4396),(5,4397),(1,4399),(6,4400),(11,4403),(3,4404),(13,4405),(0,4409),(8,4410),(2,4411),(5,4412),(11,4414),(14,4418),(6,4422),(2,4423),(0,4424),(8,4425),(2,4428),(15,4429),(12,4431),(7,4432),(11,4434),(6,4437),(4,4437),(2,4438),(2,4440),(3,4441),(10,4444),(16,4448),(14,4450),(8,4452),(15,4455),(9,4457),(1,4459),(2,4459),(7,4461),(18,4463),(14,4470),(1,4476),(35,4477),(8,4484),(2,4486),(2,4488),(1,4490),(9,4490),(4,4491),(25,4493),(6,4502),(2,4507),(38,4507),(7,4511),(3,4515),(3,4515),(8,4517),(14,4519),(18,4522),(11,4524),(32,4526),(5,4538),(19,4540),(15,4543),(14,4548),(28,4551),(21,4557),(4,4564),(45,4567),(37,4579),(12,4590),(0,4594)]
def C2050 := absTableU 2 14824 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1216295433197000000 274623000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14824 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux203WheelTails.admiss Aux203WheelTails.degree 204 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux203LightWAt1892t2302Part9
end
end

-- SmoothPrices.MiddleAux.R203.Physical540
section
namespace ClosedCusp.Aux203Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part4.paid1966
  · exact Aux203LightWAt1892t2302Part4.paid1968
  · exact Aux203LightWAt1892t2302Part4.paid1970
  · exact Aux203LightWAt1892t2302Part5.paid1972
  · exact Aux203LightWAt1892t2302Part5.paid1974
  · exact Aux203LightWAt1892t2302Part5.paid1976
  · exact Aux203LightWAt1892t2302Part5.paid1978
  · exact Aux203LightWAt1892t2302Part5.paid1980
  · exact Aux203LightWAt1892t2302Part5.paid1982
  · exact Aux203LightWAt1892t2302Part5.paid1984
  · exact Aux203LightWAt1892t2302Part5.paid1986
  · exact Aux203LightWAt1892t2302Part6.paid1988
  · exact Aux203LightWAt1892t2302Part6.paid1990
  · exact Aux203LightWAt1892t2302Part6.paid1992
  · exact Aux203LightWAt1892t2302Part6.paid1994
  · exact Aux203LightWAt1892t2302Part6.paid1996
  · exact Aux203LightWAt1892t2302Part6.paid1998
  · exact Aux203LightWAt1892t2302Part6.paid2000
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part6.paid2002
  · exact Aux203LightWAt1892t2302Part7.paid2004
  · exact Aux203LightWAt1892t2302Part7.paid2006
  · exact Aux203LightWAt1892t2302Part7.paid2008
  · exact Aux203LightWAt1892t2302Part7.paid2010
  · exact Aux203LightWAt1892t2302Part7.paid2012
  · exact Aux203LightWAt1892t2302Part7.paid2014
  · exact Aux203LightWAt1892t2302Part7.paid2016
  · exact Aux203LightWAt1892t2302Part7.paid2018
  · exact Aux203LightWAt1892t2302Part8.paid2020
  · exact Aux203LightWAt1892t2302Part8.paid2022
  · exact Aux203LightWAt1892t2302Part8.paid2024
  · exact Aux203LightWAt1892t2302Part8.paid2026
  · exact Aux203LightWAt1892t2302Part8.paid2028
  · exact Aux203LightWAt1892t2302Part8.paid2030
  · exact Aux203LightWAt1892t2302Part8.paid2032
  · exact Aux203LightWAt1892t2302Part8.paid2034
  · exact Aux203LightWAt1892t2302Part9.paid2036
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part9.paid2038
  · exact Aux203LightWAt1892t2302Part9.paid2040
  · exact Aux203LightWAt1892t2302Part9.paid2042
  · exact Aux203LightWAt1892t2302Part9.paid2044
  · exact Aux203LightWAt1892t2302Part9.paid2046
  · exact Aux203LightWAt1892t2302Part9.paid2048
  · exact Aux203LightWAt1892t2302Part9.paid2050
  · exact Aux203LightWAt1892t2302Part10.paid2052
  · exact Aux203LightWAt1892t2302Part10.paid2054
  · exact Aux203LightWAt1892t2302Part10.paid2056
  · exact Aux203LightWAt1892t2302Part10.paid2058
  · exact Aux203LightWAt1892t2302Part10.paid2060
  · exact Aux203LightWAt1892t2302Part10.paid2062
  · exact Aux203LightWAt1892t2302Part10.paid2064
  · exact Aux203LightWAt1892t2302Part10.paid2066
  · exact Aux203LightWAt1892t2302Part11.paid2068
  · exact Aux203LightWAt1892t2302Part11.paid2070
  · exact Aux203LightWAt1892t2302Part11.paid2072
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part11.paid2074
  · exact Aux203LightWAt1892t2302Part11.paid2076
  · exact Aux203LightWAt1892t2302Part11.paid2078
  · exact Aux203LightWAt1892t2302Part11.paid2080
  · exact Aux203LightWAt1892t2302Part11.paid2082
  · exact Aux203LightWAt1892t2302Part12.paid2084
  · exact Aux203LightWAt1892t2302Part12.paid2086
  · exact Aux203LightWAt1892t2302Part12.paid2088
  · exact Aux203LightWAt1892t2302Part12.paid2090
  · exact Aux203LightWAt1892t2302Part12.paid2092
  · exact Aux203LightWAt1892t2302Part12.paid2094
  · exact Aux203LightWAt1892t2302Part12.paid2096
  · exact Aux203LightWAt1892t2302Part12.paid2098
  · exact Aux203LightWAt1892t2302Part13.paid2100
  · exact Aux203LightWAt1892t2302Part13.paid2102
  · exact Aux203LightWAt1892t2302Part13.paid2104
  · exact Aux203LightWAt1892t2302Part13.paid2106
  · exact Aux203LightWAt1892t2302Part13.paid2108
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 630) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part13.paid2110
  · exact Aux203LightWAt1892t2302Part13.paid2112
  · exact Aux203LightWAt1892t2302Part13.paid2114
  · exact Aux203LightWAt1892t2302Part14.paid2116
  · exact Aux203LightWAt1892t2302Part14.paid2118
  · exact Aux203LightWAt1892t2302Part14.paid2120
  · exact Aux203LightWAt1892t2302Part14.paid2122
  · exact Aux203LightWAt1892t2302Part14.paid2124
  · exact Aux203LightWAt1892t2302Part14.paid2126
  · exact Aux203LightWAt1892t2302Part14.paid2128
  · exact Aux203LightWAt1892t2302Part14.paid2130
  · exact Aux203LightWAt1892t2302Part15.paid2132
  · exact Aux203LightWAt1892t2302Part15.paid2134
  · exact Aux203LightWAt1892t2302Part15.paid2136
  · exact Aux203LightWAt1892t2302Part15.paid2138
  · exact Aux203LightWAt1892t2302Part15.paid2140
  · exact Aux203LightWAt1892t2302Part15.paid2142
  · exact Aux203LightWAt1892t2302Part15.paid2144
theorem block630 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 630 ≤ i) (hi : i < 648) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part15.paid2146
  · exact Aux203LightWAt1892t2302Part16.paid2148
  · exact Aux203LightWAt1892t2302Part16.paid2150
  · exact Aux203LightWAt1892t2302Part16.paid2152
  · exact Aux203LightWAt1892t2302Part16.paid2154
  · exact Aux203LightWAt1892t2302Part16.paid2156
  · exact Aux203LightWAt1892t2302Part16.paid2158
  · exact Aux203LightWAt1892t2302Part16.paid2160
  · exact Aux203LightWAt1892t2302Part16.paid2162
  · exact Aux203LightWAt1892t2302Part17.paid2164
  · exact Aux203LightWAt1892t2302Part17.paid2166
  · exact Aux203LightWAt1892t2302Part17.paid2168
  · exact Aux203LightWAt1892t2302Part17.paid2170
  · exact Aux203LightWAt1892t2302Part17.paid2172
  · exact Aux203LightWAt1892t2302Part17.paid2174
  · exact Aux203LightWAt1892t2302Part17.paid2176
  · exact Aux203LightWAt1892t2302Part17.paid2178
  · exact Aux203LightWAt1892t2302Part18.paid2180
theorem block648 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 648 ≤ i) (hi : i < 666) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part18.paid2182
  · exact Aux203LightWAt1892t2302Part18.paid2184
  · exact Aux203LightWAt1892t2302Part18.paid2186
  · exact Aux203LightWAt1892t2302Part18.paid2188
  · exact Aux203LightWAt1892t2302Part18.paid2190
  · exact Aux203LightWAt1892t2302Part18.paid2192
  · exact Aux203LightWAt1892t2302Part18.paid2194
  · exact Aux203LightWAt1892t2302Part19.paid2196
  · exact Aux203LightWAt1892t2302Part19.paid2198
  · exact Aux203LightWAt1892t2302Part19.paid2200
  · exact Aux203LightWAt1892t2302Part19.paid2202
  · exact Aux203LightWAt1892t2302Part19.paid2204
  · exact Aux203LightWAt1892t2302Part19.paid2206
  · exact Aux203LightWAt1892t2302Part19.paid2208
  · exact Aux203LightWAt1892t2302Part19.paid2210
  · exact Aux203LightWAt1892t2302Part20.paid2212
  · exact Aux203LightWAt1892t2302Part20.paid2214
  · exact Aux203LightWAt1892t2302Part20.paid2216
theorem block666 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 666 ≤ i) (hi : i < 684) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part20.paid2218
  · exact Aux203LightWAt1892t2302Part20.paid2220
  · exact Aux203LightWAt1892t2302Part20.paid2222
  · exact Aux203LightWAt1892t2302Part20.paid2224
  · exact Aux203LightWAt1892t2302Part20.paid2226
  · exact Aux203LightWAt1892t2302Part21.paid2228
  · exact Aux203LightWAt1892t2302Part21.paid2230
  · exact Aux203LightWAt1892t2302Part21.paid2232
  · exact Aux203LightWAt1892t2302Part21.paid2234
  · exact Aux203LightWAt1892t2302Part21.paid2236
  · exact Aux203LightWAt1892t2302Part21.paid2238
  · exact Aux203LightWAt1892t2302Part21.paid2240
  · exact Aux203LightWAt1892t2302Part21.paid2242
  · exact Aux203LightWAt1892t2302Part22.paid2244
  · exact Aux203LightWAt1892t2302Part22.paid2246
  · exact Aux203LightWAt1892t2302Part22.paid2248
  · exact Aux203LightWAt1892t2302Part22.paid2250
  · exact Aux203LightWAt1892t2302Part22.paid2252
theorem block684 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 684 ≤ i) (hi : i < 702) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part22.paid2254
  · exact Aux203LightWAt1892t2302Part22.paid2256
  · exact Aux203LightWAt1892t2302Part22.paid2258
  · exact Aux203LightWAt1892t2302Part23.paid2260
  · exact Aux203LightWAt1892t2302Part23.paid2262
  · exact Aux203LightWAt1892t2302Part23.paid2264
  · exact Aux203LightWAt1892t2302Part23.paid2266
  · exact Aux203LightWAt1892t2302Part23.paid2268
  · exact Aux203LightWAt1892t2302Part23.paid2270
  · exact Aux203LightWAt1892t2302Part23.paid2272
  · exact Aux203LightWAt1892t2302Part23.paid2274
  · exact Aux203LightWAt1892t2302Part24.paid2276
  · exact Aux203LightWAt1892t2302Part24.paid2278
  · exact Aux203LightWAt1892t2302Part24.paid2280
  · exact Aux203LightWAt1892t2302Part24.paid2282
  · exact Aux203LightWAt1892t2302Part24.paid2284
  · exact Aux203LightWAt1892t2302Part24.paid2286
  · exact Aux203LightWAt1892t2302Part24.paid2288
theorem block702 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 702 ≤ i) (hi : i < 709) :
    PrimeHeightJob Aux203.row Aux203.job (Aux203.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux203LightWAt1892t2302Part24.paid2290
  · exact Aux203LightWAt1892t2302Part25.paid2292
  · exact Aux203LightWAt1892t2302Part25.paid2294
  · exact Aux203LightWAt1892t2302Part25.paid2296
  · exact Aux203LightWAt1892t2302Part25.paid2298
  · exact Aux203LightWAt1892t2302Part25.paid2300
  · exact Aux203LightWAt1892t2302Part25.paid2302
end ClosedCusp.Aux203Funding
end

-- SmoothPrices.MiddleAux.R203.Complete
section
namespace ClosedCusp.Aux203Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux203
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=709 := by decide +kernel
  have claim : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases c : i < 18
    · exact block0 pe i (by omega) c
    by_cases c : i < 36
    · exact block18 pe i (by omega) c
    by_cases c : i < 54
    · exact block36 pe i (by omega) c
    by_cases c : i < 72
    · exact block54 pe i (by omega) c
    by_cases c : i < 90
    · exact block72 pe i (by omega) c
    by_cases c : i < 108
    · exact block90 pe i (by omega) c
    by_cases c : i < 126
    · exact block108 pe i (by omega) c
    by_cases c : i < 144
    · exact block126 pe i (by omega) c
    by_cases c : i < 162
    · exact block144 pe i (by omega) c
    by_cases c : i < 180
    · exact block162 pe i (by omega) c
    by_cases c : i < 198
    · exact block180 pe i (by omega) c
    by_cases c : i < 216
    · exact block198 pe i (by omega) c
    by_cases c : i < 234
    · exact block216 pe i (by omega) c
    by_cases c : i < 252
    · exact block234 pe i (by omega) c
    by_cases c : i < 270
    · exact block252 pe i (by omega) c
    by_cases c : i < 288
    · exact block270 pe i (by omega) c
    by_cases c : i < 306
    · exact block288 pe i (by omega) c
    by_cases c : i < 324
    · exact block306 pe i (by omega) c
    by_cases c : i < 342
    · exact block324 pe i (by omega) c
    by_cases c : i < 360
    · exact block342 pe i (by omega) c
    by_cases c : i < 378
    · exact block360 pe i (by omega) c
    by_cases c : i < 396
    · exact block378 pe i (by omega) c
    by_cases c : i < 414
    · exact block396 pe i (by omega) c
    by_cases c : i < 432
    · exact block414 pe i (by omega) c
    by_cases c : i < 450
    · exact block432 pe i (by omega) c
    by_cases c : i < 468
    · exact block450 pe i (by omega) c
    by_cases c : i < 486
    · exact block468 pe i (by omega) c
    by_cases c : i < 504
    · exact block486 pe i (by omega) c
    by_cases c : i < 522
    · exact block504 pe i (by omega) c
    by_cases c : i < 540
    · exact block522 pe i (by omega) c
    by_cases c : i < 558
    · exact block540 pe i (by omega) c
    by_cases c : i < 576
    · exact block558 pe i (by omega) c
    by_cases c : i < 594
    · exact block576 pe i (by omega) c
    by_cases c : i < 612
    · exact block594 pe i (by omega) c
    by_cases c : i < 630
    · exact block612 pe i (by omega) c
    by_cases c : i < 648
    · exact block630 pe i (by omega) c
    by_cases c : i < 666
    · exact block648 pe i (by omega) c
    by_cases c : i < 684
    · exact block666 pe i (by omega) c
    by_cases c : i < 702
    · exact block684 pe i (by omega) c
    exact block702 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding23.gain :=
  Aux203.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding23.credit pe) (by decide +kernel) NativeFunding23.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (204:ℚ) at ht
  have e : 204=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux203Funding
namespace ClosedCusp.Aux203Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 203 204 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux203Funding
end
