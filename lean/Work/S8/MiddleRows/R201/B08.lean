import S8.MiddleRows.R201.B00
import S8.MiddleRows.R201.B02
import S8.MiddleRows.R201.B04
import S8.MiddleRows.R201.B06
import S8.MiddleRows.R201.B07
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R201.Wheel01
section
section
namespace ClosedCusp.Aux201LightWAt1888t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At201To202Span3 Aux201WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1984
def C1984 : List (ℕ×ℕ) := [(253513,30479),(255172,30759),(257798,30960),(259740,31279),(262413,31515),(265739,31839),(268232,32243),(271479,32545),(275324,32939),(279565,33406),(284068,33920),(285651,34180)]
def step1984 := priorityStep (7907966666666666666666677/9360000000000000000000000) (84416446666666666666666777/99840000000000000000000000) 1323554970936000000 304968000000 767944047000000
theorem paid1984 : PrimeHeightJob row job step1984 := by
  have caps : p1217.wheel.CapTable C1984 := SumWheel293.capDivisor _ (by decide +kernel) C1984 [(54,406),(116,406),(69,407),(127,407),(99,408),(50,409),(132,409),(112,410),(94,411),(88,412),(93,413),(128,413)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1984 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1986
def C1986 : List (ℕ×ℕ) := [(236071,28608),(238188,28772),(239762,29030),(242103,29222),(245176,29507),(247408,29881),(250226,30153),(253619,30497),(257501,30910),(261599,31384),(266017,31883),(266825,32017)]
def step1986 := priorityStep (84416446666666666666666777/99840000000000000000000000) (126721873333333333333333499/149760000000000000000000000) 1321195892641000000 304267000000 767354762000000
theorem paid1986 : PrimeHeightJob row job step1986 := by
  have caps : p1217.wheel.CapTable C1986 := SumWheel293.capDivisor _ (by decide +kernel) C1986 [(124,401),(74,402),(120,402),(86,403),(22,404),(121,404),(101,405),(62,406),(50,407),(50,408),(68,409),(110,409)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1986 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1988
def qs1988 : List (ℕ×ℕ) := [(1783,27412),(1972,28205),(2144,29097),(0,30084)]
def C1988 := absTableU 4 56408 qs1988
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1346703721094000000 303567000000 766766380000000
theorem paid1988 : PrimeHeightJob row job step1988 := by
  have caps : p1217.wheel.CapTable C1988 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 56408 qs1988 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1990
def qs1990 : List (ℕ×ℕ) := [(1652,25742),(1817,26503),(1976,27329),(0,28210)]
def C1990 := absTableU 4 52756 qs1990
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1344492530538000000 302870000000 766178899000000
theorem paid1990 : PrimeHeightJob row job step1990 := by
  have caps : p1217.wheel.CapTable C1990 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 52756 qs1990 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1992
def qs1992 : List (ℕ×ℕ) := [(1543,24162),(1676,24861),(1886,25629),(0,26478)]
def C1992 := absTableU 4 49260 qs1992
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1342060165487000000 302174000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1217.wheel.CapTable C1992 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 49260 qs1992 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
def qs1994 : List (ℕ×ℕ) := [(1466,22669),(1540,23330),(1752,24056),(0,24852)]
def C1994 := absTableU 4 46024 qs1994
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1339267256640000000 301481000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1217.wheel.CapTable C1994 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 46024 qs1994 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
def qs1996 : List (ℕ×ℕ) := [(1333,21301),(1517,21931),(1538,22606),(0,23301)]
def C1996 := absTableU 4 43047 qs1996
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1337557717342000000 300790000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1217.wheel.CapTable C1996 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 43047 qs1996 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
def qs1998 : List (ℕ×ℕ) := [(1276,19976),(1351,20558),(1491,21199),(0,21897)]
def C1998 := absTableU 4 40191 qs1998
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1334064038732000000 300101000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1217.wheel.CapTable C1998 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 40191 qs1998 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux201LightWAt1888t2302Part6
end
section
namespace ClosedCusp.Aux201LightWAt1888t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At201To202Span3 Aux201WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2000
def qs2000 : List (ℕ×ℕ) := [(1207,18768),(1334,19333),(1256,19952),(0,20527)]
def C2000 := absTableU 4 37591 qs2000
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1332462924561000000 299414000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1217.wheel.CapTable C2000 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 37591 qs2000 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
def qs2002 : List (ℕ×ℕ) := [(1125,17612),(1254,18138),(1165,18722),(0,19267)]
def C2002 := absTableU 4 35116 qs2002
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1329570314730000000 298729000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1217.wheel.CapTable C2002 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 35116 qs2002 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2004
def qs2004 : List (ℕ×ℕ) := [(1064,16547),(1202,17045),(1019,17598),(0,18083)]
def C2004 := absTableU 4 32827 qs2004
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1327555849415000000 298046000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1217.wheel.CapTable C2004 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 32827 qs2004 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
def qs2006 : List (ℕ×ℕ) := [(993,15536),(1118,16009),(946,16527),(0,16974)]
def C2006 := absTableU 4 30675 qs2006
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1325413324448000000 297366000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1217.wheel.CapTable C2006 := QuotientTable.certify_fast p1217 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1217 30675 qs2006 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2008
def qs2008 : List (ℕ×ℕ) := [(1864,14522),(2064,14960),(1758,15449),(0,15857)]
def C2008 := absTableU 2 57334 qs2008
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1316633443618000000 296687000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1217.wheel.CapTable C2008 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 57334 qs2008 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
def qs2010 : List (ℕ×ℕ) := [(1750,13633),(1920,14060),(1571,14511),(0,14880)]
def C2010 := absTableU 2 53626 qs2010
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1314185632563000000 296011000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1217.wheel.CapTable C2010 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 53626 qs2010 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
def qs2012 : List (ℕ×ℕ) := [(1646,12792),(1817,13190),(1436,13616),(0,13972)]
def C2012 := absTableU 2 50088 qs2012
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1310888044874000000 295336000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1217.wheel.CapTable C2012 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 50088 qs2012 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
def qs2014 : List (ℕ×ℕ) := [(1511,12016),(1685,12371),(1408,12770),(0,13099)]
def C2014 := absTableU 2 46759 qs2014
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1308391218215000000 294664000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1217.wheel.CapTable C2014 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 46759 qs2014 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux201LightWAt1888t2302Part7
end
section
namespace ClosedCusp.Aux201LightWAt1888t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At201To202Span3 Aux201WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2016
def qs2016 : List (ℕ×ℕ) := [(1445,11284),(1574,11635),(1212,12017),(0,12301)]
def C2016 := absTableU 2 43747 qs2016
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1305863862127000000 293993000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1217.wheel.CapTable C2016 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 43747 qs2016 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
def qs2018 : List (ℕ×ℕ) := [(1315,10590),(1458,10915),(1181,11264),(0,11547)]
def C2018 := absTableU 2 40861 qs2018
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1302852099255000000 293325000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1217.wheel.CapTable C2018 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 40861 qs2018 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
def qs2020 : List (ℕ×ℕ) := [(1273,9945),(1408,10248),(1003,10590),(0,10831)]
def C2020 := absTableU 2 38178 qs2020
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1299730372779000000 292659000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1217.wheel.CapTable C2020 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 38178 qs2020 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
def qs2022 : List (ℕ×ℕ) := [(1191,9339),(1332,9636),(870,9957),(0,10165)]
def C2022 := absTableU 2 35710 qs2022
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1297031881541000000 291995000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1217.wheel.CapTable C2022 := QuotientTable.certify_fast p1217 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1217 35710 qs2022 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1217 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1217.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
def qs2024 : List (ℕ×ℕ) := [(1125,8771),(1249,9052),(788,9353),(0,9551)]
def C2024 := absTableU 2 33363 qs2024
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1294987443244000000 291332000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p113.wheel.CapTable C2024 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33363 qs2024 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
def qs2026 : List (ℕ×ℕ) := [(1048,8230),(1129,8495),(752,8774),(0,8969)]
def C2026 := absTableU 2 31189 qs2026
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1290689653412000000 290672000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p113.wheel.CapTable C2026 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31189 qs2026 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
def qs2028 : List (ℕ×ℕ) := [(82,7528),(14,7547),(73,7551),(2,7570),(7,7571),(59,7573),(1,7592),(19,7593),(42,7596),(11,7608),(4,7610),(9,7611),(34,7613),(14,7619),(5,7625),(9,7627),(18,7630),(7,7637),(13,7642),(27,7645),(10,7650),(21,7652),(3,7658),(4,7659),(5,7661),(39,7663),(19,7665),(4,7672),(2,7673),(6,7674),(13,7676),(5,7679),(5,7682),(17,7683),(3,7688),(24,7690),(6,7696),(17,7697),(2,7700),(6,7701),(5,7704),(20,7706),(1,7710),(16,7712),(2,7715),(12,7716),(16,7720),(9,7722),(14,7724),(0,7728),(7,7729),(2,7730),(5,7731),(29,7734),(2,7736),(12,7737),(2,7742),(4,7744),(2,7745),(5,7746),(23,7748),(0,7756),(7,7757),(52,7760),(0,7766),(14,7767),(0,7769),(1,7770),(6,7771),(7,7773),(0,7779),(4,7780),(27,7781),(1,7788),(5,7789),(5,7790),(0,7792),(20,7793),(3,7796),(12,7797),(24,7799),(5,7804),(1,7805),(11,7806),(0,7809),(5,7810),(8,7812),(5,7816),(1,7820),(18,7821),(4,7824),(8,7825),(0,7826),(16,7827),(6,7831),(8,7833),(13,7834),(8,7835),(7,7837),(1,7839),(12,7840),(9,7842),(0,7847),(21,7848),(7,7851),(8,7852),(8,7854),(6,7855),(3,7856),(0,7857),(1,7858),(2,7859),(18,7862),(5,7865),(10,7866),(10,7869),(3,7873),(8,7874),(8,7877),(15,7879),(18,7884),(7,7886),(2,7888),(1,7889),(2,7890),(0,7891),(7,7892),(0,7894),(14,7895),(6,7899),(10,7901),(1,7903),(12,7904),(3,7905),(3,7906),(17,7908),(9,7913),(1,7916),(5,7917),(1,7918),(7,7919),(11,7921),(1,7924),(23,7925),(6,7928),(4,7930),(24,7932),(7,7935),(20,7937),(0,7940),(4,7941),(4,7943),(1,7944),(29,7945),(2,7949),(1,7950),(17,7952),(8,7957),(3,7961),(3,7963),(19,7965),(1,7966),(7,7967),(6,7970),(21,7973),(8,7977),(1,7980),(0,7981),(13,7982),(2,7985),(11,7987),(7,7990),(18,7993),(20,7998),(11,8000),(0,8005),(3,8006),(2,8007),(1,8009),(2,8010),(2,8011),(38,8013),(4,8019),(9,8021),(9,8023),(28,8025),(5,8031),(4,8032),(0,8033),(10,8034),(19,8037),(9,8041),(15,8044),(3,8050),(13,8051),(34,8056),(23,8060),(14,8064),(2,8065),(0,8066),(1,8067),(6,8069),(4,8071),(15,8074),(18,8079),(37,8083),(8,8091),(1,8096),(10,8097),(1,8100),(4,8101),(14,8102),(12,8108),(22,8110),(14,8119),(2,8120),(5,8121),(11,8123),(9,8125),(20,8128),(1,8134),(15,8135),(28,8138),(0,8148),(32,8149),(26,8153),(13,8156),(9,8159),(14,8162),(1,8166),(2,8167),(9,8168),(10,8172),(10,8174),(65,8176),(25,8185),(10,8192),(21,8195),(15,8197),(14,8202),(9,8206),(32,8210),(4,8214),(1,8215),(64,8217),(6,8238),(9,8239),(2,8244),(18,8246),(33,8250),(60,8257),(8,8273),(39,8276),(2,8285),(61,8287),(1,8307),(88,8307),(6,8329),(6,8332),(1,8333),(102,8334),(39,8359),(33,8370),(30,8375),(105,8384),(0,8409)]
private def wheel2028At0Qs : List (ℕ×ℕ) := [(82,7528),(14,7547),(73,7551),(2,7570),(7,7571),(59,7573),(1,7592),(19,7593),(42,7596),(11,7608),(4,7610),(9,7611),(34,7613),(14,7619),(5,7625),(9,7627)]
private def wheel2028At0Caps := absTableU 2 28310 wheel2028At0Qs
private theorem wheel2028At0 : p109.wheel.CapTable wheel2028At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28310 wheel2028At0Qs (by decide +kernel)
private def wheel2028At16Qs : List (ℕ×ℕ) := [(18,7630),(7,7637),(13,7642),(27,7645),(10,7650),(21,7652),(3,7658),(4,7659),(5,7661),(39,7663),(19,7665),(4,7672),(2,7673),(6,7674),(13,7676),(5,7679)]
private def wheel2028At16Caps := absTableU 2 28711 wheel2028At16Qs
private theorem wheel2028At16 : p109.wheel.CapTable wheel2028At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28711 wheel2028At16Qs (by decide +kernel)
private def wheel2028At32Qs : List (ℕ×ℕ) := [(5,7682),(17,7683),(3,7688),(24,7690),(6,7696),(17,7697),(2,7700),(6,7701),(5,7704),(20,7706),(1,7710),(16,7712),(2,7715),(12,7716),(16,7720),(9,7722)]
private def wheel2028At32Caps := absTableU 2 28923 wheel2028At32Qs
private theorem wheel2028At32 : p109.wheel.CapTable wheel2028At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28923 wheel2028At32Qs (by decide +kernel)
private def wheel2028At48Qs : List (ℕ×ℕ) := [(14,7724),(0,7728),(7,7729),(2,7730),(5,7731),(29,7734),(2,7736),(12,7737),(2,7742),(4,7744),(2,7745),(5,7746),(23,7748),(0,7756),(7,7757),(52,7760)]
private def wheel2028At48Caps := absTableU 2 29100 wheel2028At48Qs
private theorem wheel2028At48 : p109.wheel.CapTable wheel2028At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29100 wheel2028At48Qs (by decide +kernel)
private def wheel2028At64Qs : List (ℕ×ℕ) := [(0,7766),(14,7767),(0,7769),(1,7770),(6,7771),(7,7773),(0,7779),(4,7780),(27,7781),(1,7788),(5,7789),(5,7790),(0,7792),(20,7793),(3,7796),(12,7797)]
private def wheel2028At64Caps := absTableU 2 29282 wheel2028At64Qs
private theorem wheel2028At64 : p109.wheel.CapTable wheel2028At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29282 wheel2028At64Qs (by decide +kernel)
private def wheel2028At80Qs : List (ℕ×ℕ) := [(24,7799),(5,7804),(1,7805),(11,7806),(0,7809),(5,7810),(8,7812),(5,7816),(1,7820),(18,7821),(4,7824),(8,7825),(0,7826),(16,7827),(6,7831),(8,7833)]
private def wheel2028At80Caps := absTableU 2 29403 wheel2028At80Qs
private theorem wheel2028At80 : p109.wheel.CapTable wheel2028At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29403 wheel2028At80Qs (by decide +kernel)
private def wheel2028At96Qs : List (ℕ×ℕ) := [(13,7834),(8,7835),(7,7837),(1,7839),(12,7840),(9,7842),(0,7847),(21,7848),(7,7851),(8,7852),(8,7854),(6,7855),(3,7856),(0,7857),(1,7858),(2,7859)]
private def wheel2028At96Caps := absTableU 2 29539 wheel2028At96Qs
private theorem wheel2028At96 : p109.wheel.CapTable wheel2028At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29539 wheel2028At96Qs (by decide +kernel)
private def wheel2028At112Qs : List (ℕ×ℕ) := [(18,7862),(5,7865),(10,7866),(10,7869),(3,7873),(8,7874),(8,7877),(15,7879),(18,7884),(7,7886),(2,7888),(1,7889),(2,7890),(0,7891),(7,7892),(0,7894)]
private def wheel2028At112Caps := absTableU 2 29661 wheel2028At112Qs
private theorem wheel2028At112 : p109.wheel.CapTable wheel2028At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29661 wheel2028At112Qs (by decide +kernel)
private def wheel2028At128Qs : List (ℕ×ℕ) := [(14,7895),(6,7899),(10,7901),(1,7903),(12,7904),(3,7905),(3,7906),(17,7908),(9,7913),(1,7916),(5,7917),(1,7918),(7,7919),(11,7921),(1,7924),(23,7925)]
private def wheel2028At128Caps := absTableU 2 29791 wheel2028At128Qs
private theorem wheel2028At128 : p109.wheel.CapTable wheel2028At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29791 wheel2028At128Qs (by decide +kernel)
private def wheel2028At144Qs : List (ℕ×ℕ) := [(6,7928),(4,7930),(24,7932),(7,7935),(20,7937),(0,7940),(4,7941),(4,7943),(1,7944),(29,7945),(2,7949),(1,7950),(17,7952),(8,7957),(3,7961),(3,7963)]
private def wheel2028At144Caps := absTableU 2 29931 wheel2028At144Qs
private theorem wheel2028At144 : p109.wheel.CapTable wheel2028At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29931 wheel2028At144Qs (by decide +kernel)
private def wheel2028At160Qs : List (ℕ×ℕ) := [(19,7965),(1,7966),(7,7967),(6,7970),(21,7973),(8,7977),(1,7980),(0,7981),(13,7982),(2,7985),(11,7987),(7,7990),(18,7993),(20,7998),(11,8000),(0,8005)]
private def wheel2028At160Caps := absTableU 2 30080 wheel2028At160Qs
private theorem wheel2028At160 : p109.wheel.CapTable wheel2028At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30080 wheel2028At160Qs (by decide +kernel)
private def wheel2028At176Qs : List (ℕ×ℕ) := [(3,8006),(2,8007),(1,8009),(2,8010),(2,8011),(38,8013),(4,8019),(9,8021),(9,8023),(28,8025),(5,8031),(4,8032),(0,8033),(10,8034),(19,8037),(9,8041)]
private def wheel2028At176Caps := absTableU 2 30241 wheel2028At176Qs
private theorem wheel2028At176 : p109.wheel.CapTable wheel2028At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30241 wheel2028At176Qs (by decide +kernel)
private def wheel2028At192Qs : List (ℕ×ℕ) := [(15,8044),(3,8050),(13,8051),(34,8056),(23,8060),(14,8064),(2,8065),(0,8066),(1,8067),(6,8069),(4,8071),(15,8074),(18,8079),(37,8083),(8,8091),(1,8096)]
private def wheel2028At192Caps := absTableU 2 30402 wheel2028At192Qs
private theorem wheel2028At192 : p109.wheel.CapTable wheel2028At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30402 wheel2028At192Qs (by decide +kernel)
private def wheel2028At208Qs : List (ℕ×ℕ) := [(10,8097),(1,8100),(4,8101),(14,8102),(12,8108),(22,8110),(14,8119),(2,8120),(5,8121),(11,8123),(9,8125),(20,8128),(1,8134),(15,8135),(28,8138),(0,8148)]
private def wheel2028At208Caps := absTableU 2 30612 wheel2028At208Qs
private theorem wheel2028At208 : p109.wheel.CapTable wheel2028At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30612 wheel2028At208Qs (by decide +kernel)
private def wheel2028At224Qs : List (ℕ×ℕ) := [(32,8149),(26,8153),(13,8156),(9,8159),(14,8162),(1,8166),(2,8167),(9,8168),(10,8172),(10,8174),(65,8176),(25,8185),(10,8192),(21,8195),(15,8197),(14,8202)]
private def wheel2028At224Caps := absTableU 2 30796 wheel2028At224Qs
private theorem wheel2028At224 : p109.wheel.CapTable wheel2028At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30796 wheel2028At224Qs (by decide +kernel)
private def wheel2028At240Qs : List (ℕ×ℕ) := [(9,8206),(32,8210),(4,8214),(1,8215),(64,8217),(6,8238),(9,8239),(2,8244),(18,8246),(33,8250),(60,8257),(8,8273),(39,8276),(2,8285),(61,8287),(1,8307)]
private def wheel2028At240Caps := absTableU 2 31088 wheel2028At240Qs
private theorem wheel2028At240 : p109.wheel.CapTable wheel2028At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31088 wheel2028At240Qs (by decide +kernel)
private def wheel2028At256Qs : List (ℕ×ℕ) := [(88,8307),(6,8329),(6,8332),(1,8333),(102,8334),(39,8359),(33,8370),(30,8375),(105,8384),(0,8409)]
private def wheel2028At256Caps := absTableU 2 31453 wheel2028At256Qs
private theorem wheel2028At256 : p109.wheel.CapTable wheel2028At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31453 wheel2028At256Qs (by decide +kernel)
def C2028 : List (ℕ×ℕ) := [wheel2028At0Caps,wheel2028At16Caps,wheel2028At32Caps,wheel2028At48Caps,wheel2028At64Caps,wheel2028At80Caps,wheel2028At96Caps,wheel2028At112Caps,wheel2028At128Caps,wheel2028At144Caps,wheel2028At160Caps,wheel2028At176Caps,wheel2028At192Caps,wheel2028At208Caps,wheel2028At224Caps,wheel2028At240Caps,wheel2028At256Caps].flatten
private theorem caps2028 : p109.wheel.CapTable C2028 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2028At0 item hit
  · exact wheel2028At16 item hit
  · exact wheel2028At32 item hit
  · exact wheel2028At48 item hit
  · exact wheel2028At64 item hit
  · exact wheel2028At80 item hit
  · exact wheel2028At96 item hit
  · exact wheel2028At112 item hit
  · exact wheel2028At128 item hit
  · exact wheel2028At144 item hit
  · exact wheel2028At160 item hit
  · exact wheel2028At176 item hit
  · exact wheel2028At192 item hit
  · exact wheel2028At208 item hit
  · exact wheel2028At224 item hit
  · exact wheel2028At240 item hit
  · exact wheel2028At256 item hit
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1248412032190000000 290014000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p109.wheel.CapTable C2028 := caps2028
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
def qs2030 : List (ℕ×ℕ) := [(79,7073),(13,7088),(74,7094),(3,7111),(12,7112),(70,7115),(1,7134),(2,7135),(67,7136),(1,7153),(9,7154),(2,7156),(8,7158),(36,7159),(12,7171),(0,7173),(22,7174),(15,7179),(14,7184),(1,7188),(21,7189),(23,7193),(4,7200),(29,7202),(2,7204),(6,7206),(4,7208),(2,7212),(44,7214),(5,7222),(3,7224),(4,7225),(5,7226),(23,7229),(1,7235),(11,7237),(9,7241),(3,7243),(4,7244),(8,7247),(23,7248),(2,7250),(0,7251),(14,7252),(23,7254),(5,7259),(13,7260),(0,7263),(2,7264),(20,7265),(2,7273),(24,7275),(6,7277),(5,7279),(16,7280),(18,7283),(2,7287),(0,7288),(2,7289),(14,7291),(14,7294),(1,7297),(1,7298),(24,7299),(17,7303),(1,7308),(12,7309),(8,7311),(7,7314),(6,7318),(0,7320),(1,7322),(29,7323),(22,7330),(6,7332),(2,7334),(5,7336),(2,7337),(3,7338),(6,7340),(3,7341),(9,7343),(7,7348),(5,7350),(0,7352),(1,7353),(14,7354),(0,7359),(11,7360),(1,7361),(25,7362),(7,7364),(19,7366),(2,7367),(2,7368),(0,7369),(14,7370),(7,7373),(6,7374),(11,7375),(4,7376),(15,7378),(1,7384),(9,7385),(1,7387),(9,7388),(2,7391),(1,7392),(11,7393),(5,7396),(23,7399),(11,7403),(0,7407),(12,7408),(22,7409),(14,7414),(1,7416),(1,7418),(15,7419),(16,7426),(1,7430),(9,7431),(10,7432),(3,7434),(0,7435),(9,7436),(37,7438),(9,7443),(13,7445),(4,7447),(12,7449),(12,7452),(13,7455),(0,7457),(11,7458),(4,7462),(9,7463),(7,7466),(17,7468),(0,7471),(1,7472),(11,7473),(3,7476),(8,7478),(35,7483),(17,7488),(14,7494),(28,7496),(6,7500),(0,7502),(3,7503),(0,7505),(16,7507),(11,7512),(23,7517),(3,7521),(11,7522),(1,7524),(5,7525),(12,7527),(8,7531),(0,7533),(18,7534),(44,7538),(3,7548),(22,7549),(2,7554),(2,7555),(12,7556),(9,7559),(3,7561),(2,7562),(29,7563),(17,7572),(8,7577),(3,7579),(26,7580),(23,7590),(2,7594),(7,7595),(8,7599),(11,7603),(2,7605),(8,7606),(3,7608),(31,7608),(35,7615),(12,7622),(8,7626),(11,7630),(9,7633),(4,7637),(5,7640),(3,7643),(48,7644),(8,7653),(13,7654),(1,7659),(8,7660),(70,7663),(0,7675),(2,7675),(19,7676),(8,7682),(14,7684),(12,7688),(4,7692),(29,7694),(71,7699),(8,7719),(14,7721),(21,7723),(2,7727),(7,7729),(3,7730),(1,7732),(56,7733),(60,7745),(35,7763),(23,7768),(5,7773),(66,7778),(69,7796),(5,7811),(18,7813),(1,7823),(27,7824),(69,7827),(81,7841),(15,7859),(97,7863),(0,7888)]
private def wheel2030At0Qs : List (ℕ×ℕ) := [(79,7073),(13,7088),(74,7094),(3,7111),(12,7112),(70,7115),(1,7134),(2,7135),(67,7136),(1,7153),(9,7154),(2,7156),(8,7158),(36,7159),(12,7171),(0,7173)]
private def wheel2030At0Caps := absTableU 2 26446 wheel2030At0Qs
private theorem wheel2030At0 : p109.wheel.CapTable wheel2030At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26446 wheel2030At0Qs (by decide +kernel)
private def wheel2030At16Qs : List (ℕ×ℕ) := [(22,7174),(15,7179),(14,7184),(1,7188),(21,7189),(23,7193),(4,7200),(29,7202),(2,7204),(6,7206),(4,7208),(2,7212),(44,7214),(5,7222),(3,7224),(4,7225)]
private def wheel2030At16Caps := absTableU 2 26851 wheel2030At16Qs
private theorem wheel2030At16 : p109.wheel.CapTable wheel2030At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26851 wheel2030At16Qs (by decide +kernel)
private def wheel2030At32Qs : List (ℕ×ℕ) := [(5,7226),(23,7229),(1,7235),(11,7237),(9,7241),(3,7243),(4,7244),(8,7247),(23,7248),(2,7250),(0,7251),(14,7252),(23,7254),(5,7259),(13,7260),(0,7263)]
private def wheel2030At32Caps := absTableU 2 27066 wheel2030At32Qs
private theorem wheel2030At32 : p109.wheel.CapTable wheel2030At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27066 wheel2030At32Qs (by decide +kernel)
private def wheel2030At48Qs : List (ℕ×ℕ) := [(2,7264),(20,7265),(2,7273),(24,7275),(6,7277),(5,7279),(16,7280),(18,7283),(2,7287),(0,7288),(2,7289),(14,7291),(14,7294),(1,7297),(1,7298),(24,7299)]
private def wheel2030At48Caps := absTableU 2 27226 wheel2030At48Qs
private theorem wheel2030At48 : p109.wheel.CapTable wheel2030At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27226 wheel2030At48Qs (by decide +kernel)
private def wheel2030At64Qs : List (ℕ×ℕ) := [(17,7303),(1,7308),(12,7309),(8,7311),(7,7314),(6,7318),(0,7320),(1,7322),(29,7323),(22,7330),(6,7332),(2,7334),(5,7336),(2,7337),(3,7338),(6,7340)]
private def wheel2030At64Caps := absTableU 2 27393 wheel2030At64Qs
private theorem wheel2030At64 : p109.wheel.CapTable wheel2030At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27393 wheel2030At64Qs (by decide +kernel)
private def wheel2030At80Qs : List (ℕ×ℕ) := [(3,7341),(9,7343),(7,7348),(5,7350),(0,7352),(1,7353),(14,7354),(0,7359),(11,7360),(1,7361),(25,7362),(7,7364),(19,7366),(2,7367),(2,7368),(0,7369)]
private def wheel2030At80Caps := absTableU 2 27536 wheel2030At80Qs
private theorem wheel2030At80 : p109.wheel.CapTable wheel2030At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27536 wheel2030At80Qs (by decide +kernel)
private def wheel2030At96Qs : List (ℕ×ℕ) := [(14,7370),(7,7373),(6,7374),(11,7375),(4,7376),(15,7378),(1,7384),(9,7385),(1,7387),(9,7388),(2,7391),(1,7392),(11,7393),(5,7396),(23,7399),(11,7403)]
private def wheel2030At96Caps := absTableU 2 27658 wheel2030At96Qs
private theorem wheel2030At96 : p109.wheel.CapTable wheel2030At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27658 wheel2030At96Qs (by decide +kernel)
private def wheel2030At112Qs : List (ℕ×ℕ) := [(0,7407),(12,7408),(22,7409),(14,7414),(1,7416),(1,7418),(15,7419),(16,7426),(1,7430),(9,7431),(10,7432),(3,7434),(0,7435),(9,7436),(37,7438),(9,7443)]
private def wheel2030At112Caps := absTableU 2 27804 wheel2030At112Qs
private theorem wheel2030At112 : p109.wheel.CapTable wheel2030At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27804 wheel2030At112Qs (by decide +kernel)
private def wheel2030At128Qs : List (ℕ×ℕ) := [(13,7445),(4,7447),(12,7449),(12,7452),(13,7455),(0,7457),(11,7458),(4,7462),(9,7463),(7,7466),(17,7468),(0,7471),(1,7472),(11,7473),(3,7476),(8,7478)]
private def wheel2030At128Caps := absTableU 2 27979 wheel2030At128Qs
private theorem wheel2030At128 : p109.wheel.CapTable wheel2030At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27979 wheel2030At128Qs (by decide +kernel)
private def wheel2030At144Qs : List (ℕ×ℕ) := [(35,7483),(17,7488),(14,7494),(28,7496),(6,7500),(0,7502),(3,7503),(0,7505),(16,7507),(11,7512),(23,7517),(3,7521),(11,7522),(1,7524),(5,7525),(12,7527)]
private def wheel2030At144Caps := absTableU 2 28120 wheel2030At144Qs
private theorem wheel2030At144 : p109.wheel.CapTable wheel2030At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28120 wheel2030At144Qs (by decide +kernel)
private def wheel2030At160Qs : List (ℕ×ℕ) := [(8,7531),(0,7533),(18,7534),(44,7538),(3,7548),(22,7549),(2,7554),(2,7555),(12,7556),(9,7559),(3,7561),(2,7562),(29,7563),(17,7572),(8,7577),(3,7579)]
private def wheel2030At160Caps := absTableU 2 28321 wheel2030At160Qs
private theorem wheel2030At160 : p109.wheel.CapTable wheel2030At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28321 wheel2030At160Qs (by decide +kernel)
private def wheel2030At176Qs : List (ℕ×ℕ) := [(26,7580),(23,7590),(2,7594),(7,7595),(8,7599),(11,7603),(2,7605),(8,7606),(3,7608),(31,7608),(35,7615),(12,7622),(8,7626),(11,7630),(9,7633),(4,7637)]
private def wheel2030At176Caps := absTableU 2 28519 wheel2030At176Qs
private theorem wheel2030At176 : p109.wheel.CapTable wheel2030At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28519 wheel2030At176Qs (by decide +kernel)
private def wheel2030At192Qs : List (ℕ×ℕ) := [(5,7640),(3,7643),(48,7644),(8,7653),(13,7654),(1,7659),(8,7660),(70,7663),(0,7675),(2,7675),(19,7676),(8,7682),(14,7684),(12,7688),(4,7692),(29,7694)]
private def wheel2030At192Caps := absTableU 2 28735 wheel2030At192Qs
private theorem wheel2030At192 : p109.wheel.CapTable wheel2030At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28735 wheel2030At192Qs (by decide +kernel)
private def wheel2030At208Qs : List (ℕ×ℕ) := [(71,7699),(8,7719),(14,7721),(21,7723),(2,7727),(7,7729),(3,7730),(1,7732),(56,7733),(60,7745),(35,7763),(23,7768),(5,7773),(66,7778),(69,7796),(5,7811)]
private def wheel2030At208Caps := absTableU 2 28995 wheel2030At208Qs
private theorem wheel2030At208 : p109.wheel.CapTable wheel2030At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28995 wheel2030At208Qs (by decide +kernel)
private def wheel2030At224Qs : List (ℕ×ℕ) := [(18,7813),(1,7823),(27,7824),(69,7827),(81,7841),(15,7859),(97,7863),(0,7888)]
private def wheel2030At224Caps := absTableU 2 29457 wheel2030At224Qs
private theorem wheel2030At224 : p109.wheel.CapTable wheel2030At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29457 wheel2030At224Qs (by decide +kernel)
def C2030 : List (ℕ×ℕ) := [wheel2030At0Caps,wheel2030At16Caps,wheel2030At32Caps,wheel2030At48Caps,wheel2030At64Caps,wheel2030At80Caps,wheel2030At96Caps,wheel2030At112Caps,wheel2030At128Caps,wheel2030At144Caps,wheel2030At160Caps,wheel2030At176Caps,wheel2030At192Caps,wheel2030At208Caps,wheel2030At224Caps].flatten
private theorem caps2030 : p109.wheel.CapTable C2030 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2030At0 item hit
  · exact wheel2030At16 item hit
  · exact wheel2030At32 item hit
  · exact wheel2030At48 item hit
  · exact wheel2030At64 item hit
  · exact wheel2030At80 item hit
  · exact wheel2030At96 item hit
  · exact wheel2030At112 item hit
  · exact wheel2030At128 item hit
  · exact wheel2030At144 item hit
  · exact wheel2030At160 item hit
  · exact wheel2030At176 item hit
  · exact wheel2030At192 item hit
  · exact wheel2030At208 item hit
  · exact wheel2030At224 item hit
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1246206547021000000 289357000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p109.wheel.CapTable C2030 := caps2030
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2030 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux201LightWAt1888t2302Part8
end
section
namespace ClosedCusp.Aux201LightWAt1888t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At201To202Span3 Aux201WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2032
def qs2032 : List (ℕ×ℕ) := [(86,6646),(8,6666),(92,6669),(9,6685),(9,6691),(42,6695),(44,6705),(8,6715),(6,6720),(18,6725),(21,6726),(54,6731),(14,6745),(20,6750),(17,6758),(11,6765),(6,6769),(25,6771),(17,6776),(5,6782),(11,6783),(5,6785),(14,6787),(6,6789),(22,6791),(4,6799),(2,6801),(9,6802),(6,6805),(7,6807),(25,6809),(0,6815),(0,6816),(1,6817),(20,6818),(7,6822),(2,6825),(6,6826),(6,6828),(4,6830),(7,6831),(8,6834),(2,6836),(17,6837),(6,6842),(2,6845),(12,6846),(3,6850),(2,6851),(2,6853),(24,6854),(7,6857),(9,6859),(1,6861),(23,6862),(1,6864),(20,6865),(14,6866),(7,6872),(5,6873),(8,6874),(7,6875),(3,6877),(10,6878),(3,6879),(17,6881),(1,6885),(18,6886),(25,6889),(2,6896),(0,6897),(4,6898),(3,6902),(13,6904),(8,6906),(2,6909),(0,6910),(4,6911),(6,6913),(1,6916),(0,6917),(4,6918),(27,6919),(4,6921),(18,6923),(11,6925),(4,6927),(6,6928),(10,6930),(2,6932),(11,6933),(5,6937),(2,6939),(8,6940),(2,6941),(12,6943),(5,6946),(4,6947),(18,6948),(8,6952),(6,6954),(0,6958),(8,6959),(7,6960),(1,6962),(1,6963),(26,6964),(9,6969),(11,6972),(19,6974),(18,6977),(2,6979),(13,6981),(12,6983),(15,6988),(6,6992),(26,6994),(33,6997),(5,7005),(7,7008),(4,7010),(0,7011),(2,7012),(8,7013),(0,7017),(13,7018),(6,7021),(11,7023),(5,7026),(16,7027),(21,7033),(16,7038),(2,7041),(7,7042),(22,7047),(4,7052),(1,7053),(22,7054),(31,7060),(4,7069),(3,7070),(3,7072),(6,7073),(6,7074),(11,7076),(11,7080),(33,7082),(17,7087),(1,7091),(1,7093),(9,7094),(9,7096),(14,7097),(1,7097),(0,7098),(16,7099),(15,7105),(1,7109),(14,7110),(18,7113),(7,7119),(0,7121),(29,7122),(21,7126),(26,7136),(14,7139),(10,7144),(4,7149),(1,7151),(22,7152),(8,7158),(8,7159),(13,7163),(13,7167),(0,7171),(47,7172),(20,7182),(3,7189),(10,7190),(20,7191),(14,7196),(30,7202),(9,7205),(0,7209),(2,7209),(2,7212),(59,7214),(5,7226),(3,7229),(5,7230),(5,7232),(9,7234),(27,7237),(50,7246),(21,7254),(43,7257),(6,7269),(16,7273),(14,7277),(25,7278),(48,7283),(72,7295),(9,7312),(6,7317),(2,7320),(55,7320),(30,7332),(59,7342),(30,7362),(1,7365),(87,7365),(91,7382),(0,7409)]
private def wheel2032At0Qs : List (ℕ×ℕ) := [(86,6646),(8,6666),(92,6669),(9,6685),(9,6691),(42,6695),(44,6705),(8,6715),(6,6720),(18,6725),(21,6726),(54,6731),(14,6745),(20,6750),(17,6758),(11,6765)]
private def wheel2032At0Caps := absTableU 2 24741 wheel2032At0Qs
private theorem wheel2032At0 : p109.wheel.CapTable wheel2032At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24741 wheel2032At0Qs (by decide +kernel)
private def wheel2032At16Qs : List (ℕ×ℕ) := [(6,6769),(25,6771),(17,6776),(5,6782),(11,6783),(5,6785),(14,6787),(6,6789),(22,6791),(4,6799),(2,6801),(9,6802),(6,6805),(7,6807),(25,6809),(0,6815)]
private def wheel2032At16Caps := absTableU 2 25216 wheel2032At16Qs
private theorem wheel2032At16 : p109.wheel.CapTable wheel2032At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25216 wheel2032At16Qs (by decide +kernel)
private def wheel2032At32Qs : List (ℕ×ℕ) := [(0,6816),(1,6817),(20,6818),(7,6822),(2,6825),(6,6826),(6,6828),(4,6830),(7,6831),(8,6834),(2,6836),(17,6837),(6,6842),(2,6845),(12,6846),(3,6850)]
private def wheel2032At32Caps := absTableU 2 25396 wheel2032At32Qs
private theorem wheel2032At32 : p109.wheel.CapTable wheel2032At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25396 wheel2032At32Qs (by decide +kernel)
private def wheel2032At48Qs : List (ℕ×ℕ) := [(2,6851),(2,6853),(24,6854),(7,6857),(9,6859),(1,6861),(23,6862),(1,6864),(20,6865),(14,6866),(7,6872),(5,6873),(8,6874),(7,6875),(3,6877),(10,6878)]
private def wheel2032At48Caps := absTableU 2 25515 wheel2032At48Qs
private theorem wheel2032At48 : p109.wheel.CapTable wheel2032At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25515 wheel2032At48Qs (by decide +kernel)
private def wheel2032At64Qs : List (ℕ×ℕ) := [(3,6879),(17,6881),(1,6885),(18,6886),(25,6889),(2,6896),(0,6897),(4,6898),(3,6902),(13,6904),(8,6906),(2,6909),(0,6910),(4,6911),(6,6913),(1,6916)]
private def wheel2032At64Caps := absTableU 2 25674 wheel2032At64Qs
private theorem wheel2032At64 : p109.wheel.CapTable wheel2032At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25674 wheel2032At64Qs (by decide +kernel)
private def wheel2032At80Qs : List (ℕ×ℕ) := [(0,6917),(4,6918),(27,6919),(4,6921),(18,6923),(11,6925),(4,6927),(6,6928),(10,6930),(2,6932),(11,6933),(5,6937),(2,6939),(8,6940),(2,6941),(12,6943)]
private def wheel2032At80Caps := absTableU 2 25797 wheel2032At80Qs
private theorem wheel2032At80 : p109.wheel.CapTable wheel2032At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25797 wheel2032At80Qs (by decide +kernel)
private def wheel2032At96Qs : List (ℕ×ℕ) := [(5,6946),(4,6947),(18,6948),(8,6952),(6,6954),(0,6958),(8,6959),(7,6960),(1,6962),(1,6963),(26,6964),(9,6969),(11,6972),(19,6974),(18,6977),(2,6979)]
private def wheel2032At96Caps := absTableU 2 25939 wheel2032At96Qs
private theorem wheel2032At96 : p109.wheel.CapTable wheel2032At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25939 wheel2032At96Qs (by decide +kernel)
private def wheel2032At112Qs : List (ℕ×ℕ) := [(13,6981),(12,6983),(15,6988),(6,6992),(26,6994),(33,6997),(5,7005),(7,7008),(4,7010),(0,7011),(2,7012),(8,7013),(0,7017),(13,7018),(6,7021),(11,7023)]
private def wheel2032At112Caps := absTableU 2 26098 wheel2032At112Qs
private theorem wheel2032At112 : p109.wheel.CapTable wheel2032At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26098 wheel2032At112Qs (by decide +kernel)
private def wheel2032At128Qs : List (ℕ×ℕ) := [(5,7026),(16,7027),(21,7033),(16,7038),(2,7041),(7,7042),(22,7047),(4,7052),(1,7053),(22,7054),(31,7060),(4,7069),(3,7070),(3,7072),(6,7073),(6,7074)]
private def wheel2032At128Caps := absTableU 2 26275 wheel2032At128Qs
private theorem wheel2032At128 : p109.wheel.CapTable wheel2032At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26275 wheel2032At128Qs (by decide +kernel)
private def wheel2032At144Qs : List (ℕ×ℕ) := [(11,7076),(11,7080),(33,7082),(17,7087),(1,7091),(1,7093),(9,7094),(9,7096),(14,7097),(1,7097),(0,7098),(16,7099),(15,7105),(1,7109),(14,7110),(18,7113)]
private def wheel2032At144Caps := absTableU 2 26460 wheel2032At144Qs
private theorem wheel2032At144 : p109.wheel.CapTable wheel2032At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26460 wheel2032At144Qs (by decide +kernel)
private def wheel2032At160Qs : List (ℕ×ℕ) := [(7,7119),(0,7121),(29,7122),(21,7126),(26,7136),(14,7139),(10,7144),(4,7149),(1,7151),(22,7152),(8,7158),(8,7159),(13,7163),(13,7167),(0,7171),(47,7172)]
private def wheel2032At160Caps := absTableU 2 26647 wheel2032At160Qs
private theorem wheel2032At160 : p109.wheel.CapTable wheel2032At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26647 wheel2032At160Qs (by decide +kernel)
private def wheel2032At176Qs : List (ℕ×ℕ) := [(20,7182),(3,7189),(10,7190),(20,7191),(14,7196),(30,7202),(9,7205),(0,7209),(2,7209),(2,7212),(59,7214),(5,7226),(3,7229),(5,7230),(5,7232),(9,7234)]
private def wheel2032At176Caps := absTableU 2 26886 wheel2032At176Qs
private theorem wheel2032At176 : p109.wheel.CapTable wheel2032At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26886 wheel2032At176Qs (by decide +kernel)
private def wheel2032At192Qs : List (ℕ×ℕ) := [(27,7237),(50,7246),(21,7254),(43,7257),(6,7269),(16,7273),(14,7277),(25,7278),(48,7283),(72,7295),(9,7312),(6,7317),(2,7320),(55,7320),(30,7332),(59,7342)]
private def wheel2032At192Caps := absTableU 2 27098 wheel2032At192Qs
private theorem wheel2032At192 : p109.wheel.CapTable wheel2032At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27098 wheel2032At192Qs (by decide +kernel)
private def wheel2032At208Qs : List (ℕ×ℕ) := [(30,7362),(1,7365),(87,7365),(91,7382),(0,7409)]
private def wheel2032At208Caps := absTableU 2 27597 wheel2032At208Qs
private theorem wheel2032At208 : p109.wheel.CapTable wheel2032At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27597 wheel2032At208Qs (by decide +kernel)
def C2032 : List (ℕ×ℕ) := [wheel2032At0Caps,wheel2032At16Caps,wheel2032At32Caps,wheel2032At48Caps,wheel2032At64Caps,wheel2032At80Caps,wheel2032At96Caps,wheel2032At112Caps,wheel2032At128Caps,wheel2032At144Caps,wheel2032At160Caps,wheel2032At176Caps,wheel2032At192Caps,wheel2032At208Caps].flatten
private theorem caps2032 : p109.wheel.CapTable C2032 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1244039765552000000 288703000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p109.wheel.CapTable C2032 := caps2032
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
def qs2034 : List (ℕ×ℕ) := [(44,6233),(17,6246),(31,6252),(12,6258),(56,6261),(9,6270),(4,6272),(60,6274),(3,6287),(9,6288),(0,6293),(40,6294),(2,6307),(24,6308),(7,6313),(33,6316),(4,6319),(15,6321),(1,6324),(27,6325),(17,6332),(2,6336),(11,6338),(1,6341),(12,6342),(7,6344),(45,6347),(4,6357),(2,6359),(1,6361),(0,6362),(2,6363),(20,6364),(30,6371),(2,6376),(1,6377),(3,6378),(19,6379),(4,6381),(2,6384),(22,6385),(1,6391),(0,6392),(11,6393),(1,6396),(20,6397),(2,6399),(12,6400),(2,6407),(8,6408),(12,6410),(2,6413),(1,6414),(25,6415),(1,6418),(6,6419),(9,6421),(5,6423),(13,6425),(5,6427),(18,6431),(7,6434),(1,6438),(20,6439),(5,6440),(18,6443),(1,6447),(7,6448),(14,6449),(11,6453),(2,6456),(14,6458),(20,6461),(10,6469),(2,6474),(8,6475),(7,6476),(24,6479),(11,6480),(4,6482),(7,6484),(4,6487),(6,6488),(1,6490),(18,6492),(1,6495),(2,6497),(8,6498),(11,6502),(6,6505),(7,6506),(0,6508),(1,6509),(3,6510),(10,6511),(2,6513),(14,6515),(4,6519),(14,6520),(0,6522),(11,6523),(3,6527),(2,6529),(1,6530),(9,6531),(7,6533),(12,6534),(23,6537),(1,6541),(12,6542),(1,6547),(3,6548),(4,6549),(12,6551),(11,6553),(13,6555),(8,6558),(9,6561),(8,6563),(13,6564),(4,6566),(7,6568),(4,6569),(5,6570),(11,6572),(12,6575),(5,6578),(7,6580),(0,6581),(2,6582),(1,6583),(11,6584),(9,6588),(13,6591),(2,6594),(12,6595),(13,6599),(8,6603),(2,6606),(0,6607),(7,6608),(4,6611),(49,6613),(2,6620),(4,6621),(3,6623),(12,6624),(9,6627),(11,6630),(11,6633),(3,6638),(4,6639),(5,6640),(0,6642),(13,6643),(3,6645),(23,6646),(5,6650),(7,6652),(9,6654),(1,6657),(1,6658),(11,6659),(13,6661),(1,6664),(11,6665),(2,6666),(8,6667),(4,6671),(24,6672),(2,6676),(24,6678),(4,6681),(11,6681),(14,6683),(6,6685),(2,6690),(7,6691),(27,6694),(2,6701),(6,6702),(9,6703),(9,6707),(3,6709),(10,6710),(17,6714),(5,6717),(8,6719),(6,6725),(26,6726),(6,6729),(34,6731),(10,6740),(1,6743),(2,6744),(5,6744),(20,6746),(12,6754),(38,6758),(10,6772),(11,6773),(0,6775),(35,6776),(1,6785),(19,6786),(12,6790),(5,6794),(25,6796),(16,6804),(4,6809),(15,6811),(6,6815),(12,6817),(34,6819),(9,6830),(2,6832),(8,6834),(5,6836),(12,6838),(6,6841),(4,6844),(57,6846),(0,6860),(6,6860),(48,6861),(14,6866),(11,6872),(1,6874),(68,6874),(12,6887),(22,6892),(60,6898),(58,6920),(24,6927),(1,6933),(82,6934),(0,6954)]
private def wheel2034At0Qs : List (ℕ×ℕ) := [(44,6233),(17,6246),(31,6252),(12,6258),(56,6261),(9,6270),(4,6272),(60,6274),(3,6287),(9,6288),(0,6293),(40,6294),(2,6307),(24,6308),(7,6313),(33,6316)]
private def wheel2034At0Caps := absTableU 2 23085 wheel2034At0Qs
private theorem wheel2034At0 : p109.wheel.CapTable wheel2034At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23085 wheel2034At0Qs (by decide +kernel)
private def wheel2034At16Qs : List (ℕ×ℕ) := [(4,6319),(15,6321),(1,6324),(27,6325),(17,6332),(2,6336),(11,6338),(1,6341),(12,6342),(7,6344),(45,6347),(4,6357),(2,6359),(1,6361),(0,6362),(2,6363)]
private def wheel2034At16Caps := absTableU 2 23452 wheel2034At16Qs
private theorem wheel2034At16 : p109.wheel.CapTable wheel2034At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23452 wheel2034At16Qs (by decide +kernel)
private def wheel2034At32Qs : List (ℕ×ℕ) := [(20,6364),(30,6371),(2,6376),(1,6377),(3,6378),(19,6379),(4,6381),(2,6384),(22,6385),(1,6391),(0,6392),(11,6393),(1,6396),(20,6397),(2,6399),(12,6400)]
private def wheel2034At32Caps := absTableU 2 23619 wheel2034At32Qs
private theorem wheel2034At32 : p109.wheel.CapTable wheel2034At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23619 wheel2034At32Qs (by decide +kernel)
private def wheel2034At48Qs : List (ℕ×ℕ) := [(2,6407),(8,6408),(12,6410),(2,6413),(1,6414),(25,6415),(1,6418),(6,6419),(9,6421),(5,6423),(13,6425),(5,6427),(18,6431),(7,6434),(1,6438),(20,6439)]
private def wheel2034At48Caps := absTableU 2 23785 wheel2034At48Qs
private theorem wheel2034At48 : p109.wheel.CapTable wheel2034At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23785 wheel2034At48Qs (by decide +kernel)
private def wheel2034At64Qs : List (ℕ×ℕ) := [(5,6440),(18,6443),(1,6447),(7,6448),(14,6449),(11,6453),(2,6456),(14,6458),(20,6461),(10,6469),(2,6474),(8,6475),(7,6476),(24,6479),(11,6480),(4,6482)]
private def wheel2034At64Caps := absTableU 2 23936 wheel2034At64Qs
private theorem wheel2034At64 : p109.wheel.CapTable wheel2034At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23936 wheel2034At64Qs (by decide +kernel)
private def wheel2034At80Qs : List (ℕ×ℕ) := [(7,6484),(4,6487),(6,6488),(1,6490),(18,6492),(1,6495),(2,6497),(8,6498),(11,6502),(6,6505),(7,6506),(0,6508),(1,6509),(3,6510),(10,6511),(2,6513)]
private def wheel2034At80Caps := absTableU 2 24110 wheel2034At80Qs
private theorem wheel2034At80 : p109.wheel.CapTable wheel2034At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24110 wheel2034At80Qs (by decide +kernel)
private def wheel2034At96Qs : List (ℕ×ℕ) := [(14,6515),(4,6519),(14,6520),(0,6522),(11,6523),(3,6527),(2,6529),(1,6530),(9,6531),(7,6533),(12,6534),(23,6537),(1,6541),(12,6542),(1,6547),(3,6548)]
private def wheel2034At96Caps := absTableU 2 24213 wheel2034At96Qs
private theorem wheel2034At96 : p109.wheel.CapTable wheel2034At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24213 wheel2034At96Qs (by decide +kernel)
private def wheel2034At112Qs : List (ℕ×ℕ) := [(4,6549),(12,6551),(11,6553),(13,6555),(8,6558),(9,6561),(8,6563),(13,6564),(4,6566),(7,6568),(4,6569),(5,6570),(11,6572),(12,6575),(5,6578),(7,6580)]
private def wheel2034At112Caps := absTableU 2 24346 wheel2034At112Qs
private theorem wheel2034At112 : p109.wheel.CapTable wheel2034At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24346 wheel2034At112Qs (by decide +kernel)
private def wheel2034At128Qs : List (ℕ×ℕ) := [(0,6581),(2,6582),(1,6583),(11,6584),(9,6588),(13,6591),(2,6594),(12,6595),(13,6599),(8,6603),(2,6606),(0,6607),(7,6608),(4,6611),(49,6613),(2,6620)]
private def wheel2034At128Caps := absTableU 2 24495 wheel2034At128Qs
private theorem wheel2034At128 : p109.wheel.CapTable wheel2034At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24495 wheel2034At128Qs (by decide +kernel)
private def wheel2034At144Qs : List (ℕ×ℕ) := [(4,6621),(3,6623),(12,6624),(9,6627),(11,6630),(11,6633),(3,6638),(4,6639),(5,6640),(0,6642),(13,6643),(3,6645),(23,6646),(5,6650),(7,6652),(9,6654)]
private def wheel2034At144Caps := absTableU 2 24646 wheel2034At144Qs
private theorem wheel2034At144 : p109.wheel.CapTable wheel2034At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24646 wheel2034At144Qs (by decide +kernel)
private def wheel2034At160Qs : List (ℕ×ℕ) := [(1,6657),(1,6658),(11,6659),(13,6661),(1,6664),(11,6665),(2,6666),(8,6667),(4,6671),(24,6672),(2,6676),(24,6678),(4,6681),(11,6681),(14,6683),(6,6685)]
private def wheel2034At160Caps := absTableU 2 24784 wheel2034At160Qs
private theorem wheel2034At160 : p109.wheel.CapTable wheel2034At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24784 wheel2034At160Qs (by decide +kernel)
private def wheel2034At176Qs : List (ℕ×ℕ) := [(2,6690),(7,6691),(27,6694),(2,6701),(6,6702),(9,6703),(9,6707),(3,6709),(10,6710),(17,6714),(5,6717),(8,6719),(6,6725),(26,6726),(6,6729),(34,6731)]
private def wheel2034At176Caps := absTableU 2 24937 wheel2034At176Qs
private theorem wheel2034At176 : p109.wheel.CapTable wheel2034At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24937 wheel2034At176Qs (by decide +kernel)
private def wheel2034At192Qs : List (ℕ×ℕ) := [(10,6740),(1,6743),(2,6744),(5,6744),(20,6746),(12,6754),(38,6758),(10,6772),(11,6773),(0,6775),(35,6776),(1,6785),(19,6786),(12,6790),(5,6794),(25,6796)]
private def wheel2034At192Caps := absTableU 2 25130 wheel2034At192Qs
private theorem wheel2034At192 : p109.wheel.CapTable wheel2034At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25130 wheel2034At192Qs (by decide +kernel)
private def wheel2034At208Qs : List (ℕ×ℕ) := [(16,6804),(4,6809),(15,6811),(6,6815),(12,6817),(34,6819),(9,6830),(2,6832),(8,6834),(5,6836),(12,6838),(6,6841),(4,6844),(57,6846),(0,6860),(6,6860)]
private def wheel2034At208Caps := absTableU 2 25352 wheel2034At208Qs
private theorem wheel2034At208 : p109.wheel.CapTable wheel2034At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25352 wheel2034At208Qs (by decide +kernel)
private def wheel2034At224Qs : List (ℕ×ℕ) := [(48,6861),(14,6866),(11,6872),(1,6874),(68,6874),(12,6887),(22,6892),(60,6898),(58,6920),(24,6927),(1,6933),(82,6934),(0,6954)]
private def wheel2034At224Caps := absTableU 2 25564 wheel2034At224Qs
private theorem wheel2034At224 : p109.wheel.CapTable wheel2034At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25564 wheel2034At224Qs (by decide +kernel)
def C2034 : List (ℕ×ℕ) := [wheel2034At0Caps,wheel2034At16Caps,wheel2034At32Caps,wheel2034At48Caps,wheel2034At64Caps,wheel2034At80Caps,wheel2034At96Caps,wheel2034At112Caps,wheel2034At128Caps,wheel2034At144Caps,wheel2034At160Caps,wheel2034At176Caps,wheel2034At192Caps,wheel2034At208Caps,wheel2034At224Caps].flatten
private theorem caps2034 : p109.wheel.CapTable C2034 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1239511220820000000 288051000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p109.wheel.CapTable C2034 := caps2034
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(68,5852),(2,5867),(45,5869),(1,5885),(2,5886),(63,5887),(3,5897),(7,5898),(4,5900),(54,5904),(1,5915),(4,5917),(3,5918),(0,5921),(37,5922),(9,5933),(25,5934),(10,5938),(31,5941),(1,5946),(12,5947),(1,5951),(6,5952),(13,5956),(21,5959),(5,5964),(1,5966),(0,5967),(18,5968),(26,5973),(6,5981),(2,5982),(12,5983),(13,5984),(18,5986),(9,5989),(13,5990),(10,5993),(3,5997),(8,5999),(23,6002),(1,6007),(29,6009),(0,6015),(2,6016),(2,6018),(4,6020),(5,6022),(0,6023),(1,6024),(32,6025),(7,6031),(6,6034),(2,6035),(14,6036),(3,6038),(7,6040),(3,6043),(5,6045),(1,6047),(1,6048),(24,6049),(11,6053),(2,6054),(7,6056),(0,6059),(0,6060),(4,6061),(27,6063),(1,6068),(12,6069),(10,6072),(8,6073),(1,6074),(6,6075),(1,6078),(0,6079),(12,6080),(4,6084),(5,6086),(0,6088),(2,6089),(1,6090),(0,6091),(1,6092),(0,6093),(4,6094),(2,6095),(17,6096),(27,6099),(0,6101),(12,6102),(2,6104),(2,6106),(3,6107),(16,6108),(0,6113),(5,6114),(13,6115),(3,6117),(4,6119),(0,6120),(4,6121),(11,6124),(5,6125),(1,6127),(9,6129),(0,6131),(22,6132),(2,6134),(0,6135),(4,6136),(4,6137),(4,6139),(4,6140),(9,6143),(2,6145),(3,6146),(1,6149),(20,6150),(4,6152),(9,6153),(2,6155),(4,6156),(0,6160),(10,6161),(1,6164),(1,6165),(20,6166),(4,6169),(9,6170),(1,6172),(2,6173),(3,6174),(7,6176),(29,6179),(0,6183),(1,6184),(5,6185),(3,6186),(8,6187),(2,6189),(1,6191),(5,6193),(1,6194),(18,6195),(15,6198),(2,6201),(1,6202),(4,6203),(1,6205),(4,6206),(15,6207),(19,6212),(2,6214),(6,6215),(4,6217),(8,6218),(10,6221),(1,6224),(14,6225),(4,6229),(6,6230),(4,6231),(18,6233),(1,6236),(0,6237),(2,6238),(2,6240),(1,6241),(0,6242),(4,6243),(8,6244),(39,6246),(1,6254),(8,6256),(6,6259),(19,6260),(0,6263),(26,6264),(5,6267),(17,6269),(2,6272),(1,6273),(9,6274),(16,6278),(25,6282),(12,6286),(0,6289),(6,6290),(6,6293),(2,6295),(5,6296),(3,6298),(13,6300),(41,6303),(2,6315),(27,6316),(7,6318),(18,6320),(1,6324),(2,6325),(9,6326),(2,6329),(32,6331),(1,6338),(12,6339),(13,6343),(8,6345),(0,6348),(3,6349),(33,6351),(11,6356),(1,6361),(27,6362),(17,6372),(9,6374),(4,6376),(5,6378),(37,6380),(3,6387),(6,6388),(29,6391),(10,6398),(5,6400),(16,6403),(1,6409),(5,6410),(71,6412),(0,6426),(30,6426),(5,6435),(24,6438),(13,6441),(8,6446),(65,6447),(2,6465),(6,6466),(55,6469),(14,6480),(68,6484),(8,6505),(78,6507),(0,6529)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(68,5852),(2,5867),(45,5869),(1,5885),(2,5886),(63,5887),(3,5897),(7,5898),(4,5900),(54,5904),(1,5915),(4,5917),(3,5918),(0,5921),(37,5922),(9,5933)]
private def wheel2036At0Caps := absTableU 2 21582 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21582 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(25,5934),(10,5938),(31,5941),(1,5946),(12,5947),(1,5951),(6,5952),(13,5956),(21,5959),(5,5964),(1,5966),(0,5967),(18,5968),(26,5973),(6,5981),(2,5982)]
private def wheel2036At16Caps := absTableU 2 21901 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21901 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(12,5983),(13,5984),(18,5986),(9,5989),(13,5990),(10,5993),(3,5997),(8,5999),(23,6002),(1,6007),(29,6009),(0,6015),(2,6016),(2,6018),(4,6020),(5,6022)]
private def wheel2036At32Caps := absTableU 2 22095 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22095 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(0,6023),(1,6024),(32,6025),(7,6031),(6,6034),(2,6035),(14,6036),(3,6038),(7,6040),(3,6043),(5,6045),(1,6047),(1,6048),(24,6049),(11,6053),(2,6054)]
private def wheel2036At48Caps := absTableU 2 22263 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22263 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(7,6056),(0,6059),(0,6060),(4,6061),(27,6063),(1,6068),(12,6069),(10,6072),(8,6073),(1,6074),(6,6075),(1,6078),(0,6079),(12,6080),(4,6084),(5,6086)]
private def wheel2036At64Caps := absTableU 2 22398 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22398 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(0,6088),(2,6089),(1,6090),(0,6091),(1,6092),(0,6093),(4,6094),(2,6095),(17,6096),(27,6099),(0,6101),(12,6102),(2,6104),(2,6106),(3,6107),(16,6108)]
private def wheel2036At80Caps := absTableU 2 22512 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22512 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(0,6113),(5,6114),(13,6115),(3,6117),(4,6119),(0,6120),(4,6121),(11,6124),(5,6125),(1,6127),(9,6129),(0,6131),(22,6132),(2,6134),(0,6135),(4,6136)]
private def wheel2036At96Caps := absTableU 2 22617 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22617 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(4,6137),(4,6139),(4,6140),(9,6143),(2,6145),(3,6146),(1,6149),(20,6150),(4,6152),(9,6153),(2,6155),(4,6156),(0,6160),(10,6161),(1,6164),(1,6165)]
private def wheel2036At112Caps := absTableU 2 22716 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22716 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(20,6166),(4,6169),(9,6170),(1,6172),(2,6173),(3,6174),(7,6176),(29,6179),(0,6183),(1,6184),(5,6185),(3,6186),(8,6187),(2,6189),(1,6191),(5,6193)]
private def wheel2036At128Caps := absTableU 2 22810 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22810 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(1,6194),(18,6195),(15,6198),(2,6201),(1,6202),(4,6203),(1,6205),(4,6206),(15,6207),(19,6212),(2,6214),(6,6215),(4,6217),(8,6218),(10,6221),(1,6224)]
private def wheel2036At144Caps := absTableU 2 22926 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22926 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(14,6225),(4,6229),(6,6230),(4,6231),(18,6233),(1,6236),(0,6237),(2,6238),(2,6240),(1,6241),(0,6242),(4,6243),(8,6244),(39,6246),(1,6254),(8,6256)]
private def wheel2036At160Caps := absTableU 2 23053 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23053 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(6,6259),(19,6260),(0,6263),(26,6264),(5,6267),(17,6269),(2,6272),(1,6273),(9,6274),(16,6278),(25,6282),(12,6286),(0,6289),(6,6290),(6,6293),(2,6295)]
private def wheel2036At176Caps := absTableU 2 23181 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23181 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(5,6296),(3,6298),(13,6300),(41,6303),(2,6315),(27,6316),(7,6318),(18,6320),(1,6324),(2,6325),(9,6326),(2,6329),(32,6331),(1,6338),(12,6339),(13,6343)]
private def wheel2036At192Caps := absTableU 2 23349 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23349 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(8,6345),(0,6348),(3,6349),(33,6351),(11,6356),(1,6361),(27,6362),(17,6372),(9,6374),(4,6376),(5,6378),(37,6380),(3,6387),(6,6388),(29,6391),(10,6398)]
private def wheel2036At208Caps := absTableU 2 23553 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23553 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(5,6400),(16,6403),(1,6409),(5,6410),(71,6412),(0,6426),(30,6426),(5,6435),(24,6438),(13,6441),(8,6446),(65,6447),(2,6465),(6,6466),(55,6469),(14,6480)]
private def wheel2036At224Caps := absTableU 2 23772 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23772 wheel2036At224Qs (by decide +kernel)
private def wheel2036At240Qs : List (ℕ×ℕ) := [(68,6484),(8,6505),(78,6507),(0,6529)]
private def wheel2036At240Caps := absTableU 2 24108 wheel2036At240Qs
private theorem wheel2036At240 : p109.wheel.CapTable wheel2036At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24108 wheel2036At240Qs (by decide +kernel)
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
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1236207096541000000 287400000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(44,5497),(11,5511),(39,5512),(4,5523),(20,5525),(32,5529),(12,5537),(9,5541),(30,5545),(8,5551),(0,5554),(19,5555),(11,5561),(0,5566),(22,5567),(10,5570),(25,5571),(3,5575),(1,5577),(2,5578),(30,5579),(1,5589),(1,5591),(6,5592),(7,5593),(8,5594),(12,5596),(1,5599),(3,5600),(2,5601),(11,5603),(1,5607),(0,5608),(20,5610),(4,5613),(17,5614),(8,5616),(14,5619),(0,5621),(6,5622),(4,5624),(1,5627),(10,5628),(7,5629),(4,5632),(3,5633),(25,5635),(0,5639),(4,5640),(0,5642),(1,5643),(5,5644),(17,5645),(3,5648),(18,5649),(5,5652),(10,5654),(3,5656),(12,5658),(18,5659),(4,5666),(4,5667),(16,5669),(8,5671),(3,5673),(4,5674),(5,5675),(6,5678),(37,5680),(13,5684),(1,5687),(3,5688),(3,5690),(4,5691),(7,5694),(2,5696),(0,5698),(14,5699),(3,5704),(4,5705),(1,5707),(6,5708),(0,5709),(11,5710),(1,5713),(0,5715),(19,5716),(8,5717),(3,5719),(4,5720),(0,5721),(4,5722),(7,5724),(3,5725),(2,5726),(0,5727),(28,5728),(2,5730),(0,5731),(0,5732),(0,5733),(9,5734),(4,5735),(1,5738),(1,5739),(5,5740),(15,5743),(1,5747),(1,5748),(5,5749),(5,5750),(12,5751),(1,5754),(5,5756),(0,5757),(2,5758),(17,5759),(1,5760),(0,5761),(19,5762),(11,5765),(11,5767),(0,5770),(7,5771),(5,5773),(14,5774),(12,5776),(9,5778),(0,5782),(12,5783),(2,5784),(10,5785),(0,5787),(2,5788),(7,5789),(12,5792),(13,5797),(4,5799),(3,5801),(7,5802),(10,5804),(1,5805),(19,5806),(1,5810),(32,5811),(4,5819),(8,5820),(0,5822),(19,5823),(8,5829),(4,5831),(5,5834),(10,5835),(1,5837),(9,5838),(8,5840),(4,5841),(7,5843),(6,5847),(0,5848),(13,5849),(9,5853),(0,5857),(15,5858),(2,5860),(32,5861),(2,5866),(8,5867),(5,5871),(9,5873),(10,5874),(0,5880),(2,5881),(1,5882),(2,5883),(39,5884),(1,5889),(11,5889),(18,5893),(3,5897),(8,5898),(1,5901),(7,5903),(5,5905),(7,5906),(4,5908),(3,5909),(4,5911),(29,5913),(1,5920),(11,5921),(12,5927),(7,5931),(5,5932),(11,5933),(30,5935),(12,5940),(18,5942),(2,5944),(0,5945),(1,5946),(2,5947),(29,5949),(12,5958),(6,5960),(55,5962),(1,5979),(5,5980),(32,5982),(7,5986),(10,5987),(18,5989),(9,5992),(6,5995),(5,5998),(29,6000),(6,6007),(11,6011),(15,6015),(55,6017),(12,6034),(18,6036),(8,6040),(10,6044),(19,6048),(3,6052),(67,6052),(39,6070),(16,6080),(6,6085),(7,6088),(72,6093),(59,6106),(12,6124),(0,6126)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(44,5497),(11,5511),(39,5512),(4,5523),(20,5525),(32,5529),(12,5537),(9,5541),(30,5545),(8,5551),(0,5554),(19,5555),(11,5561),(0,5566),(22,5567),(10,5570)]
private def wheel2038At0Caps := absTableU 2 20166 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20166 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(25,5571),(3,5575),(1,5577),(2,5578),(30,5579),(1,5589),(1,5591),(6,5592),(7,5593),(8,5594),(12,5596),(1,5599),(3,5600),(2,5601),(11,5603),(1,5607)]
private def wheel2038At16Caps := absTableU 2 20453 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20453 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(0,5608),(20,5610),(4,5613),(17,5614),(8,5616),(14,5619),(0,5621),(6,5622),(4,5624),(1,5627),(10,5628),(7,5629),(4,5632),(3,5633),(25,5635),(0,5639)]
private def wheel2038At32Caps := absTableU 2 20583 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20583 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(4,5640),(0,5642),(1,5643),(5,5644),(17,5645),(3,5648),(18,5649),(5,5652),(10,5654),(3,5656),(12,5658),(18,5659),(4,5666),(4,5667),(16,5669),(8,5671)]
private def wheel2038At48Caps := absTableU 2 20722 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20722 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(3,5673),(4,5674),(5,5675),(6,5678),(37,5680),(13,5684),(1,5687),(3,5688),(3,5690),(4,5691),(7,5694),(2,5696),(0,5698),(14,5699),(3,5704),(4,5705)]
private def wheel2038At64Caps := absTableU 2 20866 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20866 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(1,5707),(6,5708),(0,5709),(11,5710),(1,5713),(0,5715),(19,5716),(8,5717),(3,5719),(4,5720),(0,5721),(4,5722),(7,5724),(3,5725),(2,5726),(0,5727)]
private def wheel2038At80Caps := absTableU 2 20991 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20991 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(28,5728),(2,5730),(0,5731),(0,5732),(0,5733),(9,5734),(4,5735),(1,5738),(1,5739),(5,5740),(15,5743),(1,5747),(1,5748),(5,5749),(5,5750),(12,5751)]
private def wheel2038At96Caps := absTableU 2 21076 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21076 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(1,5754),(5,5756),(0,5757),(2,5758),(17,5759),(1,5760),(0,5761),(19,5762),(11,5765),(11,5767),(0,5770),(7,5771),(5,5773),(14,5774),(12,5776),(9,5778)]
private def wheel2038At112Caps := absTableU 2 21181 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21181 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(0,5782),(12,5783),(2,5784),(10,5785),(0,5787),(2,5788),(7,5789),(12,5792),(13,5797),(4,5799),(3,5801),(7,5802),(10,5804),(1,5805),(19,5806),(1,5810)]
private def wheel2038At128Caps := absTableU 2 21311 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21311 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(32,5811),(4,5819),(8,5820),(0,5822),(19,5823),(8,5829),(4,5831),(5,5834),(10,5835),(1,5837),(9,5838),(8,5840),(4,5841),(7,5843),(6,5847),(0,5848)]
private def wheel2038At144Caps := absTableU 2 21430 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21430 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(13,5849),(9,5853),(0,5857),(15,5858),(2,5860),(32,5861),(2,5866),(8,5867),(5,5871),(9,5873),(10,5874),(0,5880),(2,5881),(1,5882),(2,5883),(39,5884)]
private def wheel2038At160Caps := absTableU 2 21571 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21571 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(1,5889),(11,5889),(18,5893),(3,5897),(8,5898),(1,5901),(7,5903),(5,5905),(7,5906),(4,5908),(3,5909),(4,5911),(29,5913),(1,5920),(11,5921),(12,5927)]
private def wheel2038At176Caps := absTableU 2 21736 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21736 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(7,5931),(5,5932),(11,5933),(30,5935),(12,5940),(18,5942),(2,5944),(0,5945),(1,5946),(2,5947),(29,5949),(12,5958),(6,5960),(55,5962),(1,5979),(5,5980)]
private def wheel2038At192Caps := absTableU 2 21877 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21877 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(32,5982),(7,5986),(10,5987),(18,5989),(9,5992),(6,5995),(5,5998),(29,6000),(6,6007),(11,6011),(15,6015),(55,6017),(12,6034),(18,6036),(8,6040),(10,6044)]
private def wheel2038At208Caps := absTableU 2 22089 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22089 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(19,6048),(3,6052),(67,6052),(39,6070),(16,6080),(6,6085),(7,6088),(72,6093),(59,6106),(12,6124),(0,6126)]
private def wheel2038At224Caps := absTableU 2 22356 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22356 wheel2038At224Qs (by decide +kernel)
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
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1233341136252000000 286752000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(47,5163),(3,5178),(52,5180),(0,5192),(5,5193),(44,5195),(4,5206),(1,5207),(13,5208),(33,5211),(10,5220),(23,5223),(29,5229),(5,5234),(13,5235),(6,5238),(23,5240),(8,5248),(20,5251),(1,5253),(3,5254),(22,5255),(15,5262),(2,5266),(10,5268),(3,5269),(3,5270),(32,5271),(13,5277),(7,5280),(2,5283),(8,5285),(0,5287),(23,5289),(2,5296),(7,5298),(20,5299),(8,5303),(1,5306),(2,5307),(6,5308),(2,5310),(14,5311),(1,5312),(24,5313),(0,5320),(1,5321),(27,5322),(0,5326),(2,5328),(1,5329),(4,5330),(2,5332),(12,5334),(13,5336),(0,5340),(13,5341),(12,5344),(3,5346),(1,5347),(1,5348),(6,5350),(4,5351),(2,5353),(5,5355),(5,5356),(6,5359),(8,5362),(11,5363),(1,5365),(0,5366),(11,5367),(7,5368),(13,5370),(3,5372),(3,5374),(1,5375),(1,5376),(1,5377),(1,5378),(12,5379),(4,5380),(0,5382),(19,5383),(2,5388),(4,5389),(4,5390),(1,5391),(2,5392),(1,5394),(6,5395),(0,5397),(10,5398),(2,5399),(2,5400),(1,5402),(6,5403),(2,5406),(3,5407),(1,5408),(3,5409),(4,5410),(16,5411),(2,5413),(6,5414),(2,5415),(0,5416),(1,5417),(9,5418),(1,5419),(0,5420),(1,5421),(9,5423),(1,5425),(0,5426),(5,5427),(17,5428),(1,5429),(0,5430),(16,5431),(0,5433),(6,5434),(1,5436),(1,5437),(18,5438),(19,5440),(3,5442),(5,5444),(1,5445),(16,5446),(11,5450),(3,5455),(2,5457),(11,5459),(5,5460),(0,5463),(7,5464),(5,5465),(0,5468),(2,5469),(2,5471),(11,5473),(35,5477),(7,5481),(2,5482),(0,5483),(7,5484),(2,5487),(2,5488),(17,5489),(3,5491),(4,5492),(0,5494),(10,5495),(21,5497),(5,5501),(2,5502),(13,5503),(3,5508),(16,5510),(6,5514),(1,5518),(11,5519),(6,5521),(4,5521),(2,5522),(8,5524),(21,5527),(16,5532),(1,5534),(12,5536),(9,5539),(2,5542),(1,5543),(3,5544),(1,5545),(12,5546),(17,5549),(10,5552),(0,5556),(19,5557),(1,5562),(7,5563),(21,5566),(1,5570),(12,5571),(6,5572),(18,5573),(1,5576),(8,5577),(0,5581),(13,5582),(7,5584),(16,5587),(20,5594),(10,5599),(6,5601),(1,5604),(11,5605),(0,5609),(16,5611),(1,5613),(33,5614),(22,5621),(4,5626),(1,5629),(10,5630),(6,5631),(9,5633),(5,5637),(1,5639),(54,5640),(10,5651),(13,5654),(7,5656),(23,5657),(4,5665),(15,5667),(38,5671),(12,5678),(14,5683),(22,5687),(26,5688),(16,5697),(17,5704),(2,5710),(45,5711),(66,5722),(16,5734),(50,5739),(0,5756)]
def C2040 := absTableU 2 18858 qs2040
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1230442681508000000 286105000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p97.wheel.CapTable C2040 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18858 qs2040 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(39,4848),(1,4862),(38,4863),(2,4873),(32,4875),(0,4883),(11,4884),(11,4886),(7,4890),(5,4892),(15,4894),(1,4898),(18,4899),(11,4902),(1,4904),(6,4905),(22,4906),(1,4911),(0,4913),(18,4914),(2,4917),(7,4919),(20,4923),(5,4926),(1,4929),(6,4930),(5,4932),(17,4934),(12,4936),(3,4938),(1,4940),(11,4941),(11,4945),(1,4946),(2,4947),(2,4948),(27,4949),(2,4953),(16,4955),(10,4956),(4,4959),(4,4960),(8,4963),(25,4966),(6,4970),(2,4972),(3,4974),(4,4975),(3,4977),(5,4978),(34,4979),(5,4986),(6,4988),(1,4991),(14,4992),(7,4994),(7,4995),(1,4999),(2,5001),(5,5002),(36,5003),(3,5010),(2,5012),(4,5013),(1,5014),(2,5015),(9,5016),(2,5017),(20,5018),(4,5024),(2,5025),(18,5026),(2,5029),(2,5030),(4,5031),(10,5033),(10,5036),(5,5039),(1,5040),(2,5043),(1,5044),(1,5045),(2,5046),(13,5047),(2,5052),(0,5053),(11,5054),(14,5057),(1,5059),(2,5060),(2,5061),(16,5062),(3,5064),(2,5065),(0,5066),(0,5067),(12,5068),(0,5069),(2,5070),(5,5072),(2,5074),(2,5075),(1,5076),(5,5077),(3,5078),(11,5080),(1,5084),(22,5085),(7,5086),(6,5089),(6,5091),(2,5092),(0,5093),(6,5094),(7,5096),(16,5097),(5,5101),(2,5102),(9,5103),(1,5104),(2,5105),(4,5106),(1,5107),(8,5108),(6,5111),(2,5113),(24,5114),(4,5115),(2,5117),(8,5118),(7,5122),(7,5125),(20,5126),(2,5132),(0,5134),(1,5135),(0,5136),(26,5137),(7,5141),(6,5144),(7,5146),(0,5147),(7,5148),(2,5150),(20,5152),(21,5157),(1,5161),(9,5162),(1,5163),(2,5163),(16,5164),(4,5167),(2,5169),(1,5170),(4,5171),(1,5173),(10,5174),(9,5178),(1,5182),(29,5182),(0,5188),(10,5189),(2,5191),(5,5192),(6,5194),(1,5197),(32,5198),(1,5203),(8,5205),(2,5208),(4,5209),(5,5210),(10,5211),(0,5214),(19,5215),(12,5219),(15,5223),(7,5227),(29,5229),(5,5234),(2,5235),(4,5236),(8,5237),(14,5239),(6,5244),(14,5246),(23,5251),(3,5255),(11,5256),(24,5258),(19,5265),(2,5271),(3,5271),(23,5272),(4,5276),(21,5277),(2,5283),(33,5285),(1,5296),(25,5297),(17,5303),(28,5308),(1,5314),(12,5315),(38,5318),(3,5326),(18,5329),(12,5336),(20,5338),(27,5345),(34,5352),(26,5363),(8,5368),(20,5371),(32,5375),(62,5384),(0,5404)]
def C2042 := absTableU 2 17616 qs2042
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1227199742283000000 285461000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p97.wheel.CapTable C2042 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17616 qs2042 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(47,4550),(7,4563),(41,4566),(2,4575),(13,4577),(19,4581),(7,4588),(9,4590),(13,4592),(17,4597),(2,4599),(3,4601),(23,4602),(14,4607),(1,4612),(1,4613),(6,4614),(32,4616),(6,4624),(1,4626),(15,4627),(17,4630),(1,4635),(14,4636),(0,4639),(5,4640),(14,4641),(5,4646),(10,4649),(12,4650),(2,4654),(3,4656),(7,4657),(0,4659),(0,4660),(0,4661),(16,4662),(17,4665),(2,4666),(1,4668),(25,4669),(1,4672),(1,4673),(6,4674),(0,4675),(1,4676),(6,4677),(1,4680),(11,4681),(0,4684),(5,4685),(6,4687),(4,4688),(1,4689),(5,4690),(6,4693),(1,4695),(0,4696),(2,4697),(18,4698),(1,4700),(1,4701),(20,4702),(8,4705),(0,4706),(7,4707),(1,4708),(7,4709),(16,4710),(2,4713),(9,4714),(1,4715),(0,4716),(10,4717),(0,4719),(10,4720),(8,4722),(1,4724),(0,4726),(11,4727),(1,4730),(16,4731),(2,4733),(2,4734),(1,4735),(1,4736),(4,4737),(1,4739),(2,4740),(2,4741),(6,4743),(19,4744),(2,4745),(2,4747),(2,4748),(2,4750),(3,4751),(4,4752),(2,4753),(2,4754),(0,4755),(1,4757),(11,4758),(2,4761),(11,4762),(12,4764),(1,4766),(2,4767),(1,4768),(1,4769),(13,4770),(0,4771),(3,4772),(1,4773),(2,4774),(10,4775),(0,4778),(12,4779),(6,4782),(2,4783),(5,4785),(2,4787),(20,4789),(1,4790),(2,4791),(7,4792),(14,4795),(1,4797),(0,4798),(1,4799),(1,4800),(9,4801),(26,4803),(1,4812),(3,4813),(6,4814),(6,4815),(6,4816),(7,4817),(12,4820),(4,4824),(2,4825),(19,4826),(5,4829),(2,4830),(2,4831),(1,4832),(0,4833),(16,4834),(0,4836),(1,4837),(6,4838),(6,4839),(17,4841),(0,4851),(6,4851),(2,4852),(2,4853),(1,4855),(8,4856),(2,4858),(9,4860),(1,4862),(2,4863),(3,4864),(6,4865),(1,4866),(0,4867),(21,4867),(2,4873),(17,4875),(2,4878),(2,4879),(3,4880),(1,4882),(3,4883),(11,4884),(2,4886),(8,4887),(2,4890),(7,4891),(2,4893),(13,4894),(0,4897),(0,4897),(1,4898),(17,4899),(6,4901),(5,4903),(1,4904),(6,4905),(11,4906),(4,4907),(7,4909),(19,4913),(8,4917),(14,4922),(5,4924),(1,4925),(14,4926),(2,4932),(2,4933),(17,4934),(9,4936),(6,4937),(25,4940),(4,4946),(2,4948),(0,4949),(8,4950),(4,4952),(15,4953),(35,4955),(3,4962),(0,4964),(2,4965),(10,4965),(22,4968),(1,4971),(15,4972),(2,4978),(37,4979),(14,4986),(3,4992),(28,4993),(8,5001),(18,5003),(1,5005),(22,5005),(22,5013),(9,5018),(57,5021),(18,5035),(11,5040),(26,5047),(57,5056),(0,5069)]
def C2044 := absTableU 2 16468 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1223025606764000000 284818000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p97.wheel.CapTable C2044 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16468 qs2044 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(51,4272),(2,4284),(31,4286),(6,4296),(13,4299),(20,4301),(2,4307),(11,4308),(24,4311),(14,4316),(1,4319),(12,4320),(26,4325),(1,4332),(20,4334),(12,4340),(1,4342),(17,4343),(3,4345),(10,4347),(11,4349),(3,4352),(4,4354),(0,4356),(19,4357),(6,4360),(4,4363),(0,4365),(13,4366),(0,4368),(6,4369),(3,4372),(3,4374),(14,4376),(9,4377),(6,4380),(0,4381),(7,4382),(8,4384),(5,4386),(5,4388),(1,4389),(6,4390),(3,4392),(6,4393),(2,4395),(3,4396),(7,4397),(16,4400),(1,4403),(3,4404),(3,4405),(6,4406),(12,4408),(2,4411),(4,4412),(2,4413),(1,4414),(3,4415),(3,4417),(13,4418),(0,4421),(6,4422),(3,4423),(3,4425),(1,4426),(2,4427),(5,4428),(10,4429),(1,4430),(14,4431),(5,4433),(2,4434),(1,4435),(13,4436),(4,4437),(2,4438),(2,4440),(1,4441),(1,4443),(2,4444),(1,4445),(14,4446),(10,4449),(3,4450),(7,4451),(5,4452),(2,4454),(6,4455),(20,4456),(7,4459),(2,4462),(9,4463),(7,4467),(0,4469),(1,4470),(4,4471),(5,4473),(6,4475),(5,4477),(3,4480),(19,4482),(11,4483),(2,4486),(0,4488),(13,4489),(2,4491),(3,4492),(4,4494),(5,4495),(4,4496),(6,4497),(0,4501),(1,4502),(2,4504),(0,4505),(3,4506),(36,4507),(1,4510),(1,4511),(1,4512),(2,4513),(4,4514),(1,4515),(8,4516),(1,4518),(32,4519),(4,4523),(9,4524),(4,4527),(1,4528),(5,4529),(4,4532),(0,4534),(7,4535),(0,4536),(2,4537),(4,4538),(3,4539),(11,4540),(20,4542),(1,4548),(4,4549),(21,4550),(2,4553),(5,4554),(8,4555),(2,4559),(7,4560),(1,4562),(5,4563),(1,4564),(9,4566),(10,4568),(5,4569),(6,4571),(7,4573),(3,4575),(12,4578),(9,4581),(0,4585),(13,4586),(2,4589),(6,4590),(2,4591),(6,4592),(4,4594),(22,4596),(13,4601),(0,4604),(9,4604),(10,4606),(10,4610),(8,4614),(2,4617),(7,4619),(19,4621),(2,4624),(3,4625),(24,4626),(5,4633),(18,4633),(23,4637),(0,4645),(0,4646),(1,4648),(13,4649),(14,4650),(9,4655),(4,4658),(8,4661),(8,4664),(17,4665),(4,4666),(20,4669),(16,4672),(17,4676),(4,4682),(2,4684),(9,4686),(13,4688),(35,4693),(3,4702),(26,4703),(17,4707),(7,4710),(24,4712),(28,4717),(4,4724),(31,4726),(16,4733),(53,4740),(0,4753)]
def C2046 := absTableU 2 15384 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1219564673330000000 284178000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15384 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux201WheelTails.admiss Aux201WheelTails.degree 202 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux201LightWAt1888t2302Part9
end
end

-- SmoothPrices.MiddleAux.R201.Physical540
section
namespace ClosedCusp.Aux201Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part4.paid1964
  · exact Aux201LightWAt1888t2302Part4.paid1966
  · exact Aux201LightWAt1888t2302Part5.paid1968
  · exact Aux201LightWAt1888t2302Part5.paid1970
  · exact Aux201LightWAt1888t2302Part5.paid1972
  · exact Aux201LightWAt1888t2302Part5.paid1974
  · exact Aux201LightWAt1888t2302Part5.paid1976
  · exact Aux201LightWAt1888t2302Part5.paid1978
  · exact Aux201LightWAt1888t2302Part5.paid1980
  · exact Aux201LightWAt1888t2302Part5.paid1982
  · exact Aux201LightWAt1888t2302Part6.paid1984
  · exact Aux201LightWAt1888t2302Part6.paid1986
  · exact Aux201LightWAt1888t2302Part6.paid1988
  · exact Aux201LightWAt1888t2302Part6.paid1990
  · exact Aux201LightWAt1888t2302Part6.paid1992
  · exact Aux201LightWAt1888t2302Part6.paid1994
  · exact Aux201LightWAt1888t2302Part6.paid1996
  · exact Aux201LightWAt1888t2302Part6.paid1998
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part7.paid2000
  · exact Aux201LightWAt1888t2302Part7.paid2002
  · exact Aux201LightWAt1888t2302Part7.paid2004
  · exact Aux201LightWAt1888t2302Part7.paid2006
  · exact Aux201LightWAt1888t2302Part7.paid2008
  · exact Aux201LightWAt1888t2302Part7.paid2010
  · exact Aux201LightWAt1888t2302Part7.paid2012
  · exact Aux201LightWAt1888t2302Part7.paid2014
  · exact Aux201LightWAt1888t2302Part8.paid2016
  · exact Aux201LightWAt1888t2302Part8.paid2018
  · exact Aux201LightWAt1888t2302Part8.paid2020
  · exact Aux201LightWAt1888t2302Part8.paid2022
  · exact Aux201LightWAt1888t2302Part8.paid2024
  · exact Aux201LightWAt1888t2302Part8.paid2026
  · exact Aux201LightWAt1888t2302Part8.paid2028
  · exact Aux201LightWAt1888t2302Part8.paid2030
  · exact Aux201LightWAt1888t2302Part9.paid2032
  · exact Aux201LightWAt1888t2302Part9.paid2034
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part9.paid2036
  · exact Aux201LightWAt1888t2302Part9.paid2038
  · exact Aux201LightWAt1888t2302Part9.paid2040
  · exact Aux201LightWAt1888t2302Part9.paid2042
  · exact Aux201LightWAt1888t2302Part9.paid2044
  · exact Aux201LightWAt1888t2302Part9.paid2046
  · exact Aux201LightWAt1888t2302Part10.paid2048
  · exact Aux201LightWAt1888t2302Part10.paid2050
  · exact Aux201LightWAt1888t2302Part10.paid2052
  · exact Aux201LightWAt1888t2302Part10.paid2054
  · exact Aux201LightWAt1888t2302Part10.paid2056
  · exact Aux201LightWAt1888t2302Part10.paid2058
  · exact Aux201LightWAt1888t2302Part10.paid2060
  · exact Aux201LightWAt1888t2302Part10.paid2062
  · exact Aux201LightWAt1888t2302Part11.paid2064
  · exact Aux201LightWAt1888t2302Part11.paid2066
  · exact Aux201LightWAt1888t2302Part11.paid2068
  · exact Aux201LightWAt1888t2302Part11.paid2070
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part11.paid2072
  · exact Aux201LightWAt1888t2302Part11.paid2074
  · exact Aux201LightWAt1888t2302Part11.paid2076
  · exact Aux201LightWAt1888t2302Part11.paid2078
  · exact Aux201LightWAt1888t2302Part12.paid2080
  · exact Aux201LightWAt1888t2302Part12.paid2082
  · exact Aux201LightWAt1888t2302Part12.paid2084
  · exact Aux201LightWAt1888t2302Part12.paid2086
  · exact Aux201LightWAt1888t2302Part12.paid2088
  · exact Aux201LightWAt1888t2302Part12.paid2090
  · exact Aux201LightWAt1888t2302Part12.paid2092
  · exact Aux201LightWAt1888t2302Part12.paid2094
  · exact Aux201LightWAt1888t2302Part13.paid2096
  · exact Aux201LightWAt1888t2302Part13.paid2098
  · exact Aux201LightWAt1888t2302Part13.paid2100
  · exact Aux201LightWAt1888t2302Part13.paid2102
  · exact Aux201LightWAt1888t2302Part13.paid2104
  · exact Aux201LightWAt1888t2302Part13.paid2106
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 630) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part13.paid2108
  · exact Aux201LightWAt1888t2302Part13.paid2110
  · exact Aux201LightWAt1888t2302Part14.paid2112
  · exact Aux201LightWAt1888t2302Part14.paid2114
  · exact Aux201LightWAt1888t2302Part14.paid2116
  · exact Aux201LightWAt1888t2302Part14.paid2118
  · exact Aux201LightWAt1888t2302Part14.paid2120
  · exact Aux201LightWAt1888t2302Part14.paid2122
  · exact Aux201LightWAt1888t2302Part14.paid2124
  · exact Aux201LightWAt1888t2302Part14.paid2126
  · exact Aux201LightWAt1888t2302Part15.paid2128
  · exact Aux201LightWAt1888t2302Part15.paid2130
  · exact Aux201LightWAt1888t2302Part15.paid2132
  · exact Aux201LightWAt1888t2302Part15.paid2134
  · exact Aux201LightWAt1888t2302Part15.paid2136
  · exact Aux201LightWAt1888t2302Part15.paid2138
  · exact Aux201LightWAt1888t2302Part15.paid2140
  · exact Aux201LightWAt1888t2302Part15.paid2142
theorem block630 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 630 ≤ i) (hi : i < 648) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part16.paid2144
  · exact Aux201LightWAt1888t2302Part16.paid2146
  · exact Aux201LightWAt1888t2302Part16.paid2148
  · exact Aux201LightWAt1888t2302Part16.paid2150
  · exact Aux201LightWAt1888t2302Part16.paid2152
  · exact Aux201LightWAt1888t2302Part16.paid2154
  · exact Aux201LightWAt1888t2302Part16.paid2156
  · exact Aux201LightWAt1888t2302Part16.paid2158
  · exact Aux201LightWAt1888t2302Part17.paid2160
  · exact Aux201LightWAt1888t2302Part17.paid2162
  · exact Aux201LightWAt1888t2302Part17.paid2164
  · exact Aux201LightWAt1888t2302Part17.paid2166
  · exact Aux201LightWAt1888t2302Part17.paid2168
  · exact Aux201LightWAt1888t2302Part17.paid2170
  · exact Aux201LightWAt1888t2302Part17.paid2172
  · exact Aux201LightWAt1888t2302Part17.paid2174
  · exact Aux201LightWAt1888t2302Part18.paid2176
  · exact Aux201LightWAt1888t2302Part18.paid2178
theorem block648 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 648 ≤ i) (hi : i < 666) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part18.paid2180
  · exact Aux201LightWAt1888t2302Part18.paid2182
  · exact Aux201LightWAt1888t2302Part18.paid2184
  · exact Aux201LightWAt1888t2302Part18.paid2186
  · exact Aux201LightWAt1888t2302Part18.paid2188
  · exact Aux201LightWAt1888t2302Part18.paid2190
  · exact Aux201LightWAt1888t2302Part19.paid2192
  · exact Aux201LightWAt1888t2302Part19.paid2194
  · exact Aux201LightWAt1888t2302Part19.paid2196
  · exact Aux201LightWAt1888t2302Part19.paid2198
  · exact Aux201LightWAt1888t2302Part19.paid2200
  · exact Aux201LightWAt1888t2302Part19.paid2202
  · exact Aux201LightWAt1888t2302Part19.paid2204
  · exact Aux201LightWAt1888t2302Part19.paid2206
  · exact Aux201LightWAt1888t2302Part20.paid2208
  · exact Aux201LightWAt1888t2302Part20.paid2210
  · exact Aux201LightWAt1888t2302Part20.paid2212
  · exact Aux201LightWAt1888t2302Part20.paid2214
theorem block666 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 666 ≤ i) (hi : i < 684) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part20.paid2216
  · exact Aux201LightWAt1888t2302Part20.paid2218
  · exact Aux201LightWAt1888t2302Part20.paid2220
  · exact Aux201LightWAt1888t2302Part20.paid2222
  · exact Aux201LightWAt1888t2302Part21.paid2224
  · exact Aux201LightWAt1888t2302Part21.paid2226
  · exact Aux201LightWAt1888t2302Part21.paid2228
  · exact Aux201LightWAt1888t2302Part21.paid2230
  · exact Aux201LightWAt1888t2302Part21.paid2232
  · exact Aux201LightWAt1888t2302Part21.paid2234
  · exact Aux201LightWAt1888t2302Part21.paid2236
  · exact Aux201LightWAt1888t2302Part21.paid2238
  · exact Aux201LightWAt1888t2302Part22.paid2240
  · exact Aux201LightWAt1888t2302Part22.paid2242
  · exact Aux201LightWAt1888t2302Part22.paid2244
  · exact Aux201LightWAt1888t2302Part22.paid2246
  · exact Aux201LightWAt1888t2302Part22.paid2248
  · exact Aux201LightWAt1888t2302Part22.paid2250
theorem block684 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 684 ≤ i) (hi : i < 702) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part22.paid2252
  · exact Aux201LightWAt1888t2302Part22.paid2254
  · exact Aux201LightWAt1888t2302Part23.paid2256
  · exact Aux201LightWAt1888t2302Part23.paid2258
  · exact Aux201LightWAt1888t2302Part23.paid2260
  · exact Aux201LightWAt1888t2302Part23.paid2262
  · exact Aux201LightWAt1888t2302Part23.paid2264
  · exact Aux201LightWAt1888t2302Part23.paid2266
  · exact Aux201LightWAt1888t2302Part23.paid2268
  · exact Aux201LightWAt1888t2302Part23.paid2270
  · exact Aux201LightWAt1888t2302Part24.paid2272
  · exact Aux201LightWAt1888t2302Part24.paid2274
  · exact Aux201LightWAt1888t2302Part24.paid2276
  · exact Aux201LightWAt1888t2302Part24.paid2278
  · exact Aux201LightWAt1888t2302Part24.paid2280
  · exact Aux201LightWAt1888t2302Part24.paid2282
  · exact Aux201LightWAt1888t2302Part24.paid2284
  · exact Aux201LightWAt1888t2302Part24.paid2286
theorem block702 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 702 ≤ i) (hi : i < 710) :
    PrimeHeightJob Aux201.row Aux201.job (Aux201.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux201LightWAt1888t2302Part25.paid2288
  · exact Aux201LightWAt1888t2302Part25.paid2290
  · exact Aux201LightWAt1888t2302Part25.paid2292
  · exact Aux201LightWAt1888t2302Part25.paid2294
  · exact Aux201LightWAt1888t2302Part25.paid2296
  · exact Aux201LightWAt1888t2302Part25.paid2298
  · exact Aux201LightWAt1888t2302Part25.paid2300
  · exact Aux201LightWAt1888t2302Part25.paid2302
end ClosedCusp.Aux201Funding
end

-- SmoothPrices.MiddleAux.R201.Complete
section
namespace ClosedCusp.Aux201Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux201
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=710 := by decide +kernel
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
  Aux201.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding23.credit pe) (by decide +kernel) NativeFunding23.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (204:ℚ) at ht
  have e : 204=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux201Funding
namespace ClosedCusp.Aux201Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 201 202 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux201Funding
end
