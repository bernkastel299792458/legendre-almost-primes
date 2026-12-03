import S8.MiddleRows.R202.B00
import S8.MiddleRows.R202.B02
import S8.MiddleRows.R202.B04
import S8.MiddleRows.R202.B06
import S8.MiddleRows.R202.B07
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R202.Wheel01
section
section
namespace ClosedCusp.Aux202LightWAt1888t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At202To203Span3 Aux202WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1984
def C1984 : List (ℕ×ℕ) := [(268234,32245),(270748,32415),(272563,32719),(275303,32938),(278772,33269),(281271,33688),(284494,33990),(288287,34380),(292642,34838),(297367,35364),(302338,35935),(303518,36136)]
def step1984 := priorityStep (7907966666666666666666677/9360000000000000000000000) (84416446666666666666666777/99840000000000000000000000) 1324771297184000000 300462000000 767944047000000
theorem paid1984 : PrimeHeightJob row job step1984 := by
  have caps : p1259.wheel.CapTable C1984 := SumWheel293.capDivisor _ (by decide +kernel) C1984 [(132,409),(79,410),(127,410),(93,411),(25,412),(128,412),(111,413),(76,414),(60,415),(64,416),(80,417),(113,417)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1984 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1986
def C1986 : List (ℕ×ℕ) := [(250561,30247),(253122,30408),(254624,30718),(257471,30901),(259562,31246),(262328,31500),(265736,31836),(268285,32249),(271493,32559),(275364,32948),(279642,33418),(283419,33815)]
def step1986 := priorityStep (84416446666666666666666777/99840000000000000000000000) (126721873333333333333333499/149760000000000000000000000) 1322083748827000000 299770000000 767354762000000
theorem paid1986 : PrimeHeightJob row job step1986 := by
  have caps : p1259.wheel.CapTable C1986 := SumWheel293.capDivisor _ (by decide +kernel) C1986 [(112,405),(16,406),(112,406),(47,407),(123,407),(95,408),(50,409),(133,409),(112,410),(96,411),(92,412),(51,413)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1986 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1988
def C1988 : List (ℕ×ℕ) := [(234686,28382),(236073,28610),(238226,28779),(239807,29041),(242180,29234),(245266,29524),(247532,29900),(250373,30176),(253770,30522),(257670,30936),(261803,31412),(264651,31761)]
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1319711676081000000 299081000000 766766380000000
theorem paid1988 : PrimeHeightJob row job step1988 := by
  have caps : p1259.wheel.CapTable C1988 := SumWheel293.capDivisor _ (by decide +kernel) C1988 [(94,401),(124,401),(77,402),(121,402),(90,403),(29,404),(124,404),(107,405),(74,406),(59,407),(62,408),(409,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1990
def qs1990 : List (ℕ×ℕ) := [(1770,27204),(1949,27994),(2105,28875),(0,29836)]
def C1990 := absTableU 4 55955 qs1990
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1345785899260000000 298394000000 766178899000000
theorem paid1990 : PrimeHeightJob row job step1990 := by
  have caps : p1259.wheel.CapTable C1990 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 55955 qs1990 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1992
def qs1992 : List (ℕ×ℕ) := [(1646,25529),(1803,26280),(1955,27112),(0,27976)]
def C1992 := absTableU 4 52284 qs1992
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1343318999728000000 297709000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1259.wheel.CapTable C1992 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 52284 qs1992 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
def qs1994 : List (ℕ×ℕ) := [(1537,23957),(1672,24654),(1851,25415),(0,26253)]
def C1994 := absTableU 4 48807 qs1994
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1341106732992000000 297026000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1259.wheel.CapTable C1994 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 48807 qs1994 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
def qs1996 : List (ℕ×ℕ) := [(1424,22473),(1556,23128),(1725,23850),(0,24635)]
def C1996 := absTableU 4 45595 qs1996
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1338085361648000000 296345000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1259.wheel.CapTable C1996 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 45595 qs1996 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
def qs1998 : List (ℕ×ℕ) := [(1349,21102),(1494,21731),(1501,22416),(0,23101)]
def C1998 := absTableU 4 42625 qs1998
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1336306110809000000 295666000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1259.wheel.CapTable C1998 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 42625 qs1998 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux202LightWAt1888t2302Part6
end
section
namespace ClosedCusp.Aux202LightWAt1888t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At202To203Span3 Aux202WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2000
def qs2000 : List (ℕ×ℕ) := [(1255,19797),(1391,20370),(1417,21018),(0,21681)]
def C2000 := absTableU 4 39795 qs2000
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1333173178868000000 294989000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1259.wheel.CapTable C2000 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 39795 qs2000 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
def qs2002 : List (ℕ×ℕ) := [(1190,18592),(1328,19153),(1221,19766),(0,20320)]
def C2002 := absTableU 4 37215 qs2002
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1331542763361000000 294314000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1259.wheel.CapTable C2002 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 37215 qs2002 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2004
def qs2004 : List (ℕ×ℕ) := [(1109,17436),(1217,17944),(1189,18517),(0,19081)]
def C2004 := absTableU 4 34727 qs2004
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1328117133855000000 293642000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1259.wheel.CapTable C2004 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 34727 qs2004 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
def qs2006 : List (ℕ×ℕ) := [(1055,16369),(1155,16855),(1054,17401),(0,17884)]
def C2006 := absTableU 4 32445 qs2006
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1325903748326000000 292971000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1259.wheel.CapTable C2006 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 32445 qs2006 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2008
def qs2008 : List (ℕ×ℕ) := [(971,15366),(1057,15826),(1000,16321),(0,16789)]
def C2008 := absTableU 4 30316 qs2008
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1323552575234000000 292303000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1259.wheel.CapTable C2008 := QuotientTable.certify_fast p1259 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1259 30316 qs2008 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
def qs2010 : List (ℕ×ℕ) := [(1832,14359),(1937,14794),(1851,15253),(0,15685)]
def C2010 := absTableU 2 56655 qs2010
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1315000670721000000 291636000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1259.wheel.CapTable C2010 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 56655 qs2010 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
def qs2012 : List (ℕ×ℕ) := [(1709,13471),(1902,13883),(1632,14328),(0,14714)]
def C2012 := absTableU 2 52908 qs2012
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1312442384565000000 290972000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1259.wheel.CapTable C2012 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 52908 qs2012 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
def qs2014 : List (ℕ×ℕ) := [(1658,12649),(1818,13035),(1381,13472),(0,13798)]
def C2014 := absTableU 2 49443 qs2014
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1309633312509000000 290309000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1259.wheel.CapTable C2014 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 49443 qs2014 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux202LightWAt1888t2302Part7
end
section
namespace ClosedCusp.Aux202LightWAt1888t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At202To203Span3 Aux202WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2016
def qs2016 : List (ℕ×ℕ) := [(1512,11873),(1700,12242),(1288,12642),(0,12940)]
def C2016 := absTableU 2 46204 qs2016
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1307210059101000000 289649000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1259.wheel.CapTable C2016 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 46204 qs2016 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
def qs2018 : List (ℕ×ℕ) := [(1409,11140),(1600,11478),(1217,11855),(0,12152)]
def C2018 := absTableU 2 43120 qs2018
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1304226597461000000 288990000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1259.wheel.CapTable C2018 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 43120 qs2018 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
def qs2020 : List (ℕ×ℕ) := [(1329,10458),(1465,10787),(1091,11142),(0,11401)]
def C2020 := absTableU 2 40326 qs2020
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1301258799392000000 288334000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1259.wheel.CapTable C2020 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 40326 qs2020 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
def qs2022 : List (ℕ×ℕ) := [(1267,9818),(1405,10123),(949,10462),(0,10697)]
def C2022 := absTableU 2 37662 qs2022
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1298552650080000000 287679000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1259.wheel.CapTable C2022 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 37662 qs2022 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
def qs2024 : List (ℕ×ℕ) := [(1172,9217),(1316,9499),(898,9816),(0,10041)]
def C2024 := absTableU 2 35163 qs2024
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1295836066317000000 287027000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1259.wheel.CapTable C2024 := QuotientTable.certify_fast p1259 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1259 35163 qs2024 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1259 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1259.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
def qs2026 : List (ℕ×ℕ) := [(1094,8651),(1201,8922),(833,9219),(0,9422)]
def C2026 := absTableU 2 32868 qs2026
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1292584282549000000 286376000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p113.wheel.CapTable C2026 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32868 qs2026 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
def qs2028 : List (ℕ×ℕ) := [(1021,8117),(1119,8368),(776,8648),(0,8838)]
def C2028 := absTableU 2 30696 qs2028
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1288979558289000000 285728000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p113.wheel.CapTable C2028 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30696 qs2028 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
def qs2030 : List (ℕ×ℕ) := [(63,7422),(43,7438),(48,7444),(33,7455),(7,7464),(46,7466),(32,7479),(9,7486),(69,7488),(4,7503),(1,7507),(8,7508),(2,7510),(64,7511),(4,7528),(1,7529),(12,7530),(7,7533),(56,7535),(3,7548),(20,7549),(7,7553),(22,7556),(22,7561),(0,7568),(17,7569),(18,7573),(8,7578),(20,7580),(3,7588),(3,7590),(4,7591),(22,7593),(4,7598),(18,7601),(2,7605),(0,7606),(21,7607),(1,7609),(25,7610),(23,7617),(0,7619),(4,7621),(3,7622),(1,7623),(18,7624),(2,7630),(2,7631),(8,7632),(3,7636),(4,7637),(16,7640),(5,7645),(6,7646),(7,7647),(4,7648),(12,7649),(12,7652),(1,7654),(6,7655),(5,7658),(6,7660),(1,7662),(46,7663),(0,7666),(1,7667),(2,7669),(11,7670),(2,7673),(3,7674),(12,7675),(1,7677),(5,7678),(1,7681),(5,7682),(10,7683),(6,7685),(12,7688),(1,7692),(2,7693),(17,7694),(4,7697),(12,7698),(2,7700),(5,7701),(0,7703),(10,7704),(8,7707),(3,7708),(4,7709),(16,7712),(5,7715),(3,7717),(8,7719),(13,7721),(9,7722),(9,7724),(2,7726),(10,7727),(3,7730),(4,7732),(0,7734),(28,7735),(5,7736),(3,7738),(16,7739),(3,7746),(5,7747),(7,7750),(2,7751),(5,7752),(19,7755),(9,7761),(0,7762),(22,7763),(11,7765),(0,7767),(13,7768),(6,7769),(7,7772),(2,7777),(5,7779),(20,7781),(6,7786),(1,7788),(6,7789),(13,7791),(0,7794),(15,7795),(13,7797),(29,7800),(7,7805),(0,7807),(4,7808),(0,7809),(1,7810),(3,7811),(1,7812),(9,7813),(7,7819),(30,7822),(1,7827),(6,7828),(5,7829),(1,7830),(33,7831),(4,7836),(9,7837),(10,7840),(1,7841),(2,7842),(3,7843),(23,7845),(1,7850),(7,7851),(31,7852),(2,7859),(14,7862),(3,7863),(5,7865),(10,7866),(3,7869),(11,7871),(7,7875),(1,7877),(6,7878),(11,7879),(2,7882),(32,7883),(23,7890),(2,7897),(0,7898),(1,7899),(4,7900),(12,7901),(12,7904),(3,7905),(3,7906),(22,7908),(4,7916),(7,7916),(21,7918),(1,7924),(2,7925),(20,7926),(6,7928),(2,7930),(27,7931),(13,7936),(4,7938),(13,7939),(5,7942),(1,7944),(27,7945),(9,7948),(16,7954),(2,7958),(0,7959),(30,7960),(1,7966),(23,7967),(24,7975),(13,7982),(2,7985),(11,7987),(19,7990),(4,7995),(14,7997),(24,7999),(2,8007),(6,8009),(0,8012),(11,8013),(26,8016),(16,8019),(18,8024),(16,8029),(12,8030),(6,8034),(21,8037),(20,8040),(17,8048),(3,8053),(35,8055),(50,8060),(6,8070),(3,8073),(11,8076),(19,8078),(6,8083),(26,8084),(3,8089),(61,8091),(7,8113),(3,8116),(5,8116),(17,8119),(17,8121),(50,8125),(4,8139),(3,8142),(18,8142),(59,8149),(4,8156),(13,8157),(101,8161),(16,8182),(62,8184),(15,8197),(5,8202),(102,8204),(18,8232),(56,8237),(27,8251),(102,8261),(0,8287)]
private def wheel2030At0Qs : List (ℕ×ℕ) := [(63,7422),(43,7438),(48,7444),(33,7455),(7,7464),(46,7466),(32,7479),(9,7486),(69,7488),(4,7503),(1,7507),(8,7508),(2,7510),(64,7511),(4,7528),(1,7529)]
private def wheel2030At0Caps := absTableU 2 27867 wheel2030At0Qs
private theorem wheel2030At0 : p109.wheel.CapTable wheel2030At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27867 wheel2030At0Qs (by decide +kernel)
private def wheel2030At16Qs : List (ℕ×ℕ) := [(12,7530),(7,7533),(56,7535),(3,7548),(20,7549),(7,7553),(22,7556),(22,7561),(0,7568),(17,7569),(18,7573),(8,7578),(20,7580),(3,7588),(3,7590),(4,7591)]
private def wheel2030At16Caps := absTableU 2 28317 wheel2030At16Qs
private theorem wheel2030At16 : p109.wheel.CapTable wheel2030At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28317 wheel2030At16Qs (by decide +kernel)
private def wheel2030At32Qs : List (ℕ×ℕ) := [(22,7593),(4,7598),(18,7601),(2,7605),(0,7606),(21,7607),(1,7609),(25,7610),(23,7617),(0,7619),(4,7621),(3,7622),(1,7623),(18,7624),(2,7630),(2,7631)]
private def wheel2030At32Caps := absTableU 2 28555 wheel2030At32Qs
private theorem wheel2030At32 : p109.wheel.CapTable wheel2030At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28555 wheel2030At32Qs (by decide +kernel)
private def wheel2030At48Qs : List (ℕ×ℕ) := [(8,7632),(3,7636),(4,7637),(16,7640),(5,7645),(6,7646),(7,7647),(4,7648),(12,7649),(12,7652),(1,7654),(6,7655),(5,7658),(6,7660),(1,7662),(46,7663)]
private def wheel2030At48Caps := absTableU 2 28717 wheel2030At48Qs
private theorem wheel2030At48 : p109.wheel.CapTable wheel2030At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28717 wheel2030At48Qs (by decide +kernel)
private def wheel2030At64Qs : List (ℕ×ℕ) := [(0,7666),(1,7667),(2,7669),(11,7670),(2,7673),(3,7674),(12,7675),(1,7677),(5,7678),(1,7681),(5,7682),(10,7683),(6,7685),(12,7688),(1,7692),(2,7693)]
private def wheel2030At64Caps := absTableU 2 28875 wheel2030At64Qs
private theorem wheel2030At64 : p109.wheel.CapTable wheel2030At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28875 wheel2030At64Qs (by decide +kernel)
private def wheel2030At80Qs : List (ℕ×ℕ) := [(17,7694),(4,7697),(12,7698),(2,7700),(5,7701),(0,7703),(10,7704),(8,7707),(3,7708),(4,7709),(16,7712),(5,7715),(3,7717),(8,7719),(13,7721),(9,7722)]
private def wheel2030At80Caps := absTableU 2 28965 wheel2030At80Qs
private theorem wheel2030At80 : p109.wheel.CapTable wheel2030At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28965 wheel2030At80Qs (by decide +kernel)
private def wheel2030At96Qs : List (ℕ×ℕ) := [(9,7724),(2,7726),(10,7727),(3,7730),(4,7732),(0,7734),(28,7735),(5,7736),(3,7738),(16,7739),(3,7746),(5,7747),(7,7750),(2,7751),(5,7752),(19,7755)]
private def wheel2030At96Caps := absTableU 2 29100 wheel2030At96Qs
private theorem wheel2030At96 : p109.wheel.CapTable wheel2030At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29100 wheel2030At96Qs (by decide +kernel)
private def wheel2030At112Qs : List (ℕ×ℕ) := [(9,7761),(0,7762),(22,7763),(11,7765),(0,7767),(13,7768),(6,7769),(7,7772),(2,7777),(5,7779),(20,7781),(6,7786),(1,7788),(6,7789),(13,7791),(0,7794)]
private def wheel2030At112Caps := absTableU 2 29237 wheel2030At112Qs
private theorem wheel2030At112 : p109.wheel.CapTable wheel2030At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29237 wheel2030At112Qs (by decide +kernel)
private def wheel2030At128Qs : List (ℕ×ℕ) := [(15,7795),(13,7797),(29,7800),(7,7805),(0,7807),(4,7808),(0,7809),(1,7810),(3,7811),(1,7812),(9,7813),(7,7819),(30,7822),(1,7827),(6,7828),(5,7829)]
private def wheel2030At128Caps := absTableU 2 29374 wheel2030At128Qs
private theorem wheel2030At128 : p109.wheel.CapTable wheel2030At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29374 wheel2030At128Qs (by decide +kernel)
private def wheel2030At144Qs : List (ℕ×ℕ) := [(1,7830),(33,7831),(4,7836),(9,7837),(10,7840),(1,7841),(2,7842),(3,7843),(23,7845),(1,7850),(7,7851),(31,7852),(2,7859),(14,7862),(3,7863),(5,7865)]
private def wheel2030At144Caps := absTableU 2 29521 wheel2030At144Qs
private theorem wheel2030At144 : p109.wheel.CapTable wheel2030At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29521 wheel2030At144Qs (by decide +kernel)
private def wheel2030At160Qs : List (ℕ×ℕ) := [(10,7866),(3,7869),(11,7871),(7,7875),(1,7877),(6,7878),(11,7879),(2,7882),(32,7883),(23,7890),(2,7897),(0,7898),(1,7899),(4,7900),(12,7901),(12,7904)]
private def wheel2030At160Caps := absTableU 2 29686 wheel2030At160Qs
private theorem wheel2030At160 : p109.wheel.CapTable wheel2030At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29686 wheel2030At160Qs (by decide +kernel)
private def wheel2030At176Qs : List (ℕ×ℕ) := [(3,7905),(3,7906),(22,7908),(4,7916),(7,7916),(21,7918),(1,7924),(2,7925),(20,7926),(6,7928),(2,7930),(27,7931),(13,7936),(4,7938),(13,7939),(5,7942)]
private def wheel2030At176Caps := absTableU 2 29839 wheel2030At176Qs
private theorem wheel2030At176 : p109.wheel.CapTable wheel2030At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29839 wheel2030At176Qs (by decide +kernel)
private def wheel2030At192Qs : List (ℕ×ℕ) := [(1,7944),(27,7945),(9,7948),(16,7954),(2,7958),(0,7959),(30,7960),(1,7966),(23,7967),(24,7975),(13,7982),(2,7985),(11,7987),(19,7990),(4,7995),(14,7997)]
private def wheel2030At192Caps := absTableU 2 30008 wheel2030At192Qs
private theorem wheel2030At192 : p109.wheel.CapTable wheel2030At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30008 wheel2030At192Qs (by decide +kernel)
private def wheel2030At208Qs : List (ℕ×ℕ) := [(24,7999),(2,8007),(6,8009),(0,8012),(11,8013),(26,8016),(16,8019),(18,8024),(16,8029),(12,8030),(6,8034),(21,8037),(20,8040),(17,8048),(3,8053),(35,8055)]
private def wheel2030At208Caps := absTableU 2 30220 wheel2030At208Qs
private theorem wheel2030At208 : p109.wheel.CapTable wheel2030At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30220 wheel2030At208Qs (by decide +kernel)
private def wheel2030At224Qs : List (ℕ×ℕ) := [(50,8060),(6,8070),(3,8073),(11,8076),(19,8078),(6,8083),(26,8084),(3,8089),(61,8091),(7,8113),(3,8116),(5,8116),(17,8119),(17,8121),(50,8125),(4,8139)]
private def wheel2030At224Caps := absTableU 2 30469 wheel2030At224Qs
private theorem wheel2030At224 : p109.wheel.CapTable wheel2030At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30469 wheel2030At224Qs (by decide +kernel)
private def wheel2030At240Qs : List (ℕ×ℕ) := [(3,8142),(18,8142),(59,8149),(4,8156),(13,8157),(101,8161),(16,8182),(62,8184),(15,8197),(5,8202),(102,8204),(18,8232),(56,8237),(27,8251),(102,8261),(0,8287)]
private def wheel2030At240Caps := absTableU 2 30773 wheel2030At240Qs
private theorem wheel2030At240 : p109.wheel.CapTable wheel2030At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30773 wheel2030At240Qs (by decide +kernel)
def C2030 : List (ℕ×ℕ) := [wheel2030At0Caps,wheel2030At16Caps,wheel2030At32Caps,wheel2030At48Caps,wheel2030At64Caps,wheel2030At80Caps,wheel2030At96Caps,wheel2030At112Caps,wheel2030At128Caps,wheel2030At144Caps,wheel2030At160Caps,wheel2030At176Caps,wheel2030At192Caps,wheel2030At208Caps,wheel2030At224Caps,wheel2030At240Caps].flatten
private theorem caps2030 : p109.wheel.CapTable C2030 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2030At240 item hit
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1246905812762000000 285081000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p109.wheel.CapTable C2030 := caps2030
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2030 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux202LightWAt1888t2302Part8
end
section
namespace ClosedCusp.Aux202LightWAt1888t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow23Curve13Over10At202To203Span3 Aux202WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2032
def qs2032 : List (ℕ×ℕ) := [(90,6973),(1,6993),(86,6994),(2,7014),(4,7016),(61,7019),(14,7035),(16,7038),(3,7041),(40,7044),(8,7055),(12,7056),(23,7061),(11,7067),(14,7071),(5,7075),(29,7077),(44,7083),(1,7091),(8,7093),(27,7095),(1,7097),(29,7098),(11,7107),(12,7112),(17,7115),(4,7119),(47,7121),(17,7134),(16,7138),(8,7140),(9,7142),(18,7147),(13,7153),(12,7157),(1,7160),(14,7161),(8,7166),(23,7168),(2,7175),(8,7176),(8,7177),(11,7179),(14,7182),(1,7185),(1,7186),(23,7188),(2,7193),(1,7194),(11,7195),(11,7197),(27,7202),(11,7203),(4,7208),(12,7212),(25,7216),(2,7219),(15,7220),(10,7225),(3,7229),(1,7230),(3,7231),(4,7232),(6,7233),(1,7234),(1,7235),(14,7237),(12,7242),(2,7246),(8,7247),(14,7248),(11,7249),(0,7251),(16,7252),(14,7255),(0,7256),(5,7257),(5,7259),(4,7260),(3,7261),(4,7262),(12,7263),(1,7267),(3,7268),(5,7270),(1,7273),(29,7274),(2,7278),(5,7279),(1,7280),(14,7281),(7,7283),(14,7286),(14,7289),(2,7292),(7,7294),(6,7295),(3,7297),(14,7299),(3,7301),(5,7302),(4,7303),(16,7305),(19,7310),(9,7314),(4,7319),(2,7320),(19,7323),(1,7326),(4,7328),(30,7329),(2,7333),(14,7335),(10,7340),(0,7343),(7,7344),(0,7347),(7,7348),(2,7350),(2,7351),(12,7352),(4,7356),(12,7359),(27,7361),(6,7364),(23,7365),(7,7368),(10,7372),(14,7373),(11,7375),(1,7376),(10,7377),(6,7381),(0,7383),(14,7384),(4,7389),(3,7390),(14,7391),(1,7394),(5,7396),(1,7399),(29,7400),(30,7405),(1,7412),(9,7413),(18,7415),(4,7420),(2,7422),(3,7423),(8,7425),(6,7428),(4,7429),(5,7431),(14,7432),(47,7434),(14,7442),(13,7445),(1,7447),(4,7448),(7,7450),(15,7451),(20,7455),(10,7461),(28,7463),(12,7470),(20,7474),(30,7481),(5,7487),(14,7488),(4,7492),(1,7495),(13,7496),(33,7497),(4,7503),(17,7507),(5,7513),(14,7515),(39,7519),(27,7528),(12,7535),(11,7539),(2,7542),(28,7542),(12,7548),(8,7551),(39,7552),(1,7563),(14,7564),(0,7568),(39,7569),(25,7579),(8,7587),(4,7591),(17,7593),(8,7595),(61,7600),(0,7613),(53,7613),(30,7626),(8,7637),(18,7643),(54,7646),(19,7658),(42,7664),(23,7667),(16,7675),(10,7679),(81,7683),(12,7703),(33,7708),(58,7715),(2,7729),(95,7730),(52,7755),(42,7764),(0,7776)]
private def wheel2032At0Qs : List (ℕ×ℕ) := [(90,6973),(1,6993),(86,6994),(2,7014),(4,7016),(61,7019),(14,7035),(16,7038),(3,7041),(40,7044),(8,7055),(12,7056),(23,7061),(11,7067),(14,7071),(5,7075)]
private def wheel2032At0Caps := absTableU 2 26055 wheel2032At0Qs
private theorem wheel2032At0 : p109.wheel.CapTable wheel2032At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26055 wheel2032At0Qs (by decide +kernel)
private def wheel2032At16Qs : List (ℕ×ℕ) := [(29,7077),(44,7083),(1,7091),(8,7093),(27,7095),(1,7097),(29,7098),(11,7107),(12,7112),(17,7115),(4,7119),(47,7121),(17,7134),(16,7138),(8,7140),(9,7142)]
private def wheel2032At16Caps := absTableU 2 26461 wheel2032At16Qs
private theorem wheel2032At16 : p109.wheel.CapTable wheel2032At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26461 wheel2032At16Qs (by decide +kernel)
private def wheel2032At32Qs : List (ℕ×ℕ) := [(18,7147),(13,7153),(12,7157),(1,7160),(14,7161),(8,7166),(23,7168),(2,7175),(8,7176),(8,7177),(11,7179),(14,7182),(1,7185),(1,7186),(23,7188),(2,7193)]
private def wheel2032At32Caps := absTableU 2 26757 wheel2032At32Qs
private theorem wheel2032At32 : p109.wheel.CapTable wheel2032At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26757 wheel2032At32Qs (by decide +kernel)
private def wheel2032At48Qs : List (ℕ×ℕ) := [(1,7194),(11,7195),(11,7197),(27,7202),(11,7203),(4,7208),(12,7212),(25,7216),(2,7219),(15,7220),(10,7225),(3,7229),(1,7230),(3,7231),(4,7232),(6,7233)]
private def wheel2032At48Caps := absTableU 2 26932 wheel2032At48Qs
private theorem wheel2032At48 : p109.wheel.CapTable wheel2032At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26932 wheel2032At48Qs (by decide +kernel)
private def wheel2032At64Qs : List (ℕ×ℕ) := [(1,7234),(1,7235),(14,7237),(12,7242),(2,7246),(8,7247),(14,7248),(11,7249),(0,7251),(16,7252),(14,7255),(0,7256),(5,7257),(5,7259),(4,7260),(3,7261)]
private def wheel2032At64Caps := absTableU 2 27094 wheel2032At64Qs
private theorem wheel2032At64 : p109.wheel.CapTable wheel2032At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27094 wheel2032At64Qs (by decide +kernel)
private def wheel2032At80Qs : List (ℕ×ℕ) := [(4,7262),(12,7263),(1,7267),(3,7268),(5,7270),(1,7273),(29,7274),(2,7278),(5,7279),(1,7280),(14,7281),(7,7283),(14,7286),(14,7289),(2,7292),(7,7294)]
private def wheel2032At80Caps := absTableU 2 27220 wheel2032At80Qs
private theorem wheel2032At80 : p109.wheel.CapTable wheel2032At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27220 wheel2032At80Qs (by decide +kernel)
private def wheel2032At96Qs : List (ℕ×ℕ) := [(6,7295),(3,7297),(14,7299),(3,7301),(5,7302),(4,7303),(16,7305),(19,7310),(9,7314),(4,7319),(2,7320),(19,7323),(1,7326),(4,7328),(30,7329),(2,7333)]
private def wheel2032At96Caps := absTableU 2 27357 wheel2032At96Qs
private theorem wheel2032At96 : p109.wheel.CapTable wheel2032At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27357 wheel2032At96Qs (by decide +kernel)
private def wheel2032At112Qs : List (ℕ×ℕ) := [(14,7335),(10,7340),(0,7343),(7,7344),(0,7347),(7,7348),(2,7350),(2,7351),(12,7352),(4,7356),(12,7359),(27,7361),(6,7364),(23,7365),(7,7368),(10,7372)]
private def wheel2032At112Caps := absTableU 2 27514 wheel2032At112Qs
private theorem wheel2032At112 : p109.wheel.CapTable wheel2032At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27514 wheel2032At112Qs (by decide +kernel)
private def wheel2032At128Qs : List (ℕ×ℕ) := [(14,7373),(11,7375),(1,7376),(10,7377),(6,7381),(0,7383),(14,7384),(4,7389),(3,7390),(14,7391),(1,7394),(5,7396),(1,7399),(29,7400),(30,7405),(1,7412)]
private def wheel2032At128Caps := absTableU 2 27673 wheel2032At128Qs
private theorem wheel2032At128 : p109.wheel.CapTable wheel2032At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27673 wheel2032At128Qs (by decide +kernel)
private def wheel2032At144Qs : List (ℕ×ℕ) := [(9,7413),(18,7415),(4,7420),(2,7422),(3,7423),(8,7425),(6,7428),(4,7429),(5,7431),(14,7432),(47,7434),(14,7442),(13,7445),(1,7447),(4,7448),(7,7450)]
private def wheel2032At144Caps := absTableU 2 27833 wheel2032At144Qs
private theorem wheel2032At144 : p109.wheel.CapTable wheel2032At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27833 wheel2032At144Qs (by decide +kernel)
private def wheel2032At160Qs : List (ℕ×ℕ) := [(15,7451),(20,7455),(10,7461),(28,7463),(12,7470),(20,7474),(30,7481),(5,7487),(14,7488),(4,7492),(1,7495),(13,7496),(33,7497),(4,7503),(17,7507),(5,7513)]
private def wheel2032At160Caps := absTableU 2 28008 wheel2032At160Qs
private theorem wheel2032At160 : p109.wheel.CapTable wheel2032At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28008 wheel2032At160Qs (by decide +kernel)
private def wheel2032At176Qs : List (ℕ×ℕ) := [(14,7515),(39,7519),(27,7528),(12,7535),(11,7539),(2,7542),(28,7542),(12,7548),(8,7551),(39,7552),(1,7563),(14,7564),(0,7568),(39,7569),(25,7579),(8,7587)]
private def wheel2032At176Caps := absTableU 2 28255 wheel2032At176Qs
private theorem wheel2032At176 : p109.wheel.CapTable wheel2032At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28255 wheel2032At176Qs (by decide +kernel)
private def wheel2032At192Qs : List (ℕ×ℕ) := [(4,7591),(17,7593),(8,7595),(61,7600),(0,7613),(53,7613),(30,7626),(8,7637),(18,7643),(54,7646),(19,7658),(42,7664),(23,7667),(16,7675),(10,7679),(81,7683)]
private def wheel2032At192Caps := absTableU 2 28550 wheel2032At192Qs
private theorem wheel2032At192 : p109.wheel.CapTable wheel2032At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28550 wheel2032At192Qs (by decide +kernel)
private def wheel2032At208Qs : List (ℕ×ℕ) := [(12,7703),(33,7708),(58,7715),(2,7729),(95,7730),(52,7755),(42,7764),(0,7776)]
private def wheel2032At208Caps := absTableU 2 29010 wheel2032At208Qs
private theorem wheel2032At208 : p109.wheel.CapTable wheel2032At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29010 wheel2032At208Qs (by decide +kernel)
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
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1244931978775000000 284437000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p109.wheel.CapTable C2032 := caps2032
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
def qs2034 : List (ℕ×ℕ) := [(98,6551),(15,6570),(47,6574),(38,6590),(20,6599),(5,6605),(14,6608),(72,6614),(1,6627),(7,6628),(14,6630),(2,6635),(48,6636),(20,6648),(16,6652),(2,6656),(24,6658),(19,6663),(7,6667),(33,6670),(56,6678),(0,6685),(5,6687),(4,6690),(5,6692),(3,6694),(37,6696),(5,6704),(41,6707),(8,6715),(5,6720),(19,6724),(17,6726),(3,6730),(0,6731),(33,6732),(19,6740),(1,6745),(0,6746),(11,6747),(20,6750),(17,6758),(16,6765),(1,6770),(1,6771),(22,6772),(0,6775),(17,6776),(5,6782),(13,6783),(5,6786),(12,6788),(6,6789),(1,6791),(19,6793),(0,6798),(7,6799),(11,6802),(11,6806),(0,6808),(27,6809),(1,6817),(17,6818),(2,6821),(10,6822),(6,6826),(4,6828),(1,6829),(4,6830),(7,6831),(8,6834),(2,6836),(6,6837),(8,6840),(1,6841),(1,6842),(7,6843),(1,6846),(10,6847),(4,6850),(1,6852),(2,6853),(24,6854),(7,6857),(9,6859),(1,6861),(23,6862),(1,6864),(31,6865),(3,6870),(7,6872),(5,6873),(8,6874),(7,6875),(3,6877),(14,6878),(4,6881),(1,6882),(10,6883),(20,6885),(23,6889),(1,6895),(2,6896),(0,6897),(4,6898),(26,6902),(2,6909),(0,6910),(4,6911),(2,6913),(6,6915),(32,6918),(4,6921),(18,6923),(34,6925),(2,6932),(5,6933),(5,6935),(5,6937),(2,6939),(11,6940),(2,6943),(9,6944),(5,6946),(20,6947),(11,6951),(6,6954),(9,6958),(47,6960),(0,6971),(11,6972),(5,6974),(13,6976),(21,6977),(13,6981),(12,6983),(20,6988),(0,6993),(45,6994),(0,7002),(20,7003),(13,7008),(2,7012),(0,7013),(7,7014),(21,7017),(11,7023),(5,7026),(16,7027),(19,7033),(1,7038),(50,7038),(4,7052),(1,7053),(22,7054),(2,7060),(23,7061),(4,7067),(19,7069),(37,7074),(26,7083),(17,7087),(1,7091),(36,7093),(1,7097),(17,7098),(17,7105),(31,7110),(10,7118),(7,7122),(21,7124),(21,7126),(41,7136),(0,7144),(11,7146),(27,7150),(8,7158),(37,7159),(0,7172),(46,7173),(35,7182),(4,7191),(28,7193),(43,7201),(2,7209),(11,7212),(60,7216),(21,7230),(4,7237),(88,7239),(6,7256),(81,7257),(88,7278),(0,7300)]
def C2034 := absTableU 2 24351 qs2034
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1242928591460000000 283794000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p109.wheel.CapTable C2034 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24351 qs2034 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(56,6139),(10,6154),(41,6156),(4,6169),(16,6170),(39,6175),(0,6183),(7,6184),(17,6186),(34,6193),(7,6199),(2,6201),(22,6202),(8,6211),(17,6213),(2,6214),(14,6215),(18,6219),(10,6225),(3,6228),(11,6229),(4,6231),(21,6233),(0,6238),(1,6239),(2,6240),(2,6241),(16,6243),(11,6247),(0,6249),(3,6250),(19,6253),(10,6254),(14,6259),(12,6262),(1,6264),(24,6265),(5,6267),(7,6269),(9,6270),(2,6272),(1,6273),(2,6274),(8,6275),(25,6279),(9,6284),(12,6285),(5,6287),(2,6290),(5,6291),(7,6294),(18,6296),(6,6302),(2,6304),(6,6305),(21,6308),(4,6312),(6,6314),(26,6317),(7,6318),(14,6320),(18,6322),(14,6329),(4,6332),(6,6333),(10,6335),(26,6339),(5,6345),(2,6347),(0,6348),(1,6349),(24,6350),(14,6353),(4,6357),(2,6359),(2,6361),(8,6363),(2,6366),(0,6367),(3,6368),(6,6370),(7,6371),(12,6372),(9,6374),(2,6376),(1,6377),(5,6378),(33,6380),(4,6386),(2,6387),(5,6388),(0,6389),(2,6391),(26,6393),(7,6398),(3,6399),(1,6401),(2,6402),(6,6403),(2,6407),(6,6408),(1,6409),(4,6410),(0,6411),(6,6412),(2,6413),(3,6414),(21,6416),(1,6417),(1,6418),(3,6419),(2,6420),(9,6421),(19,6423),(0,6427),(2,6428),(1,6429),(5,6431),(14,6433),(5,6435),(24,6438),(2,6441),(6,6442),(1,6444),(10,6445),(9,6447),(14,6449),(1,6453),(2,6454),(6,6455),(16,6456),(0,6460),(8,6461),(1,6464),(8,6465),(8,6468),(2,6472),(2,6474),(9,6475),(6,6477),(24,6479),(2,6480),(8,6481),(4,6482),(1,6484),(5,6485),(11,6487),(1,6490),(2,6492),(16,6493),(5,6496),(6,6499),(29,6502),(3,6510),(1,6511),(8,6512),(2,6513),(6,6515),(1,6516),(0,6517),(13,6518),(10,6521),(12,6522),(1,6527),(1,6528),(5,6529),(18,6532),(10,6535),(16,6537),(6,6540),(2,6541),(4,6543),(4,6545),(3,6546),(1,6548),(42,6549),(2,6557),(0,6558),(1,6559),(13,6560),(10,6562),(4,6564),(8,6565),(18,6566),(16,6571),(12,6575),(14,6578),(2,6582),(2,6583),(4,6585),(0,6586),(31,6587),(8,6595),(2,6597),(6,6598),(13,6601),(2,6604),(5,6606),(5,6610),(4,6611),(27,6613),(2,6616),(3,6617),(29,6618),(3,6625),(7,6626),(19,6628),(0,6633),(1,6634),(2,6635),(0,6636),(4,6637),(8,6638),(30,6640),(13,6647),(10,6649),(6,6653),(18,6654),(16,6660),(3,6662),(7,6664),(12,6665),(4,6668),(4,6671),(30,6672),(26,6679),(12,6681),(16,6684),(0,6688),(17,6689),(31,6696),(5,6703),(15,6704),(43,6709),(14,6722),(7,6726),(9,6726),(15,6728),(46,6733),(5,6744),(18,6746),(31,6753),(24,6764),(7,6773),(26,6773),(23,6781),(22,6786),(25,6791),(41,6799),(13,6813),(4,6815),(77,6817),(24,6839),(56,6847),(0,6860)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(56,6139),(10,6154),(41,6156),(4,6169),(16,6170),(39,6175),(0,6183),(7,6184),(17,6186),(34,6193),(7,6199),(2,6201),(22,6202),(8,6211),(17,6213),(2,6214)]
private def wheel2036At0Caps := absTableU 2 22721 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22721 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(14,6215),(18,6219),(10,6225),(3,6228),(11,6229),(4,6231),(21,6233),(0,6238),(1,6239),(2,6240),(2,6241),(16,6243),(11,6247),(0,6249),(3,6250),(19,6253)]
private def wheel2036At16Caps := absTableU 2 23019 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23019 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(10,6254),(14,6259),(12,6262),(1,6264),(24,6265),(5,6267),(7,6269),(9,6270),(2,6272),(1,6273),(2,6274),(8,6275),(25,6279),(9,6284),(12,6285),(5,6287)]
private def wheel2036At32Caps := absTableU 2 23170 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23170 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(2,6290),(5,6291),(7,6294),(18,6296),(6,6302),(2,6304),(6,6305),(21,6308),(4,6312),(6,6314),(26,6317),(7,6318),(14,6320),(18,6322),(14,6329),(4,6332)]
private def wheel2036At48Caps := absTableU 2 23332 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23332 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(6,6333),(10,6335),(26,6339),(5,6345),(2,6347),(0,6348),(1,6349),(24,6350),(14,6353),(4,6357),(2,6359),(2,6361),(8,6363),(2,6366),(0,6367),(3,6368)]
private def wheel2036At64Caps := absTableU 2 23508 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23508 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(6,6370),(7,6371),(12,6372),(9,6374),(2,6376),(1,6377),(5,6378),(33,6380),(4,6386),(2,6387),(5,6388),(0,6389),(2,6391),(26,6393),(7,6398),(3,6399)]
private def wheel2036At80Caps := absTableU 2 23633 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23633 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(1,6401),(2,6402),(6,6403),(2,6407),(6,6408),(1,6409),(4,6410),(0,6411),(6,6412),(2,6413),(3,6414),(21,6416),(1,6417),(1,6418),(3,6419),(2,6420)]
private def wheel2036At96Caps := absTableU 2 23773 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23773 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(9,6421),(19,6423),(0,6427),(2,6428),(1,6429),(5,6431),(14,6433),(5,6435),(24,6438),(2,6441),(6,6442),(1,6444),(10,6445),(9,6447),(14,6449),(1,6453)]
private def wheel2036At112Caps := absTableU 2 23850 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23850 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(2,6454),(6,6455),(16,6456),(0,6460),(8,6461),(1,6464),(8,6465),(8,6468),(2,6472),(2,6474),(9,6475),(6,6477),(24,6479),(2,6480),(8,6481),(4,6482)]
private def wheel2036At128Caps := absTableU 2 23988 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23988 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(1,6484),(5,6485),(11,6487),(1,6490),(2,6492),(16,6493),(5,6496),(6,6499),(29,6502),(3,6510),(1,6511),(8,6512),(2,6513),(6,6515),(1,6516),(0,6517)]
private def wheel2036At144Caps := absTableU 2 24110 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24110 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(13,6518),(10,6521),(12,6522),(1,6527),(1,6528),(5,6529),(18,6532),(10,6535),(16,6537),(6,6540),(2,6541),(4,6543),(4,6545),(3,6546),(1,6548),(42,6549)]
private def wheel2036At160Caps := absTableU 2 24223 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24223 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(2,6557),(0,6558),(1,6559),(13,6560),(10,6562),(4,6564),(8,6565),(18,6566),(16,6571),(12,6575),(14,6578),(2,6582),(2,6583),(4,6585),(0,6586),(31,6587)]
private def wheel2036At176Caps := absTableU 2 24387 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24387 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(8,6595),(2,6597),(6,6598),(13,6601),(2,6604),(5,6606),(5,6610),(4,6611),(27,6613),(2,6616),(3,6617),(29,6618),(3,6625),(7,6626),(19,6628),(0,6633)]
private def wheel2036At192Caps := absTableU 2 24540 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24540 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(1,6634),(2,6635),(0,6636),(4,6637),(8,6638),(30,6640),(13,6647),(10,6649),(6,6653),(18,6654),(16,6660),(3,6662),(7,6664),(12,6665),(4,6668),(4,6671)]
private def wheel2036At208Caps := absTableU 2 24691 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24691 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(30,6672),(26,6679),(12,6681),(16,6684),(0,6688),(17,6689),(31,6696),(5,6703),(15,6704),(43,6709),(14,6722),(7,6726),(9,6726),(15,6728),(46,6733),(5,6744)]
private def wheel2036At224Caps := absTableU 2 24845 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24845 wheel2036At224Qs (by decide +kernel)
private def wheel2036At240Qs : List (ℕ×ℕ) := [(18,6746),(31,6753),(24,6764),(7,6773),(26,6773),(23,6781),(22,6786),(25,6791),(41,6799),(13,6813),(4,6815),(77,6817),(24,6839),(56,6847),(0,6860)]
private def wheel2036At240Caps := absTableU 2 25152 wheel2036At240Qs
private theorem wheel2036At240 : p109.wheel.CapTable wheel2036At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25152 wheel2036At240Qs (by decide +kernel)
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
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1237677867690000000 283153000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(52,5762),(33,5773),(38,5778),(17,5788),(52,5795),(12,5807),(5,5809),(0,5811),(61,5812),(4,5827),(4,5829),(51,5830),(0,5843),(2,5844),(1,5845),(9,5846),(2,5849),(26,5850),(13,5859),(0,5861),(1,5862),(35,5863),(0,5869),(4,5870),(0,5871),(19,5872),(3,5877),(10,5879),(8,5884),(32,5887),(2,5889),(8,5891),(7,5893),(6,5895),(7,5896),(1,5898),(8,5899),(23,5903),(9,5908),(3,5912),(18,5914),(6,5915),(0,5918),(0,5919),(2,5920),(2,5922),(15,5924),(10,5928),(1,5931),(34,5932),(6,5937),(4,5938),(5,5939),(16,5941),(5,5942),(8,5943),(1,5946),(0,5947),(13,5948),(3,5952),(1,5954),(14,5955),(9,5959),(4,5960),(1,5961),(6,5962),(5,5965),(4,5967),(7,5969),(6,5970),(9,5973),(5,5974),(6,5978),(3,5979),(6,5981),(2,5982),(17,5983),(8,5985),(7,5986),(6,5987),(20,5988),(9,5991),(7,5994),(3,5997),(2,5999),(2,6000),(2,6001),(13,6002),(0,6004),(8,6005),(1,6007),(3,6009),(0,6010),(2,6011),(21,6013),(0,6015),(1,6016),(0,6017),(4,6018),(2,6021),(5,6022),(0,6023),(16,6024),(1,6027),(7,6028),(9,6030),(5,6032),(6,6034),(2,6035),(0,6036),(14,6037),(2,6039),(8,6040),(2,6044),(4,6045),(2,6046),(1,6048),(10,6049),(5,6050),(4,6051),(14,6052),(5,6054),(5,6057),(6,6060),(2,6064),(13,6065),(2,6066),(6,6067),(1,6068),(8,6069),(2,6070),(0,6071),(10,6072),(12,6073),(6,6076),(12,6079),(0,6083),(10,6084),(0,6088),(2,6089),(4,6090),(0,6093),(22,6094),(0,6097),(19,6098),(9,6100),(0,6101),(1,6102),(16,6103),(3,6107),(17,6108),(5,6114),(8,6115),(6,6116),(6,6118),(0,6120),(2,6121),(1,6123),(11,6124),(6,6125),(3,6128),(7,6130),(25,6132),(5,6135),(1,6137),(7,6138),(8,6140),(3,6144),(4,6145),(2,6146),(0,6148),(1,6149),(20,6150),(4,6152),(13,6153),(3,6158),(15,6160),(1,6166),(14,6167),(3,6168),(11,6169),(2,6171),(4,6172),(3,6174),(1,6176),(10,6177),(1,6180),(15,6181),(6,6182),(2,6183),(5,6185),(15,6186),(1,6191),(7,6193),(18,6195),(9,6198),(2,6200),(2,6201),(11,6201),(4,6206),(8,6207),(29,6211),(14,6215),(3,6219),(12,6220),(1,6224),(4,6225),(9,6226),(32,6229),(2,6235),(3,6236),(4,6239),(32,6241),(25,6250),(10,6256),(9,6260),(2,6261),(11,6262),(2,6263),(38,6265),(7,6270),(1,6272),(9,6272),(25,6276),(29,6283),(6,6287),(1,6291),(10,6291),(26,6295),(14,6303),(9,6309),(9,6310),(66,6313),(6,6325),(1,6328),(18,6329),(4,6332),(15,6333),(11,6338),(22,6341),(56,6347),(16,6363),(1,6370),(12,6371),(63,6372),(66,6386),(4,6404),(3,6406),(76,6408),(0,6425)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(52,5762),(33,5773),(38,5778),(17,5788),(52,5795),(12,5807),(5,5809),(0,5811),(61,5812),(4,5827),(4,5829),(51,5830),(0,5843),(2,5844),(1,5845),(9,5846)]
private def wheel2038At0Caps := absTableU 2 21214 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21214 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(2,5849),(26,5850),(13,5859),(0,5861),(1,5862),(35,5863),(0,5869),(4,5870),(0,5871),(19,5872),(3,5877),(10,5879),(8,5884),(32,5887),(2,5889),(8,5891)]
private def wheel2038At16Caps := absTableU 2 21571 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21571 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(7,5893),(6,5895),(7,5896),(1,5898),(8,5899),(23,5903),(9,5908),(3,5912),(18,5914),(6,5915),(0,5918),(0,5919),(2,5920),(2,5922),(15,5924),(10,5928)]
private def wheel2038At32Caps := absTableU 2 21750 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21750 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(1,5931),(34,5932),(6,5937),(4,5938),(5,5939),(16,5941),(5,5942),(8,5943),(1,5946),(0,5947),(13,5948),(3,5952),(1,5954),(14,5955),(9,5959),(4,5960)]
private def wheel2038At48Caps := absTableU 2 21883 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21883 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(1,5961),(6,5962),(5,5965),(4,5967),(7,5969),(6,5970),(9,5973),(5,5974),(6,5978),(3,5979),(6,5981),(2,5982),(17,5983),(8,5985),(7,5986),(6,5987)]
private def wheel2038At64Caps := absTableU 2 22023 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22023 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(20,5988),(9,5991),(7,5994),(3,5997),(2,5999),(2,6000),(2,6001),(13,6002),(0,6004),(8,6005),(1,6007),(3,6009),(0,6010),(2,6011),(21,6013),(0,6015)]
private def wheel2038At80Caps := absTableU 2 22137 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22137 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(1,6016),(0,6017),(4,6018),(2,6021),(5,6022),(0,6023),(16,6024),(1,6027),(7,6028),(9,6030),(5,6032),(6,6034),(2,6035),(0,6036),(14,6037),(2,6039)]
private def wheel2038At96Caps := absTableU 2 22246 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22246 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(8,6040),(2,6044),(4,6045),(2,6046),(1,6048),(10,6049),(5,6050),(4,6051),(14,6052),(5,6054),(5,6057),(6,6060),(2,6064),(13,6065),(2,6066),(6,6067)]
private def wheel2038At112Caps := absTableU 2 22336 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22336 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(1,6068),(8,6069),(2,6070),(0,6071),(10,6072),(12,6073),(6,6076),(12,6079),(0,6083),(10,6084),(0,6088),(2,6089),(4,6090),(0,6093),(22,6094),(0,6097)]
private def wheel2038At128Caps := absTableU 2 22441 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22441 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(19,6098),(9,6100),(0,6101),(1,6102),(16,6103),(3,6107),(17,6108),(5,6114),(8,6115),(6,6116),(6,6118),(0,6120),(2,6121),(1,6123),(11,6124),(6,6125)]
private def wheel2038At144Caps := absTableU 2 22546 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22546 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(3,6128),(7,6130),(25,6132),(5,6135),(1,6137),(7,6138),(8,6140),(3,6144),(4,6145),(2,6146),(0,6148),(1,6149),(20,6150),(4,6152),(13,6153),(3,6158)]
private def wheel2038At160Caps := absTableU 2 22672 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22672 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(15,6160),(1,6166),(14,6167),(3,6168),(11,6169),(2,6171),(4,6172),(3,6174),(1,6176),(10,6177),(1,6180),(15,6181),(6,6182),(2,6183),(5,6185),(15,6186)]
private def wheel2038At176Caps := absTableU 2 22794 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22794 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(1,6191),(7,6193),(18,6195),(9,6198),(2,6200),(2,6201),(11,6201),(4,6206),(8,6207),(29,6211),(14,6215),(3,6219),(12,6220),(1,6224),(4,6225),(9,6226)]
private def wheel2038At192Caps := absTableU 2 22918 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22918 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(32,6229),(2,6235),(3,6236),(4,6239),(32,6241),(25,6250),(10,6256),(9,6260),(2,6261),(11,6262),(2,6263),(38,6265),(7,6270),(1,6272),(9,6272),(25,6276)]
private def wheel2038At208Caps := absTableU 2 23068 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23068 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(29,6283),(6,6287),(1,6291),(10,6291),(26,6295),(14,6303),(9,6309),(9,6310),(66,6313),(6,6325),(1,6328),(18,6329),(4,6332),(15,6333),(11,6338),(22,6341)]
private def wheel2038At224Caps := absTableU 2 23296 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23296 wheel2038At224Qs (by decide +kernel)
private def wheel2038At240Qs : List (ℕ×ℕ) := [(56,6347),(16,6363),(1,6370),(12,6371),(63,6372),(66,6386),(4,6404),(3,6406),(76,6408),(0,6425)]
private def wheel2038At240Caps := absTableU 2 23559 wheel2038At240Qs
private theorem wheel2038At240 : p109.wheel.CapTable wheel2038At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23559 wheel2038At240Qs (by decide +kernel)
def C2038 : List (ℕ×ℕ) := [wheel2038At0Caps,wheel2038At16Caps,wheel2038At32Caps,wheel2038At48Caps,wheel2038At64Caps,wheel2038At80Caps,wheel2038At96Caps,wheel2038At112Caps,wheel2038At128Caps,wheel2038At144Caps,wheel2038At160Caps,wheel2038At176Caps,wheel2038At192Caps,wheel2038At208Caps,wheel2038At224Caps,wheel2038At240Caps].flatten
private theorem caps2038 : p109.wheel.CapTable C2038 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2038At240 item hit
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1234305855139000000 282514000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(35,5413),(13,5424),(38,5428),(6,5434),(46,5436),(12,5444),(30,5448),(11,5459),(14,5460),(3,5465),(2,5467),(16,5469),(2,5475),(33,5479),(7,5481),(2,5482),(3,5483),(2,5485),(25,5486),(8,5491),(11,5494),(2,5497),(22,5498),(1,5501),(2,5502),(10,5503),(11,5507),(11,5513),(4,5514),(1,5517),(20,5518),(4,5521),(6,5522),(4,5525),(0,5527),(20,5528),(14,5532),(8,5533),(2,5537),(4,5538),(5,5539),(3,5541),(10,5542),(1,5546),(17,5547),(10,5550),(1,5552),(1,5553),(6,5555),(4,5556),(2,5559),(1,5560),(12,5561),(2,5563),(6,5564),(0,5567),(18,5568),(21,5570),(5,5573),(12,5575),(1,5576),(1,5577),(4,5578),(16,5580),(4,5584),(2,5586),(1,5587),(1,5588),(2,5589),(9,5591),(16,5594),(2,5597),(0,5598),(8,5599),(5,5600),(1,5602),(0,5603),(3,5604),(6,5606),(0,5607),(17,5608),(1,5612),(1,5613),(1,5614),(4,5615),(15,5616),(2,5617),(5,5619),(7,5620),(8,5622),(0,5623),(4,5624),(1,5625),(4,5626),(1,5629),(14,5630),(2,5632),(0,5633),(4,5634),(3,5635),(5,5637),(14,5639),(4,5640),(2,5641),(3,5643),(7,5645),(14,5647),(6,5649),(4,5651),(1,5652),(11,5653),(1,5654),(11,5655),(2,5657),(11,5658),(11,5661),(1,5666),(2,5667),(6,5668),(4,5669),(0,5670),(10,5671),(9,5673),(8,5674),(8,5676),(1,5678),(3,5679),(1,5681),(15,5682),(1,5685),(20,5686),(3,5687),(5,5688),(9,5690),(3,5692),(3,5694),(4,5695),(7,5698),(1,5700),(0,5701),(3,5702),(11,5704),(5,5708),(4,5710),(7,5712),(3,5714),(4,5715),(4,5716),(20,5719),(12,5721),(4,5724),(3,5725),(1,5727),(7,5728),(3,5729),(3,5730),(31,5732),(0,5735),(11,5736),(1,5739),(6,5741),(4,5744),(0,5746),(15,5747),(3,5751),(5,5753),(5,5754),(9,5755),(2,5757),(8,5758),(2,5762),(16,5763),(0,5764),(13,5765),(14,5769),(5,5773),(0,5773),(10,5774),(3,5776),(10,5778),(2,5780),(23,5781),(2,5783),(2,5785),(1,5786),(0,5787),(1,5787),(16,5788),(9,5792),(6,5793),(24,5797),(5,5805),(1,5806),(16,5806),(10,5811),(4,5812),(16,5814),(9,5817),(6,5820),(8,5823),(38,5824),(4,5834),(4,5836),(6,5837),(3,5839),(3,5841),(10,5841),(7,5843),(3,5845),(10,5846),(21,5848),(8,5856),(7,5859),(5,5862),(17,5864),(0,5867),(26,5868),(7,5871),(0,5874),(22,5875),(5,5880),(3,5884),(2,5886),(2,5888),(4,5889),(24,5891),(36,5896),(10,5902),(3,5904),(8,5905),(0,5908),(2,5909),(4,5911),(23,5912),(2,5918),(42,5919),(2,5933),(9,5934),(10,5936),(15,5939),(29,5941),(29,5947),(13,5950),(15,5956),(9,5961),(3,5964),(2,5965),(63,5966),(10,5985),(34,5987),(23,5993),(70,5998),(71,6015),(0,6036)]
def C2040 := absTableU 2 19817 qs2040
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1232038570345000000 281877000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p97.wheel.CapTable C2040 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19817 qs2040 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(40,5078),(21,5086),(18,5092),(22,5097),(22,5102),(3,5107),(13,5109),(35,5113),(6,5118),(1,5121),(7,5122),(29,5125),(4,5133),(9,5136),(25,5139),(6,5144),(17,5146),(1,5151),(2,5152),(8,5154),(12,5156),(19,5159),(18,5162),(2,5165),(9,5166),(0,5167),(9,5168),(5,5172),(5,5174),(8,5176),(2,5180),(22,5181),(0,5185),(7,5186),(3,5187),(10,5189),(8,5191),(0,5194),(2,5195),(22,5196),(14,5201),(1,5203),(11,5205),(4,5209),(16,5210),(0,5214),(2,5215),(10,5216),(14,5217),(3,5222),(1,5223),(1,5224),(15,5225),(3,5227),(8,5229),(20,5231),(5,5234),(7,5235),(9,5237),(5,5239),(1,5241),(5,5242),(3,5244),(2,5245),(5,5246),(3,5248),(4,5249),(22,5251),(3,5254),(0,5255),(11,5256),(6,5258),(2,5260),(3,5262),(3,5263),(6,5264),(0,5265),(1,5266),(0,5267),(10,5268),(7,5269),(18,5271),(8,5274),(4,5276),(4,5277),(4,5278),(6,5279),(4,5281),(8,5283),(2,5286),(4,5287),(2,5290),(9,5291),(2,5293),(3,5294),(1,5296),(0,5297),(7,5298),(9,5299),(1,5300),(11,5301),(0,5304),(4,5305),(1,5306),(2,5307),(4,5308),(4,5309),(14,5311),(1,5312),(1,5313),(2,5314),(1,5316),(11,5317),(8,5318),(5,5322),(14,5323),(6,5325),(0,5326),(2,5328),(6,5329),(15,5332),(4,5336),(3,5337),(2,5338),(2,5339),(10,5341),(3,5343),(17,5345),(8,5348),(2,5351),(1,5352),(2,5353),(6,5355),(6,5357),(4,5360),(20,5362),(1,5365),(12,5366),(1,5368),(5,5369),(0,5370),(12,5371),(1,5372),(9,5373),(1,5377),(14,5378),(5,5380),(13,5383),(3,5385),(1,5387),(12,5388),(1,5391),(0,5392),(1,5393),(1,5394),(18,5395),(5,5399),(1,5402),(1,5403),(0,5404),(3,5405),(6,5406),(5,5408),(19,5410),(1,5412),(9,5413),(2,5415),(0,5416),(1,5417),(6,5418),(4,5419),(0,5420),(1,5421),(11,5423),(0,5426),(5,5427),(17,5428),(2,5429),(11,5431),(2,5432),(2,5433),(6,5434),(1,5436),(1,5437),(41,5438),(0,5443),(5,5444),(1,5445),(4,5446),(11,5448),(3,5450),(11,5451),(20,5457),(0,5463),(6,5464),(6,5465),(0,5468),(11,5469),(4,5474),(0,5475),(1,5477),(33,5479),(1,5481),(5,5482),(3,5482),(5,5484),(1,5486),(32,5487),(12,5494),(1,5498),(5,5498),(18,5499),(2,5502),(5,5503),(7,5506),(6,5508),(12,5512),(9,5514),(23,5519),(2,5522),(5,5524),(2,5526),(17,5527),(3,5531),(16,5532),(20,5534),(3,5541),(8,5542),(9,5545),(4,5548),(21,5549),(7,5555),(21,5557),(4,5563),(2,5565),(1,5566),(19,5567),(21,5570),(20,5573),(14,5577),(8,5583),(9,5584),(30,5588),(15,5597),(20,5601),(17,5609),(3,5613),(5,5615),(53,5617),(11,5629),(4,5631),(18,5632),(41,5639),(52,5649),(12,5659),(0,5662)]
def C2042 := absTableU 2 18504 qs2042
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1227963343983000000 281242000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p97.wheel.CapTable C2042 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18504 qs2042 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(55,4770),(4,4783),(55,4786),(4,4797),(11,4800),(18,4803),(20,4810),(13,4815),(18,4817),(1,4823),(36,4824),(22,4831),(0,4836),(8,4837),(13,4839),(11,4843),(9,4851),(13,4853),(0,4858),(10,4859),(9,4861),(9,4865),(6,4867),(2,4871),(14,4872),(17,4875),(2,4878),(6,4879),(5,4882),(5,4884),(5,4885),(2,4886),(1,4887),(9,4888),(4,4891),(2,4892),(8,4893),(3,4895),(4,4896),(0,4897),(1,4898),(24,4899),(7,4903),(6,4905),(13,4906),(8,4907),(0,4911),(0,4912),(0,4913),(23,4914),(0,4920),(4,4921),(18,4923),(1,4925),(5,4926),(1,4929),(4,4930),(1,4931),(5,4932),(14,4934),(2,4935),(9,4936),(2,4937),(3,4938),(1,4940),(5,4941),(5,4942),(11,4945),(1,4946),(2,4947),(3,4948),(1,4950),(6,4951),(17,4952),(1,4953),(0,4954),(17,4955),(4,4957),(4,4958),(6,4959),(0,4961),(1,4962),(8,4963),(7,4966),(17,4968),(4,4970),(1,4971),(2,4972),(3,4974),(1,4975),(2,4976),(9,4977),(9,4979),(10,4982),(9,4984),(3,4985),(14,4986),(14,4992),(7,4994),(3,4995),(5,4997),(2,5001),(33,5002),(4,5006),(2,5007),(0,5009),(3,5010),(2,5012),(4,5013),(4,5014),(12,5016),(3,5018),(12,5019),(8,5023),(21,5025),(2,5029),(2,5030),(2,5031),(1,5032),(10,5033),(1,5036),(8,5037),(5,5039),(1,5040),(2,5043),(3,5044),(2,5046),(13,5047),(2,5052),(0,5053),(11,5054),(1,5057),(20,5058),(13,5062),(6,5063),(3,5065),(0,5067),(12,5068),(0,5069),(2,5070),(13,5072),(5,5077),(5,5078),(11,5082),(9,5085),(12,5086),(1,5086),(5,5087),(6,5089),(9,5091),(5,5093),(1,5095),(7,5096),(3,5097),(12,5099),(18,5101),(4,5104),(4,5106),(12,5107),(3,5112),(0,5113),(2,5113),(29,5114),(11,5117),(4,5122),(2,5124),(4,5125),(2,5126),(0,5126),(16,5127),(3,5131),(5,5133),(7,5137),(19,5138),(0,5142),(12,5142),(7,5146),(0,5147),(31,5148),(2,5157),(1,5158),(2,5160),(13,5160),(16,5161),(16,5164),(7,5167),(1,5170),(4,5171),(12,5173),(11,5178),(14,5182),(12,5184),(22,5188),(3,5194),(4,5196),(27,5198),(15,5202),(7,5208),(16,5210),(18,5214),(1,5219),(12,5219),(19,5223),(25,5227),(21,5233),(27,5237),(2,5245),(6,5246),(7,5249),(52,5251),(38,5263),(21,5272),(6,5276),(21,5277),(31,5283),(60,5294),(0,5311)]
def C2044 := absTableU 2 17314 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1225411882529000000 280609000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p97.wheel.CapTable C2044 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17314 qs2044 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(50,4476),(44,4489),(1,4502),(50,4504),(2,4513),(4,4514),(3,4515),(56,4517),(4,4527),(7,4528),(4,4532),(21,4534),(21,4540),(6,4544),(5,4546),(23,4549),(2,4552),(2,4553),(5,4554),(20,4555),(6,4562),(11,4564),(13,4568),(8,4570),(9,4572),(2,4576),(2,4578),(9,4579),(7,4581),(4,4584),(11,4587),(11,4589),(2,4591),(30,4593),(1,4600),(11,4601),(2,4603),(9,4604),(2,4606),(4,4607),(2,4609),(17,4610),(1,4616),(2,4617),(2,4619),(24,4620),(6,4624),(1,4626),(12,4627),(2,4628),(2,4630),(9,4631),(6,4633),(11,4636),(0,4637),(2,4638),(13,4640),(6,4643),(0,4646),(4,4648),(10,4649),(2,4650),(12,4652),(3,4656),(4,4657),(3,4658),(0,4660),(0,4661),(13,4662),(20,4664),(2,4666),(1,4668),(7,4669),(8,4670),(10,4671),(1,4673),(7,4674),(1,4676),(2,4677),(3,4679),(8,4680),(7,4682),(3,4686),(11,4687),(2,4689),(1,4691),(2,4692),(4,4693),(1,4694),(1,4695),(22,4696),(1,4700),(5,4701),(6,4703),(18,4704),(0,4706),(9,4707),(7,4709),(1,4710),(6,4711),(7,4712),(2,4713),(9,4714),(2,4715),(14,4717),(16,4721),(1,4724),(0,4726),(9,4727),(1,4729),(18,4730),(2,4733),(4,4734),(1,4736),(4,4737),(1,4739),(3,4740),(31,4742),(2,4747),(2,4748),(2,4750),(8,4751),(2,4753),(3,4754),(13,4757),(2,4761),(26,4762),(2,4767),(1,4768),(1,4769),(13,4770),(6,4771),(5,4774),(1,4776),(21,4777),(7,4783),(1,4785),(3,4786),(2,4787),(25,4789),(9,4792),(0,4796),(14,4797),(1,4799),(1,4800),(9,4801),(5,4803),(10,4805),(8,4808),(13,4812),(24,4815),(7,4821),(1,4823),(5,4824),(5,4826),(4,4827),(19,4828),(2,4831),(1,4832),(17,4833),(0,4836),(22,4837),(2,4843),(2,4845),(2,4847),(17,4848),(2,4856),(1,4857),(4,4858),(16,4859),(13,4864),(6,4867),(12,4871),(2,4873),(1,4874),(20,4875),(6,4879),(17,4882),(3,4886),(7,4888),(2,4890),(25,4891),(2,4897),(15,4899),(2,4901),(20,4902),(13,4906),(8,4907),(8,4911),(21,4916),(14,4922),(7,4924),(5,4926),(4,4929),(37,4931),(17,4937),(32,4944),(17,4952),(5,4953),(40,4956),(14,4965),(36,4970),(19,4978),(0,4983)]
def C2046 := absTableU 2 16165 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1221800055814000000 279978000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16165 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux202WheelTails.admiss Aux202WheelTails.degree 203 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux202LightWAt1888t2302Part9
end
end

-- SmoothPrices.MiddleAux.R202.Physical540
section
namespace ClosedCusp.Aux202Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part4.paid1964
  · exact Aux202LightWAt1888t2302Part4.paid1966
  · exact Aux202LightWAt1888t2302Part5.paid1968
  · exact Aux202LightWAt1888t2302Part5.paid1970
  · exact Aux202LightWAt1888t2302Part5.paid1972
  · exact Aux202LightWAt1888t2302Part5.paid1974
  · exact Aux202LightWAt1888t2302Part5.paid1976
  · exact Aux202LightWAt1888t2302Part5.paid1978
  · exact Aux202LightWAt1888t2302Part5.paid1980
  · exact Aux202LightWAt1888t2302Part5.paid1982
  · exact Aux202LightWAt1888t2302Part6.paid1984
  · exact Aux202LightWAt1888t2302Part6.paid1986
  · exact Aux202LightWAt1888t2302Part6.paid1988
  · exact Aux202LightWAt1888t2302Part6.paid1990
  · exact Aux202LightWAt1888t2302Part6.paid1992
  · exact Aux202LightWAt1888t2302Part6.paid1994
  · exact Aux202LightWAt1888t2302Part6.paid1996
  · exact Aux202LightWAt1888t2302Part6.paid1998
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part7.paid2000
  · exact Aux202LightWAt1888t2302Part7.paid2002
  · exact Aux202LightWAt1888t2302Part7.paid2004
  · exact Aux202LightWAt1888t2302Part7.paid2006
  · exact Aux202LightWAt1888t2302Part7.paid2008
  · exact Aux202LightWAt1888t2302Part7.paid2010
  · exact Aux202LightWAt1888t2302Part7.paid2012
  · exact Aux202LightWAt1888t2302Part7.paid2014
  · exact Aux202LightWAt1888t2302Part8.paid2016
  · exact Aux202LightWAt1888t2302Part8.paid2018
  · exact Aux202LightWAt1888t2302Part8.paid2020
  · exact Aux202LightWAt1888t2302Part8.paid2022
  · exact Aux202LightWAt1888t2302Part8.paid2024
  · exact Aux202LightWAt1888t2302Part8.paid2026
  · exact Aux202LightWAt1888t2302Part8.paid2028
  · exact Aux202LightWAt1888t2302Part8.paid2030
  · exact Aux202LightWAt1888t2302Part9.paid2032
  · exact Aux202LightWAt1888t2302Part9.paid2034
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part9.paid2036
  · exact Aux202LightWAt1888t2302Part9.paid2038
  · exact Aux202LightWAt1888t2302Part9.paid2040
  · exact Aux202LightWAt1888t2302Part9.paid2042
  · exact Aux202LightWAt1888t2302Part9.paid2044
  · exact Aux202LightWAt1888t2302Part9.paid2046
  · exact Aux202LightWAt1888t2302Part10.paid2048
  · exact Aux202LightWAt1888t2302Part10.paid2050
  · exact Aux202LightWAt1888t2302Part10.paid2052
  · exact Aux202LightWAt1888t2302Part10.paid2054
  · exact Aux202LightWAt1888t2302Part10.paid2056
  · exact Aux202LightWAt1888t2302Part10.paid2058
  · exact Aux202LightWAt1888t2302Part10.paid2060
  · exact Aux202LightWAt1888t2302Part10.paid2062
  · exact Aux202LightWAt1888t2302Part11.paid2064
  · exact Aux202LightWAt1888t2302Part11.paid2066
  · exact Aux202LightWAt1888t2302Part11.paid2068
  · exact Aux202LightWAt1888t2302Part11.paid2070
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part11.paid2072
  · exact Aux202LightWAt1888t2302Part11.paid2074
  · exact Aux202LightWAt1888t2302Part11.paid2076
  · exact Aux202LightWAt1888t2302Part11.paid2078
  · exact Aux202LightWAt1888t2302Part12.paid2080
  · exact Aux202LightWAt1888t2302Part12.paid2082
  · exact Aux202LightWAt1888t2302Part12.paid2084
  · exact Aux202LightWAt1888t2302Part12.paid2086
  · exact Aux202LightWAt1888t2302Part12.paid2088
  · exact Aux202LightWAt1888t2302Part12.paid2090
  · exact Aux202LightWAt1888t2302Part12.paid2092
  · exact Aux202LightWAt1888t2302Part12.paid2094
  · exact Aux202LightWAt1888t2302Part13.paid2096
  · exact Aux202LightWAt1888t2302Part13.paid2098
  · exact Aux202LightWAt1888t2302Part13.paid2100
  · exact Aux202LightWAt1888t2302Part13.paid2102
  · exact Aux202LightWAt1888t2302Part13.paid2104
  · exact Aux202LightWAt1888t2302Part13.paid2106
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 630) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part13.paid2108
  · exact Aux202LightWAt1888t2302Part13.paid2110
  · exact Aux202LightWAt1888t2302Part14.paid2112
  · exact Aux202LightWAt1888t2302Part14.paid2114
  · exact Aux202LightWAt1888t2302Part14.paid2116
  · exact Aux202LightWAt1888t2302Part14.paid2118
  · exact Aux202LightWAt1888t2302Part14.paid2120
  · exact Aux202LightWAt1888t2302Part14.paid2122
  · exact Aux202LightWAt1888t2302Part14.paid2124
  · exact Aux202LightWAt1888t2302Part14.paid2126
  · exact Aux202LightWAt1888t2302Part15.paid2128
  · exact Aux202LightWAt1888t2302Part15.paid2130
  · exact Aux202LightWAt1888t2302Part15.paid2132
  · exact Aux202LightWAt1888t2302Part15.paid2134
  · exact Aux202LightWAt1888t2302Part15.paid2136
  · exact Aux202LightWAt1888t2302Part15.paid2138
  · exact Aux202LightWAt1888t2302Part15.paid2140
  · exact Aux202LightWAt1888t2302Part15.paid2142
theorem block630 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 630 ≤ i) (hi : i < 648) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part16.paid2144
  · exact Aux202LightWAt1888t2302Part16.paid2146
  · exact Aux202LightWAt1888t2302Part16.paid2148
  · exact Aux202LightWAt1888t2302Part16.paid2150
  · exact Aux202LightWAt1888t2302Part16.paid2152
  · exact Aux202LightWAt1888t2302Part16.paid2154
  · exact Aux202LightWAt1888t2302Part16.paid2156
  · exact Aux202LightWAt1888t2302Part16.paid2158
  · exact Aux202LightWAt1888t2302Part17.paid2160
  · exact Aux202LightWAt1888t2302Part17.paid2162
  · exact Aux202LightWAt1888t2302Part17.paid2164
  · exact Aux202LightWAt1888t2302Part17.paid2166
  · exact Aux202LightWAt1888t2302Part17.paid2168
  · exact Aux202LightWAt1888t2302Part17.paid2170
  · exact Aux202LightWAt1888t2302Part17.paid2172
  · exact Aux202LightWAt1888t2302Part17.paid2174
  · exact Aux202LightWAt1888t2302Part18.paid2176
  · exact Aux202LightWAt1888t2302Part18.paid2178
theorem block648 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 648 ≤ i) (hi : i < 666) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part18.paid2180
  · exact Aux202LightWAt1888t2302Part18.paid2182
  · exact Aux202LightWAt1888t2302Part18.paid2184
  · exact Aux202LightWAt1888t2302Part18.paid2186
  · exact Aux202LightWAt1888t2302Part18.paid2188
  · exact Aux202LightWAt1888t2302Part18.paid2190
  · exact Aux202LightWAt1888t2302Part19.paid2192
  · exact Aux202LightWAt1888t2302Part19.paid2194
  · exact Aux202LightWAt1888t2302Part19.paid2196
  · exact Aux202LightWAt1888t2302Part19.paid2198
  · exact Aux202LightWAt1888t2302Part19.paid2200
  · exact Aux202LightWAt1888t2302Part19.paid2202
  · exact Aux202LightWAt1888t2302Part19.paid2204
  · exact Aux202LightWAt1888t2302Part19.paid2206
  · exact Aux202LightWAt1888t2302Part20.paid2208
  · exact Aux202LightWAt1888t2302Part20.paid2210
  · exact Aux202LightWAt1888t2302Part20.paid2212
  · exact Aux202LightWAt1888t2302Part20.paid2214
theorem block666 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 666 ≤ i) (hi : i < 684) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part20.paid2216
  · exact Aux202LightWAt1888t2302Part20.paid2218
  · exact Aux202LightWAt1888t2302Part20.paid2220
  · exact Aux202LightWAt1888t2302Part20.paid2222
  · exact Aux202LightWAt1888t2302Part21.paid2224
  · exact Aux202LightWAt1888t2302Part21.paid2226
  · exact Aux202LightWAt1888t2302Part21.paid2228
  · exact Aux202LightWAt1888t2302Part21.paid2230
  · exact Aux202LightWAt1888t2302Part21.paid2232
  · exact Aux202LightWAt1888t2302Part21.paid2234
  · exact Aux202LightWAt1888t2302Part21.paid2236
  · exact Aux202LightWAt1888t2302Part21.paid2238
  · exact Aux202LightWAt1888t2302Part22.paid2240
  · exact Aux202LightWAt1888t2302Part22.paid2242
  · exact Aux202LightWAt1888t2302Part22.paid2244
  · exact Aux202LightWAt1888t2302Part22.paid2246
  · exact Aux202LightWAt1888t2302Part22.paid2248
  · exact Aux202LightWAt1888t2302Part22.paid2250
theorem block684 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 684 ≤ i) (hi : i < 702) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part22.paid2252
  · exact Aux202LightWAt1888t2302Part22.paid2254
  · exact Aux202LightWAt1888t2302Part23.paid2256
  · exact Aux202LightWAt1888t2302Part23.paid2258
  · exact Aux202LightWAt1888t2302Part23.paid2260
  · exact Aux202LightWAt1888t2302Part23.paid2262
  · exact Aux202LightWAt1888t2302Part23.paid2264
  · exact Aux202LightWAt1888t2302Part23.paid2266
  · exact Aux202LightWAt1888t2302Part23.paid2268
  · exact Aux202LightWAt1888t2302Part23.paid2270
  · exact Aux202LightWAt1888t2302Part24.paid2272
  · exact Aux202LightWAt1888t2302Part24.paid2274
  · exact Aux202LightWAt1888t2302Part24.paid2276
  · exact Aux202LightWAt1888t2302Part24.paid2278
  · exact Aux202LightWAt1888t2302Part24.paid2280
  · exact Aux202LightWAt1888t2302Part24.paid2282
  · exact Aux202LightWAt1888t2302Part24.paid2284
  · exact Aux202LightWAt1888t2302Part24.paid2286
theorem block702 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 702 ≤ i) (hi : i < 710) :
    PrimeHeightJob Aux202.row Aux202.job (Aux202.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux202LightWAt1888t2302Part25.paid2288
  · exact Aux202LightWAt1888t2302Part25.paid2290
  · exact Aux202LightWAt1888t2302Part25.paid2292
  · exact Aux202LightWAt1888t2302Part25.paid2294
  · exact Aux202LightWAt1888t2302Part25.paid2296
  · exact Aux202LightWAt1888t2302Part25.paid2298
  · exact Aux202LightWAt1888t2302Part25.paid2300
  · exact Aux202LightWAt1888t2302Part25.paid2302
end ClosedCusp.Aux202Funding
end

-- SmoothPrices.MiddleAux.R202.Complete
section
namespace ClosedCusp.Aux202Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux202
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
  Aux202.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding23.credit pe) (by decide +kernel) NativeFunding23.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (204:ℚ) at ht
  have e : 204=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux202Funding
namespace ClosedCusp.Aux202Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 202 203 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux202Funding
end
