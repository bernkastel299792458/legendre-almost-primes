import S8.MiddleRows.Wheel1399
import S8.MiddleRows.R205.B00
import S8.MiddleRows.R205.B12
import S8.MiddleRows.R205.B13
import S8.MiddleRows.R205.B14
import S8.MiddleRows.R205.B15
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R205.Wheel01
section
section
namespace ClosedCusp.Aux205LightWAt1896t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At205To206Span6 Aux205WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1992
def C1992 : List (ℕ×ℕ) := [(245057,29483),(246634,29799),(249282,29991),(251206,30313),(253909,30547),(257320,30876),(259800,31291),(262767,31592),(266431,31953),(270644,32398),(275141,32911),(275706,33006)]
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1318944758225000000 284829000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1399.wheel.CapTable C1992 := SumWheel293.capDivisor _ (by decide +kernel) C1992 [(404,624),(112,404),(40,405),(118,405),(83,406),(28,407),(128,407),(112,408),(93,409),(71,410),(85,411),(110,411)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
private def C1994p0q : List (ℕ×ℕ) := [(245,27578),(284,27695),(311,27817),(308,27954),(388,28103),(383,28262),(424,28454),(457,28637),(506,28848),(529,29070),(580,29318),(602,29576),(659,29848),(652,30148),(749,30431),(0,30777)]
private def C1994p0 := absTableU 4 56781 C1994p0q
private theorem C1994p0Bound : p1399.wheel.CapTable C1994p0 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 56781 C1994p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
private def C1994p1q : List (ℕ×ℕ) := [(0,30958)]
private def C1994p1 := absTableU 4 64297 C1994p1q
private theorem C1994p1Bound : p1399.wheel.CapTable C1994p1 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 64297 C1994p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
def C1994 : List (ℕ×ℕ) := (C1994p0++C1994p1)
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1314463394449000000 284175000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1399.wheel.CapTable C1994 := (PhysicalCap.append C1994p0Bound C1994p1Bound)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
private def C1996p0q : List (ℕ×ℕ) := [(208,25840),(246,25932),(288,26055),(318,26186),(353,26330),(375,26488),(392,26658),(430,26841),(474,27038),(498,27250),(522,27481),(599,27723),(657,27970),(671,28275),(748,28590),(0,28913)]
private def C1996p0 := absTableU 4 52966 C1996p0q
private theorem C1996p0Bound : p1399.wheel.CapTable C1996p0 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 52966 C1996p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
private def C1996p1q : List (ℕ×ℕ) := [(0,29021)]
private def C1996p1 := absTableU 4 59979 C1996p1q
private theorem C1996p1Bound : p1399.wheel.CapTable C1996p1 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 59979 C1996p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
def C1996 : List (ℕ×ℕ) := (C1996p0++C1996p1)
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1312303082932000000 283524000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1399.wheel.CapTable C1996 := (PhysicalCap.append C1996p0Bound C1996p1Bound)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
private def C1998p0q : List (ℕ×ℕ) := [(231,24237),(231,24341),(246,24451),(269,24563),(308,24682),(305,24821),(354,24965),(394,25126),(429,25301),(416,25495),(516,25687),(518,25913),(542,26166),(540,26410),(630,26650),(0,26939)]
private def C1998p0 := absTableU 4 49427 C1998p0q
private theorem C1998p0Bound : p1399.wheel.CapTable C1998p0 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 49427 C1998p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
private def C1998p1q : List (ℕ×ℕ) := [(0,27202)]
private def C1998p1 := absTableU 4 55950 C1998p1q
private theorem C1998p1Bound : p1399.wheel.CapTable C1998p1 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 55950 C1998p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
def C1998 : List (ℕ×ℕ) := (C1998p0++C1998p1)
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1309697401857000000 282874000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1399.wheel.CapTable C1998 := (PhysicalCap.append C1998p0Bound C1998p1Bound)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2000
def qs2000 : List (ℕ×ℕ) := [(252,22717),(255,22833),(281,22948),(293,23080),(349,23210),(344,23366),(359,23540),(381,23702),(434,23889),(452,24081),(502,24286),(503,24519),(588,24750),(648,25012),(404,25308),(0,25489)]
def C2000 := absTableU 4 46133 qs2000
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1307663987657000000 282227000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1399.wheel.CapTable C2000 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 46133 qs2000 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
def qs2002 : List (ℕ×ℕ) := [(202,21324),(213,21427),(242,21522),(269,21638),(271,21758),(319,21895),(345,22025),(374,22189),(436,22362),(427,22548),(467,22757),(498,22963),(530,23190),(552,23433),(423,23693),(0,23906)]
def C2002 := absTableU 4 43104 qs2002
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1305112389370000000 281582000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1399.wheel.CapTable C2002 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 43104 qs2002 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2004
private def C2004p0q : List (ℕ×ℕ) := [(170,19976),(214,20054),(211,20150),(235,20253),(280,20356),(298,20487),(310,20627),(341,20771),(356,20933),(353,21099),(381,21267),(419,21449),(472,21641),(460,21858),(549,22065),(0,22320)]
private def C2004p0 := absTableU 4 40191 C2004p0q
private theorem C2004p0Bound : p1399.wheel.CapTable C2004p0 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 40191 C2004p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
private def C2004p1q : List (ℕ×ℕ) := [(0,22395)]
private def C2004p1 := absTableU 4 45417 C2004p1q
private theorem C2004p1Bound : p1399.wheel.CapTable C2004p1 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 45417 C2004p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
def C2004 : List (ℕ×ℕ) := (C2004p0++C2004p1)
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1302102705344000000 280938000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1399.wheel.CapTable C2004 := (PhysicalCap.append C2004p0Bound C2004p1Bound)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
def qs2006 : List (ℕ×ℕ) := [(176,18743),(210,18838),(196,18939),(241,19040),(267,19141),(276,19264),(278,19399),(322,19534),(375,19678),(409,19835),(419,20030),(458,20234),(486,20436),(529,20661),(150,20916),(0,20980)]
def C2006 := absTableU 4 37560 qs2006
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1299867990503000000 280296000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1399.wheel.CapTable C2006 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 37560 qs2006 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux205LightWAt1896t2302Part6
end
section
namespace ClosedCusp.Aux205LightWAt1896t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At205To206Span6 Aux205WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2008
def qs2008 : List (ℕ×ℕ) := [(156,17565),(157,17651),(194,17723),(236,17804),(228,17915),(278,18029),(297,18150),(300,18290),(335,18441),(367,18592),(367,18762),(391,18943),(443,19123),(454,19324),(278,19544),(0,19675)]
def C2008 := absTableU 4 35025 qs2008
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1296968730785000000 279657000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1399.wheel.CapTable C2008 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 35025 qs2008 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
def qs2010 : List (ℕ×ℕ) := [(165,16478),(204,16555),(199,16639),(205,16743),(226,16840),(257,16950),(273,17064),(307,17195),(318,17333),(327,17488),(388,17643),(426,17814),(445,18016),(439,18218),(0,18434)]
def C2010 := absTableU 4 32674 qs2010
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1294752074710000000 279019000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1399.wheel.CapTable C2010 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 32674 qs2010 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
def qs2012 : List (ℕ×ℕ) := [(180,15456),(179,15542),(192,15629),(213,15724),(215,15823),(242,15931),(258,16045),(289,16168),(327,16297),(356,16448),(380,16613),(413,16797),(378,16990),(239,17173),(0,17275)]
def C2012 := absTableU 4 30516 qs2012
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1292642087907000000 278383000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1399.wheel.CapTable C2012 := QuotientTable.certify_fast p1399 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1399 30516 qs2012 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
def qs2014 : List (ℕ×ℕ) := [(325,14419),(321,14491),(344,14571),(387,14648),(386,14741),(461,14840),(464,14941),(527,15055),(548,15177),(580,15311),(600,15446),(688,15590),(729,15749),(719,15916),(160,16098),(0,16129)]
def C2014 := absTableU 2 56907 qs2014
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1283595291843000000 277750000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1399.wheel.CapTable C2014 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 56907 qs2014 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2016
def qs2016 : List (ℕ×ℕ) := [(350,13526),(343,13611),(349,13698),(382,13785),(399,13879),(449,13976),(490,14080),(537,14187),(605,14320),(636,14459),(659,14610),(709,14775),(753,14931),(0,15114)]
def C2016 := absTableU 2 53178 qs2016
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1281486112274000000 277118000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1399.wheel.CapTable C2016 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 53178 qs2016 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
def qs2018 : List (ℕ×ℕ) := [(258,12675),(293,12736),(316,12800),(360,12878),(410,12961),(431,13054),(438,13160),(479,13271),(551,13385),(571,13506),(630,13647),(631,13797),(706,13959),(191,14116),(0,14160)]
def C2018 := absTableU 2 49553 qs2018
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1278016445872000000 276488000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1399.wheel.CapTable C2018 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 49553 qs2018 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
def qs2020 : List (ℕ×ℕ) := [(207,11891),(268,11949),(275,12014),(324,12080),(334,12152),(383,12237),(409,12326),(427,12425),(502,12530),(555,12641),(598,12771),(629,12909),(702,13056),(177,13232),(0,13276)]
def C2020 := absTableU 2 46278 qs2020
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1275891443741000000 275860000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1399.wheel.CapTable C2020 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 46278 qs2020 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
def qs2022 : List (ℕ×ℕ) := [(263,11147),(260,11206),(290,11270),(287,11342),(323,11415),(362,11494),(394,11577),(437,11669),(449,11774),(488,11882),(507,12005),(536,12127),(577,12254),(238,12391),(0,12451)]
def C2022 := absTableU 2 43159 qs2022
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1272855207821000000 275234000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1399.wheel.CapTable C2022 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 43159 qs2022 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux205LightWAt1896t2302Part7
end
section
namespace ClosedCusp.Aux205LightWAt1896t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At205To206Span6 Aux205WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2024
def qs2024 : List (ℕ×ℕ) := [(273,10454),(258,10518),(274,10582),(311,10655),(336,10729),(339,10811),(395,10895),(413,10987),(470,11089),(516,11198),(512,11319),(486,11454),(420,11565),(0,11665)]
def C2024 := absTableU 2 40305 qs2024
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1270160565479000000 274609000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1399.wheel.CapTable C2024 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 40305 qs2024 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
def qs2026 : List (ℕ×ℕ) := [(211,9797),(207,9846),(241,9901),(238,9959),(270,10020),(330,10085),(346,10155),(354,10241),(394,10333),(444,10423),(469,10530),(483,10647),(515,10769),(185,10892),(0,10935)]
def C2026 := absTableU 2 37576 qs2026
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1266549008551000000 273987000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1399.wheel.CapTable C2026 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 37576 qs2026 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
def qs2028 : List (ℕ×ℕ) := [(190,9191),(210,9233),(206,9287),(232,9333),(255,9397),(285,9454),(294,9527),(333,9597),(373,9680),(421,9761),(452,9863),(464,9978),(519,10093),(130,10217),(0,10243)]
def C2028 := absTableU 2 35059 qs2028
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1264085586130000000 273366000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p1399.wheel.CapTable C2028 := QuotientTable.certify_fast p1399 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1399 35059 qs2028 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1399 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1399.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
def qs2030 : List (ℕ×ℕ) := [(233,8624),(268,8675),(272,8735),(272,8808),(278,8881),(312,8953),(346,9026),(362,9110),(429,9199),(425,9297),(488,9411),(351,9525),(0,9613)]
def C2030 := absTableU 2 32740 qs2030
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1262033587688000000 272748000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p113.wheel.CapTable C2030 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32740 qs2030 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
def qs2032 : List (ℕ×ℕ) := [(176,8080),(205,8128),(241,8177),(248,8229),(257,8298),(273,8362),(300,8432),(328,8505),(364,8584),(387,8673),(401,8765),(374,8873),(187,8972),(0,9015)]
def C2032 := absTableU 2 30563 qs2032
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1257927964670000000 272131000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p113.wheel.CapTable C2032 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30563 qs2032 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
def qs2034 : List (ℕ×ℕ) := [(75,7556),(7,7576),(62,7578),(6,7596),(62,7600),(4,7613),(39,7615),(14,7623),(11,7629),(7,7632),(6,7635),(19,7639),(27,7645),(7,7650),(5,7651),(11,7653),(6,7655),(14,7658),(28,7663),(18,7664),(4,7667),(14,7670),(6,7674),(9,7676),(7,7677),(10,7681),(18,7684),(13,7690),(10,7694),(11,7696),(7,7698),(7,7699),(8,7701),(31,7705),(11,7713),(2,7715),(2,7716),(36,7717),(23,7724),(3,7730),(1,7732),(3,7733),(28,7735),(2,7736),(6,7737),(2,7739),(3,7741),(13,7743),(13,7747),(2,7751),(5,7752),(7,7755),(22,7758),(33,7763),(0,7766),(17,7767),(3,7771),(2,7772),(4,7773),(8,7777),(3,7781),(11,7783),(13,7785),(6,7789),(5,7791),(7,7793),(0,7794),(15,7795),(0,7797),(12,7798),(8,7800),(14,7802),(13,7804),(0,7807),(4,7808),(6,7809),(8,7812),(7,7816),(23,7821),(8,7825),(0,7826),(1,7827),(6,7828),(7,7829),(6,7831),(22,7833),(8,7835),(0,7837),(6,7838),(14,7839),(4,7842),(4,7844),(20,7847),(1,7850),(7,7851),(8,7852),(15,7854),(3,7856),(0,7857),(1,7858),(2,7859),(16,7862),(18,7864),(5,7869),(4,7872),(3,7873),(0,7874),(2,7875),(13,7876),(11,7879),(2,7882),(0,7883),(23,7884),(2,7887),(4,7888),(2,7890),(0,7891),(7,7892),(2,7894),(12,7896),(16,7899),(0,7902),(1,7903),(12,7904),(5,7905),(1,7907),(3,7908),(13,7909),(11,7913),(5,7917),(1,7918),(12,7919),(6,7923),(1,7924),(3,7925),(19,7927),(3,7928),(2,7929),(2,7930),(1,7931),(32,7932),(20,7937),(0,7940),(9,7941),(1,7944),(27,7945),(4,7948),(4,7950),(5,7954),(8,7955),(8,7957),(5,7961),(1,7964),(25,7965),(3,7968),(10,7970),(17,7974),(1,7977),(6,7978),(2,7980),(1,7982),(14,7983),(11,7987),(22,7990),(1,7996),(22,7997),(4,8000),(6,8003),(4,8005),(2,8007),(4,8009),(2,8011),(28,8013),(12,8017),(1,8020),(7,8021),(19,8022),(20,8027),(10,8031),(15,8033),(22,8039),(5,8043),(11,8046),(8,8049),(2,8052),(3,8053),(37,8055),(9,8060),(1,8061),(8,8062),(2,8063),(17,8064),(0,8066),(12,8067),(0,8073),(53,8074),(8,8087),(9,8087),(2,8091),(1,8094),(3,8095),(7,8096),(4,8098),(6,8100),(2,8102),(4,8104),(19,8106),(19,8110),(2,8118),(0,8119),(13,8120),(18,8120),(1,8124),(0,8125),(17,8126),(11,8130),(1,8134),(15,8135),(1,8138),(14,8139),(11,8145),(10,8148),(7,8150),(14,8151),(31,8153),(1,8157),(16,8158),(2,8162),(13,8163),(3,8167),(19,8169),(3,8174),(12,8175),(45,8177),(9,8183),(29,8184),(13,8192),(47,8195),(1,8205),(1,8206),(7,8208),(30,8210),(6,8213),(15,8215),(14,8222),(4,8227),(14,8230),(29,8232),(45,8242),(12,8253),(12,8257),(30,8262),(16,8270),(54,8273),(7,8288),(22,8289),(29,8296),(13,8307),(26,8309),(8,8315),(77,8318),(3,8338),(11,8339),(34,8342),(41,8348),(26,8363),(59,8370),(31,8382),(10,8392),(103,8395),(42,8420),(61,8434),(0,8450)]
private def wheel2034At0Qs : List (ℕ×ℕ) := [(75,7556),(7,7576),(62,7578),(6,7596),(62,7600),(4,7613),(39,7615),(14,7623),(11,7629),(7,7632),(6,7635),(19,7639),(27,7645),(7,7650),(5,7651),(11,7653)]
private def wheel2034At0Caps := absTableU 2 28428 wheel2034At0Qs
private theorem wheel2034At0 : p109.wheel.CapTable wheel2034At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28428 wheel2034At0Qs (by decide +kernel)
private def wheel2034At16Qs : List (ℕ×ℕ) := [(6,7655),(14,7658),(28,7663),(18,7664),(4,7667),(14,7670),(6,7674),(9,7676),(7,7677),(10,7681),(18,7684),(13,7690),(10,7694),(11,7696),(7,7698),(7,7699)]
private def wheel2034At16Caps := absTableU 2 28806 wheel2034At16Qs
private theorem wheel2034At16 : p109.wheel.CapTable wheel2034At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28806 wheel2034At16Qs (by decide +kernel)
private def wheel2034At32Qs : List (ℕ×ℕ) := [(8,7701),(31,7705),(11,7713),(2,7715),(2,7716),(36,7717),(23,7724),(3,7730),(1,7732),(3,7733),(28,7735),(2,7736),(6,7737),(2,7739),(3,7741),(13,7743)]
private def wheel2034At32Caps := absTableU 2 29004 wheel2034At32Qs
private theorem wheel2034At32 : p109.wheel.CapTable wheel2034At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29004 wheel2034At32Qs (by decide +kernel)
private def wheel2034At48Qs : List (ℕ×ℕ) := [(13,7747),(2,7751),(5,7752),(7,7755),(22,7758),(33,7763),(0,7766),(17,7767),(3,7771),(2,7772),(4,7773),(8,7777),(3,7781),(11,7783),(13,7785),(6,7789)]
private def wheel2034At48Caps := absTableU 2 29194 wheel2034At48Qs
private theorem wheel2034At48 : p109.wheel.CapTable wheel2034At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29194 wheel2034At48Qs (by decide +kernel)
private def wheel2034At64Qs : List (ℕ×ℕ) := [(5,7791),(7,7793),(0,7794),(15,7795),(0,7797),(12,7798),(8,7800),(14,7802),(13,7804),(0,7807),(4,7808),(6,7809),(8,7812),(7,7816),(23,7821),(8,7825)]
private def wheel2034At64Caps := absTableU 2 29359 wheel2034At64Qs
private theorem wheel2034At64 : p109.wheel.CapTable wheel2034At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29359 wheel2034At64Qs (by decide +kernel)
private def wheel2034At80Qs : List (ℕ×ℕ) := [(0,7826),(1,7827),(6,7828),(7,7829),(6,7831),(22,7833),(8,7835),(0,7837),(6,7838),(14,7839),(4,7842),(4,7844),(20,7847),(1,7850),(7,7851),(8,7852)]
private def wheel2034At80Caps := absTableU 2 29505 wheel2034At80Qs
private theorem wheel2034At80 : p109.wheel.CapTable wheel2034At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29505 wheel2034At80Qs (by decide +kernel)
private def wheel2034At96Qs : List (ℕ×ℕ) := [(15,7854),(3,7856),(0,7857),(1,7858),(2,7859),(16,7862),(18,7864),(5,7869),(4,7872),(3,7873),(0,7874),(2,7875),(13,7876),(11,7879),(2,7882),(0,7883)]
private def wheel2034At96Caps := absTableU 2 29635 wheel2034At96Qs
private theorem wheel2034At96 : p109.wheel.CapTable wheel2034At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29635 wheel2034At96Qs (by decide +kernel)
private def wheel2034At112Qs : List (ℕ×ℕ) := [(23,7884),(2,7887),(4,7888),(2,7890),(0,7891),(7,7892),(2,7894),(12,7896),(16,7899),(0,7902),(1,7903),(12,7904),(5,7905),(1,7907),(3,7908),(13,7909)]
private def wheel2034At112Caps := absTableU 2 29746 wheel2034At112Qs
private theorem wheel2034At112 : p109.wheel.CapTable wheel2034At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29746 wheel2034At112Qs (by decide +kernel)
private def wheel2034At128Qs : List (ℕ×ℕ) := [(11,7913),(5,7917),(1,7918),(12,7919),(6,7923),(1,7924),(3,7925),(19,7927),(3,7928),(2,7929),(2,7930),(1,7931),(32,7932),(20,7937),(0,7940),(9,7941)]
private def wheel2034At128Caps := absTableU 2 29865 wheel2034At128Qs
private theorem wheel2034At128 : p109.wheel.CapTable wheel2034At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29865 wheel2034At128Qs (by decide +kernel)
private def wheel2034At144Qs : List (ℕ×ℕ) := [(1,7944),(27,7945),(4,7948),(4,7950),(5,7954),(8,7955),(8,7957),(5,7961),(1,7964),(25,7965),(3,7968),(10,7970),(17,7974),(1,7977),(6,7978),(2,7980)]
private def wheel2034At144Caps := absTableU 2 30008 wheel2034At144Qs
private theorem wheel2034At144 : p109.wheel.CapTable wheel2034At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30008 wheel2034At144Qs (by decide +kernel)
private def wheel2034At160Qs : List (ℕ×ℕ) := [(1,7982),(14,7983),(11,7987),(22,7990),(1,7996),(22,7997),(4,8000),(6,8003),(4,8005),(2,8007),(4,8009),(2,8011),(28,8013),(12,8017),(1,8020),(7,8021)]
private def wheel2034At160Caps := absTableU 2 30151 wheel2034At160Qs
private theorem wheel2034At160 : p109.wheel.CapTable wheel2034At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30151 wheel2034At160Qs (by decide +kernel)
private def wheel2034At176Qs : List (ℕ×ℕ) := [(19,8022),(20,8027),(10,8031),(15,8033),(22,8039),(5,8043),(11,8046),(8,8049),(2,8052),(3,8053),(37,8055),(9,8060),(1,8061),(8,8062),(2,8063),(17,8064)]
private def wheel2034At176Caps := absTableU 2 30308 wheel2034At176Qs
private theorem wheel2034At176 : p109.wheel.CapTable wheel2034At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30308 wheel2034At176Qs (by decide +kernel)
private def wheel2034At192Qs : List (ℕ×ℕ) := [(0,8066),(12,8067),(0,8073),(53,8074),(8,8087),(9,8087),(2,8091),(1,8094),(3,8095),(7,8096),(4,8098),(6,8100),(2,8102),(4,8104),(19,8106),(19,8110)]
private def wheel2034At192Caps := absTableU 2 30513 wheel2034At192Qs
private theorem wheel2034At192 : p109.wheel.CapTable wheel2034At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30513 wheel2034At192Qs (by decide +kernel)
private def wheel2034At208Qs : List (ℕ×ℕ) := [(2,8118),(0,8119),(13,8120),(18,8120),(1,8124),(0,8125),(17,8126),(11,8130),(1,8134),(15,8135),(1,8138),(14,8139),(11,8145),(10,8148),(7,8150),(14,8151)]
private def wheel2034At208Caps := absTableU 2 30678 wheel2034At208Qs
private theorem wheel2034At208 : p109.wheel.CapTable wheel2034At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30678 wheel2034At208Qs (by decide +kernel)
private def wheel2034At224Qs : List (ℕ×ℕ) := [(31,8153),(1,8157),(16,8158),(2,8162),(13,8163),(3,8167),(19,8169),(3,8174),(12,8175),(45,8177),(9,8183),(29,8184),(13,8192),(47,8195),(1,8205),(1,8206)]
private def wheel2034At224Caps := absTableU 2 30829 wheel2034At224Qs
private theorem wheel2034At224 : p109.wheel.CapTable wheel2034At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30829 wheel2034At224Qs (by decide +kernel)
private def wheel2034At240Qs : List (ℕ×ℕ) := [(7,8208),(30,8210),(6,8213),(15,8215),(14,8222),(4,8227),(14,8230),(29,8232),(45,8242),(12,8253),(12,8257),(30,8262),(16,8270),(54,8273),(7,8288),(22,8289)]
private def wheel2034At240Caps := absTableU 2 31090 wheel2034At240Qs
private theorem wheel2034At240 : p109.wheel.CapTable wheel2034At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31090 wheel2034At240Qs (by decide +kernel)
private def wheel2034At256Qs : List (ℕ×ℕ) := [(29,8296),(13,8307),(26,8309),(8,8315),(77,8318),(3,8338),(11,8339),(34,8342),(41,8348),(26,8363),(59,8370),(31,8382),(10,8392),(103,8395),(42,8420),(61,8434)]
private def wheel2034At256Caps := absTableU 2 31423 wheel2034At256Qs
private theorem wheel2034At256 : p109.wheel.CapTable wheel2034At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31423 wheel2034At256Qs (by decide +kernel)
private def wheel2034At272Qs : List (ℕ×ℕ) := [(0,8450)]
private def wheel2034At272Caps := absTableU 2 32013 wheel2034At272Qs
private theorem wheel2034At272 : p109.wheel.CapTable wheel2034At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 32013 wheel2034At272Qs (by decide +kernel)
def C2034 : List (ℕ×ℕ) := [wheel2034At0Caps,wheel2034At16Caps,wheel2034At32Caps,wheel2034At48Caps,wheel2034At64Caps,wheel2034At80Caps,wheel2034At96Caps,wheel2034At112Caps,wheel2034At128Caps,wheel2034At144Caps,wheel2034At160Caps,wheel2034At176Caps,wheel2034At192Caps,wheel2034At208Caps,wheel2034At224Caps,wheel2034At240Caps,wheel2034At256Caps,wheel2034At272Caps].flatten
private theorem caps2034 : p109.wheel.CapTable C2034 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2034At272 item hit
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1245108843235000000 271516000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p109.wheel.CapTable C2034 := caps2034
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(82,7091),(80,7112),(2,7132),(64,7134),(7,7152),(1,7153),(11,7154),(45,7157),(14,7170),(1,7174),(20,7175),(28,7179),(1,7186),(28,7188),(23,7195),(27,7202),(1,7203),(6,7204),(2,7207),(17,7208),(20,7216),(23,7217),(5,7225),(3,7227),(6,7228),(3,7231),(4,7232),(10,7233),(14,7237),(10,7242),(4,7244),(8,7247),(23,7248),(5,7250),(12,7253),(16,7254),(4,7256),(7,7258),(26,7260),(1,7267),(6,7268),(1,7271),(0,7272),(1,7273),(25,7274),(3,7277),(2,7278),(30,7279),(13,7286),(2,7288),(12,7290),(2,7292),(18,7294),(14,7299),(9,7301),(15,7303),(3,7307),(16,7309),(9,7312),(9,7317),(0,7320),(1,7322),(12,7323),(6,7324),(1,7326),(4,7328),(25,7329),(4,7332),(13,7333),(11,7338),(2,7342),(0,7343),(8,7344),(5,7348),(1,7349),(2,7350),(3,7351),(4,7353),(6,7355),(17,7356),(1,7361),(5,7362),(19,7363),(6,7364),(27,7365),(1,7370),(27,7371),(11,7375),(1,7376),(6,7377),(3,7380),(10,7381),(8,7386),(2,7387),(4,7389),(18,7390),(27,7394),(3,7401),(0,7403),(6,7404),(4,7405),(12,7408),(10,7409),(1,7410),(1,7412),(22,7413),(1,7416),(3,7418),(4,7420),(15,7422),(6,7428),(4,7429),(9,7431),(10,7432),(3,7434),(43,7435),(14,7442),(8,7445),(6,7446),(4,7448),(7,7450),(15,7451),(4,7455),(15,7456),(10,7461),(1,7463),(6,7464),(4,7465),(3,7467),(18,7468),(1,7472),(23,7473),(36,7481),(7,7488),(6,7490),(4,7492),(15,7495),(17,7497),(7,7498),(6,7500),(5,7502),(10,7507),(2,7510),(2,7511),(2,7512),(3,7514),(54,7515),(4,7528),(14,7529),(13,7533),(6,7537),(14,7539),(8,7542),(8,7545),(14,7546),(2,7549),(30,7550),(10,7557),(3,7560),(6,7560),(2,7562),(9,7563),(5,7567),(46,7568),(15,7580),(3,7586),(0,7587),(2,7588),(7,7589),(1,7592),(19,7593),(0,7596),(51,7597),(1,7609),(25,7610),(11,7617),(11,7618),(20,7619),(3,7627),(8,7629),(2,7631),(5,7632),(6,7635),(7,7637),(6,7642),(27,7644),(4,7648),(12,7649),(24,7652),(5,7659),(5,7661),(47,7663),(1,7667),(30,7669),(5,7677),(1,7678),(24,7679),(23,7686),(9,7695),(19,7696),(6,7699),(34,7701),(18,7710),(2,7715),(2,7716),(34,7717),(28,7723),(6,7731),(44,7735),(10,7742),(1,7746),(18,7747),(1,7752),(6,7754),(50,7756),(15,7765),(26,7769),(50,7778),(16,7793),(7,7796),(0,7797),(16,7798),(69,7801),(26,7824),(47,7826),(19,7835),(16,7841),(78,7844),(93,7863),(2,7885),(95,7887),(0,7913)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(82,7091),(80,7112),(2,7132),(64,7134),(7,7152),(1,7153),(11,7154),(45,7157),(14,7170),(1,7174),(20,7175),(28,7179),(1,7186),(28,7188),(23,7195),(27,7202)]
private def wheel2036At0Caps := absTableU 2 26536 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26536 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(1,7203),(6,7204),(2,7207),(17,7208),(20,7216),(23,7217),(5,7225),(3,7227),(6,7228),(3,7231),(4,7232),(10,7233),(14,7237),(10,7242),(4,7244),(8,7247)]
private def wheel2036At16Caps := absTableU 2 26986 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26986 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(23,7248),(5,7250),(12,7253),(16,7254),(4,7256),(7,7258),(26,7260),(1,7267),(6,7268),(1,7271),(0,7272),(1,7273),(25,7274),(3,7277),(2,7278),(30,7279)]
private def wheel2036At32Caps := absTableU 2 27138 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27138 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(13,7286),(2,7288),(12,7290),(2,7292),(18,7294),(14,7299),(9,7301),(15,7303),(3,7307),(16,7309),(9,7312),(9,7317),(0,7320),(1,7322),(12,7323),(6,7324)]
private def wheel2036At48Caps := absTableU 2 27316 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27316 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(1,7326),(4,7328),(25,7329),(4,7332),(13,7333),(11,7338),(2,7342),(0,7343),(8,7344),(5,7348),(1,7349),(2,7350),(3,7351),(4,7353),(6,7355),(17,7356)]
private def wheel2036At64Caps := absTableU 2 27473 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27473 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(1,7361),(5,7362),(19,7363),(6,7364),(27,7365),(1,7370),(27,7371),(11,7375),(1,7376),(6,7377),(3,7380),(10,7381),(8,7386),(2,7387),(4,7389),(18,7390)]
private def wheel2036At80Caps := absTableU 2 27595 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27595 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(27,7394),(3,7401),(0,7403),(6,7404),(4,7405),(12,7408),(10,7409),(1,7410),(1,7412),(22,7413),(1,7416),(3,7418),(4,7420),(15,7422),(6,7428),(4,7429)]
private def wheel2036At96Caps := absTableU 2 27760 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27760 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(9,7431),(10,7432),(3,7434),(43,7435),(14,7442),(8,7445),(6,7446),(4,7448),(7,7450),(15,7451),(4,7455),(15,7456),(10,7461),(1,7463),(6,7464),(4,7465)]
private def wheel2036At112Caps := absTableU 2 27895 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27895 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(3,7467),(18,7468),(1,7472),(23,7473),(36,7481),(7,7488),(6,7490),(4,7492),(15,7495),(17,7497),(7,7498),(6,7500),(5,7502),(10,7507),(2,7510),(2,7511)]
private def wheel2036At128Caps := absTableU 2 28070 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28070 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(2,7512),(3,7514),(54,7515),(4,7528),(14,7529),(13,7533),(6,7537),(14,7539),(8,7542),(8,7545),(14,7546),(2,7549),(30,7550),(10,7557),(3,7560),(6,7560)]
private def wheel2036At144Caps := absTableU 2 28248 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28248 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(2,7562),(9,7563),(5,7567),(46,7568),(15,7580),(3,7586),(0,7587),(2,7588),(7,7589),(1,7592),(19,7593),(0,7596),(51,7597),(1,7609),(25,7610),(11,7617)]
private def wheel2036At160Caps := absTableU 2 28455 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28455 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(11,7618),(20,7619),(3,7627),(8,7629),(2,7631),(5,7632),(6,7635),(7,7637),(6,7642),(27,7644),(4,7648),(12,7649),(24,7652),(5,7659),(5,7661),(47,7663)]
private def wheel2036At176Caps := absTableU 2 28668 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28668 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(1,7667),(30,7669),(5,7677),(1,7678),(24,7679),(23,7686),(9,7695),(19,7696),(6,7699),(34,7701),(18,7710),(2,7715),(2,7716),(34,7717),(28,7723),(6,7731)]
private def wheel2036At192Caps := absTableU 2 28876 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28876 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(44,7735),(10,7742),(1,7746),(18,7747),(1,7752),(6,7754),(50,7756),(15,7765),(26,7769),(50,7778),(16,7793),(7,7796),(0,7797),(16,7798),(69,7801),(26,7824)]
private def wheel2036At208Caps := absTableU 2 29134 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29134 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(47,7826),(19,7835),(16,7841),(78,7844),(93,7863),(2,7885),(95,7887),(0,7913)]
private def wheel2036At224Caps := absTableU 2 29505 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29505 wheel2036At224Qs (by decide +kernel)
def C2036 : List (ℕ×ℕ) := [wheel2036At0Caps,wheel2036At16Caps,wheel2036At32Caps,wheel2036At48Caps,wheel2036At64Caps,wheel2036At80Caps,wheel2036At96Caps,wheel2036At112Caps,wheel2036At128Caps,wheel2036At144Caps,wheel2036At160Caps,wheel2036At176Caps,wheel2036At192Caps,wheel2036At208Caps,wheel2036At224Caps].flatten
private theorem caps2036 : p109.wheel.CapTable C2036 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1242920827725000000 270903000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(82,6655),(15,6674),(66,6679),(19,6693),(29,6699),(26,6705),(24,6713),(28,6719),(21,6727),(25,6732),(30,6737),(16,6747),(14,6752),(18,6757),(18,6765),(1,6771),(20,6772),(2,6774),(10,6776),(30,6780),(1,6787),(19,6788),(7,6791),(17,6795),(1,6800),(2,6801),(9,6802),(14,6805),(4,6809),(20,6811),(24,6815),(4,6822),(0,6823),(8,6824),(9,6827),(4,6830),(5,6831),(8,6833),(4,6835),(4,6837),(1,6839),(8,6840),(3,6841),(2,6843),(14,6844),(2,6849),(3,6850),(0,6851),(4,6852),(1,6854),(15,6855),(14,6856),(11,6859),(47,6862),(8,6867),(0,6869),(0,6870),(16,6871),(16,6874),(3,6877),(21,6878),(6,6883),(5,6884),(15,6886),(4,6888),(3,6890),(1,6891),(17,6892),(8,6896),(14,6902),(2,6905),(3,6906),(1,6907),(5,6908),(0,6910),(1,6911),(5,6912),(5,6915),(0,6917),(35,6918),(20,6922),(11,6925),(5,6927),(5,6929),(7,6930),(12,6931),(4,6936),(0,6937),(22,6938),(9,6944),(10,6946),(14,6948),(0,6950),(11,6951),(6,6954),(0,6958),(16,6959),(3,6962),(18,6964),(1,6966),(27,6967),(35,6974),(2,6978),(2,6979),(13,6981),(0,6983),(4,6984),(1,6985),(2,6986),(3,6987),(25,6989),(22,6996),(6,6998),(9,7000),(11,7002),(7,7004),(1,7007),(12,7008),(29,7011),(16,7022),(14,7026),(5,7028),(1,7032),(2,7033),(8,7034),(15,7036),(10,7039),(8,7041),(1,7046),(18,7047),(25,7050),(6,7057),(41,7059),(3,7072),(6,7073),(1,7074),(7,7075),(4,7078),(15,7079),(31,7082),(9,7086),(9,7088),(3,7091),(1,7094),(32,7095),(13,7097),(5,7103),(15,7105),(7,7109),(8,7112),(14,7113),(1,7117),(10,7118),(43,7122),(7,7132),(5,7136),(27,7138),(4,7141),(2,7142),(10,7144),(4,7149),(33,7151),(2,7159),(7,7160),(11,7164),(6,7167),(34,7169),(8,7177),(11,7179),(0,7182),(2,7183),(16,7184),(14,7189),(6,7191),(16,7193),(5,7197),(20,7199),(26,7203),(8,7209),(30,7215),(1,7218),(6,7219),(11,7221),(10,7225),(3,7229),(21,7230),(49,7237),(17,7249),(36,7252),(7,7258),(17,7260),(5,7265),(14,7267),(53,7273),(7,7282),(10,7284),(25,7287),(37,7294),(14,7302),(9,7306),(19,7309),(17,7313),(49,7320),(39,7332),(20,7343),(3,7351),(23,7353),(88,7361),(86,7374),(0,7397),(0,7398),(89,7399),(0,7418)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(82,6655),(15,6674),(66,6679),(19,6693),(29,6699),(26,6705),(24,6713),(28,6719),(21,6727),(25,6732),(30,6737),(16,6747),(14,6752),(18,6757),(18,6765),(1,6771)]
private def wheel2038At0Caps := absTableU 2 24777 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24777 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(20,6772),(2,6774),(10,6776),(30,6780),(1,6787),(19,6788),(7,6791),(17,6795),(1,6800),(2,6801),(9,6802),(14,6805),(4,6809),(20,6811),(24,6815),(4,6822)]
private def wheel2038At16Caps := absTableU 2 25225 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25225 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(0,6823),(8,6824),(9,6827),(4,6830),(5,6831),(8,6833),(4,6835),(4,6837),(1,6839),(8,6840),(3,6841),(2,6843),(14,6844),(2,6849),(3,6850),(0,6851)]
private def wheel2038At32Caps := absTableU 2 25425 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25425 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(4,6852),(1,6854),(15,6855),(14,6856),(11,6859),(47,6862),(8,6867),(0,6869),(0,6870),(16,6871),(16,6874),(3,6877),(21,6878),(6,6883),(5,6884),(15,6886)]
private def wheel2038At48Caps := absTableU 2 25516 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25516 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(4,6888),(3,6890),(1,6891),(17,6892),(8,6896),(14,6902),(2,6905),(3,6906),(1,6907),(5,6908),(0,6910),(1,6911),(5,6912),(5,6915),(0,6917),(35,6918)]
private def wheel2038At64Caps := absTableU 2 25714 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25714 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(20,6922),(11,6925),(5,6927),(5,6929),(7,6930),(12,6931),(4,6936),(0,6937),(22,6938),(9,6944),(10,6946),(14,6948),(0,6950),(11,6951),(6,6954),(0,6958)]
private def wheel2038At80Caps := absTableU 2 25834 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25834 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(16,6959),(3,6962),(18,6964),(1,6966),(27,6967),(35,6974),(2,6978),(2,6979),(13,6981),(0,6983),(4,6984),(1,6985),(2,6986),(3,6987),(25,6989),(22,6996)]
private def wheel2038At96Caps := absTableU 2 25986 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25986 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(6,6998),(9,7000),(11,7002),(7,7004),(1,7007),(12,7008),(29,7011),(16,7022),(14,7026),(5,7028),(1,7032),(2,7033),(8,7034),(15,7036),(10,7039),(8,7041)]
private def wheel2038At112Caps := absTableU 2 26176 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26176 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(1,7046),(18,7047),(25,7050),(6,7057),(41,7059),(3,7072),(6,7073),(1,7074),(7,7075),(4,7078),(15,7079),(31,7082),(9,7086),(9,7088),(3,7091),(1,7094)]
private def wheel2038At128Caps := absTableU 2 26346 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26346 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(32,7095),(13,7097),(5,7103),(15,7105),(7,7109),(8,7112),(14,7113),(1,7117),(10,7118),(43,7122),(7,7132),(5,7136),(27,7138),(4,7141),(2,7142),(10,7144)]
private def wheel2038At144Caps := absTableU 2 26542 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26542 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(4,7149),(33,7151),(2,7159),(7,7160),(11,7164),(6,7167),(34,7169),(8,7177),(11,7179),(0,7182),(2,7183),(16,7184),(14,7189),(6,7191),(16,7193),(5,7197)]
private def wheel2038At160Caps := absTableU 2 26761 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26761 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(20,7199),(26,7203),(8,7209),(30,7215),(1,7218),(6,7219),(11,7221),(10,7225),(3,7229),(21,7230),(49,7237),(17,7249),(36,7252),(7,7258),(17,7260),(5,7265)]
private def wheel2038At176Caps := absTableU 2 26952 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26952 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(14,7267),(53,7273),(7,7282),(10,7284),(25,7287),(37,7294),(14,7302),(9,7306),(19,7309),(17,7313),(49,7320),(39,7332),(20,7343),(3,7351),(23,7353),(88,7361)]
private def wheel2038At192Caps := absTableU 2 27235 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27235 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(86,7374),(0,7397),(0,7398),(89,7399),(0,7418)]
private def wheel2038At208Caps := absTableU 2 27678 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27678 wheel2038At208Qs (by decide +kernel)
def C2038 : List (ℕ×ℕ) := [wheel2038At0Caps,wheel2038At16Caps,wheel2038At32Caps,wheel2038At48Caps,wheel2038At64Caps,wheel2038At80Caps,wheel2038At96Caps,wheel2038At112Caps,wheel2038At128Caps,wheel2038At144Caps,wheel2038At160Caps,wheel2038At176Caps,wheel2038At192Caps,wheel2038At208Caps].flatten
private theorem caps2038 : p109.wheel.CapTable C2038 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1240726085671000000 270292000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux205LightWAt1896t2302Part8
end
section
namespace ClosedCusp.Aux205LightWAt1896t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At205To206Span6 Aux205WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(44,6233),(15,6246),(33,6250),(10,6258),(50,6260),(11,6269),(5,6271),(42,6272),(22,6284),(8,6287),(29,6291),(12,6301),(22,6305),(8,6311),(8,6313),(26,6317),(5,6318),(19,6319),(9,6323),(5,6328),(20,6329),(16,6334),(8,6339),(0,6340),(16,6341),(36,6345),(10,6353),(5,6356),(2,6358),(0,6359),(7,6360),(0,6364),(40,6365),(12,6374),(1,6377),(5,6378),(18,6380),(1,6382),(12,6383),(7,6386),(5,6388),(14,6389),(0,6395),(32,6396),(5,6404),(9,6407),(14,6409),(4,6413),(25,6415),(1,6418),(3,6419),(12,6420),(15,6423),(7,6426),(5,6429),(1,6432),(14,6433),(5,6435),(27,6438),(16,6442),(4,6446),(18,6448),(2,6451),(2,6452),(9,6454),(17,6456),(8,6461),(5,6464),(6,6466),(2,6470),(4,6471),(17,6473),(3,6478),(24,6479),(2,6480),(8,6481),(6,6482),(5,6485),(4,6487),(1,6488),(4,6489),(4,6490),(16,6493),(3,6496),(1,6498),(1,6499),(2,6500),(7,6501),(20,6504),(0,6508),(1,6509),(3,6510),(10,6511),(2,6513),(6,6515),(1,6516),(0,6517),(4,6518),(4,6519),(3,6520),(10,6521),(10,6522),(1,6526),(1,6527),(1,6528),(2,6529),(2,6530),(8,6532),(7,6533),(1,6534),(2,6535),(11,6536),(12,6539),(8,6540),(0,6542),(2,6543),(6,6544),(7,6546),(5,6549),(11,6552),(11,6553),(14,6555),(1,6559),(15,6560),(8,6563),(11,6564),(1,6565),(2,6566),(1,6567),(7,6568),(4,6569),(0,6570),(29,6571),(2,6578),(10,6579),(3,6581),(1,6583),(5,6584),(5,6586),(9,6588),(13,6591),(15,6594),(1,6599),(3,6600),(7,6601),(8,6603),(3,6606),(12,6608),(1,6613),(1,6614),(45,6615),(2,6620),(1,6621),(2,6622),(6,6623),(9,6625),(1,6627),(7,6628),(12,6630),(1,6634),(2,6635),(9,6636),(9,6639),(24,6641),(2,6646),(0,6647),(10,6648),(11,6649),(5,6654),(25,6654),(9,6661),(0,6662),(2,6663),(8,6664),(13,6665),(1,6669),(0,6670),(4,6671),(1,6672),(22,6673),(8,6676),(35,6680),(11,6683),(3,6685),(2,6687),(5,6689),(7,6691),(3,6694),(8,6696),(0,6697),(23,6698),(7,6703),(7,6706),(4,6708),(13,6710),(17,6714),(7,6717),(25,6720),(13,6726),(7,6729),(26,6731),(3,6737),(14,6739),(4,6743),(5,6744),(12,6746),(1,6750),(2,6751),(15,6752),(14,6758),(4,6763),(16,6767),(1,6771),(22,6772),(0,6775),(10,6776),(12,6780),(32,6783),(13,6789),(8,6794),(5,6797),(8,6798),(7,6802),(3,6804),(42,6806),(10,6818),(9,6819),(17,6822),(6,6828),(9,6830),(2,6832),(27,6834),(4,6841),(1,6844),(22,6844),(1,6852),(38,6853),(6,6860),(8,6861),(39,6864),(37,6866),(3,6875),(7,6877),(47,6878),(25,6887),(9,6895),(35,6898),(36,6911),(73,6921),(8,6934),(82,6937),(0,6959)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(44,6233),(15,6246),(33,6250),(10,6258),(50,6260),(11,6269),(5,6271),(42,6272),(22,6284),(8,6287),(29,6291),(12,6301),(22,6305),(8,6311),(8,6313),(26,6317)]
private def wheel2040At0Caps := absTableU 2 23085 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23085 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(5,6318),(19,6319),(9,6323),(5,6328),(20,6329),(16,6334),(8,6339),(0,6340),(16,6341),(36,6345),(10,6353),(5,6356),(2,6358),(0,6359),(7,6360),(0,6364)]
private def wheel2040At16Caps := absTableU 2 23446 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23446 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(40,6365),(12,6374),(1,6377),(5,6378),(18,6380),(1,6382),(12,6383),(7,6386),(5,6388),(14,6389),(0,6395),(32,6396),(5,6404),(9,6407),(14,6409),(4,6413)]
private def wheel2040At32Caps := absTableU 2 23620 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23620 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(25,6415),(1,6418),(3,6419),(12,6420),(15,6423),(7,6426),(5,6429),(1,6432),(14,6433),(5,6435),(27,6438),(16,6442),(4,6446),(18,6448),(2,6451),(2,6452)]
private def wheel2040At48Caps := absTableU 2 23815 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23815 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(9,6454),(17,6456),(8,6461),(5,6464),(6,6466),(2,6470),(4,6471),(17,6473),(3,6478),(24,6479),(2,6480),(8,6481),(6,6482),(5,6485),(4,6487),(1,6488)]
private def wheel2040At64Caps := absTableU 2 23988 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23988 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(4,6489),(4,6490),(16,6493),(3,6496),(1,6498),(1,6499),(2,6500),(7,6501),(20,6504),(0,6508),(1,6509),(3,6510),(10,6511),(2,6513),(6,6515),(1,6516)]
private def wheel2040At80Caps := absTableU 2 24125 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24125 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(0,6517),(4,6518),(4,6519),(3,6520),(10,6521),(10,6522),(1,6526),(1,6527),(1,6528),(2,6529),(2,6530),(8,6532),(7,6533),(1,6534),(2,6535),(11,6536)]
private def wheel2040At96Caps := absTableU 2 24222 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24222 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(12,6539),(8,6540),(0,6542),(2,6543),(6,6544),(7,6546),(5,6549),(11,6552),(11,6553),(14,6555),(1,6559),(15,6560),(8,6563),(11,6564),(1,6565),(2,6566)]
private def wheel2040At112Caps := absTableU 2 24305 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24305 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(1,6567),(7,6568),(4,6569),(0,6570),(29,6571),(2,6578),(10,6579),(3,6581),(1,6583),(5,6584),(5,6586),(9,6588),(13,6591),(15,6594),(1,6599),(3,6600)]
private def wheel2040At128Caps := absTableU 2 24435 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24435 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(7,6601),(8,6603),(3,6606),(12,6608),(1,6613),(1,6614),(45,6615),(2,6620),(1,6621),(2,6622),(6,6623),(9,6625),(1,6627),(7,6628),(12,6630),(1,6634)]
private def wheel2040At144Caps := absTableU 2 24559 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24559 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(2,6635),(9,6636),(9,6639),(24,6641),(2,6646),(0,6647),(10,6648),(11,6649),(5,6654),(25,6654),(9,6661),(0,6662),(2,6663),(8,6664),(13,6665),(1,6669)]
private def wheel2040At160Caps := absTableU 2 24693 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24693 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(0,6670),(4,6671),(1,6672),(22,6673),(8,6676),(35,6680),(11,6683),(3,6685),(2,6687),(5,6689),(7,6691),(3,6694),(8,6696),(0,6697),(23,6698),(7,6703)]
private def wheel2040At176Caps := absTableU 2 24839 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24839 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(7,6706),(4,6708),(13,6710),(17,6714),(7,6717),(25,6720),(13,6726),(7,6729),(26,6731),(3,6737),(14,6739),(4,6743),(5,6744),(12,6746),(1,6750),(2,6751)]
private def wheel2040At192Caps := absTableU 2 24994 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24994 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(15,6752),(14,6758),(4,6763),(16,6767),(1,6771),(22,6772),(0,6775),(10,6776),(12,6780),(32,6783),(13,6789),(8,6794),(5,6797),(8,6798),(7,6802),(3,6804)]
private def wheel2040At208Caps := absTableU 2 25170 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25170 wheel2040At208Qs (by decide +kernel)
private def wheel2040At224Qs : List (ℕ×ℕ) := [(42,6806),(10,6818),(9,6819),(17,6822),(6,6828),(9,6830),(2,6832),(27,6834),(4,6841),(1,6844),(22,6844),(1,6852),(38,6853),(6,6860),(8,6861),(39,6864)]
private def wheel2040At224Caps := absTableU 2 25356 wheel2040At224Qs
private theorem wheel2040At224 : p109.wheel.CapTable wheel2040At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25356 wheel2040At224Qs (by decide +kernel)
private def wheel2040At240Qs : List (ℕ×ℕ) := [(37,6866),(3,6875),(7,6877),(47,6878),(25,6887),(9,6895),(35,6898),(36,6911),(73,6921),(8,6934),(82,6937),(0,6959)]
private def wheel2040At240Caps := absTableU 2 25613 wheel2040At240Qs
private theorem wheel2040At240 : p109.wheel.CapTable wheel2040At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25613 wheel2040At240Qs (by decide +kernel)
def C2040 : List (ℕ×ℕ) := [wheel2040At0Caps,wheel2040At16Caps,wheel2040At32Caps,wheel2040At48Caps,wheel2040At64Caps,wheel2040At80Caps,wheel2040At96Caps,wheel2040At112Caps,wheel2040At128Caps,wheel2040At144Caps,wheel2040At160Caps,wheel2040At176Caps,wheel2040At192Caps,wheel2040At208Caps,wheel2040At224Caps,wheel2040At240Caps].flatten
private theorem caps2040 : p109.wheel.CapTable C2040 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2040At224 item hit
  · exact wheel2040At240 item hit
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1235965867053000000 269683000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(54,5846),(1,5862),(59,5863),(6,5876),(64,5879),(14,5893),(3,5896),(45,5897),(4,5911),(29,5913),(10,5920),(10,5926),(1,5928),(1,5929),(8,5930),(34,5932),(13,5937),(20,5940),(13,5942),(2,5945),(2,5947),(14,5949),(2,5953),(36,5955),(1,5964),(18,5965),(1,5970),(0,5971),(13,5972),(5,5974),(8,5978),(1,5980),(36,5981),(14,5986),(13,5988),(6,5990),(6,5991),(2,5993),(2,5994),(5,5996),(2,5998),(38,5999),(0,6010),(4,6011),(19,6014),(0,6015),(1,6016),(15,6017),(16,6024),(1,6027),(1,6028),(5,6029),(7,6030),(1,6031),(0,6032),(14,6033),(15,6036),(7,6039),(3,6042),(2,6044),(5,6045),(3,6047),(16,6049),(20,6051),(1,6055),(3,6056),(3,6058),(0,6059),(4,6060),(0,6062),(17,6063),(2,6066),(6,6067),(10,6068),(23,6070),(3,6074),(7,6076),(6,6080),(4,6081),(0,6083),(3,6084),(3,6085),(3,6087),(4,6089),(2,6091),(5,6093),(2,6095),(15,6096),(1,6098),(17,6099),(10,6100),(12,6102),(0,6104),(1,6105),(2,6106),(3,6107),(8,6108),(1,6110),(5,6111),(15,6113),(4,6116),(1,6117),(6,6118),(0,6120),(4,6121),(11,6124),(6,6125),(3,6128),(6,6130),(4,6131),(18,6133),(3,6134),(14,6136),(8,6140),(5,6144),(2,6145),(3,6146),(1,6149),(16,6150),(3,6151),(4,6152),(1,6153),(10,6154),(0,6156),(3,6158),(0,6160),(2,6161),(7,6163),(1,6164),(1,6165),(1,6166),(14,6167),(15,6168),(4,6171),(2,6173),(8,6174),(2,6178),(4,6179),(1,6180),(22,6181),(0,6183),(1,6184),(5,6185),(8,6186),(3,6188),(4,6189),(7,6193),(1,6195),(5,6196),(10,6197),(27,6198),(4,6206),(0,6207),(14,6209),(1,6212),(20,6213),(5,6215),(12,6216),(1,6220),(3,6221),(6,6223),(1,6224),(4,6225),(9,6226),(16,6229),(22,6233),(1,6239),(0,6240),(3,6241),(5,6242),(11,6244),(1,6247),(10,6248),(23,6250),(1,6254),(0,6256),(11,6257),(10,6260),(11,6262),(29,6263),(15,6268),(4,6271),(0,6272),(4,6272),(2,6274),(6,6275),(14,6278),(5,6281),(16,6283),(18,6285),(0,6290),(4,6291),(10,6292),(9,6296),(28,6300),(9,6309),(8,6310),(4,6312),(41,6314),(17,6320),(2,6323),(2,6325),(3,6326),(41,6328),(14,6338),(17,6343),(1,6346),(3,6347),(37,6349),(11,6356),(18,6361),(15,6370),(27,6372),(26,6378),(3,6383),(13,6385),(9,6387),(29,6391),(10,6398),(6,6400),(2,6404),(12,6406),(62,6409),(17,6423),(36,6426),(20,6438),(3,6440),(71,6441),(16,6460),(59,6465),(5,6480),(70,6480),(75,6502),(0,6522)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(54,5846),(1,5862),(59,5863),(6,5876),(64,5879),(14,5893),(3,5896),(45,5897),(4,5911),(29,5913),(10,5920),(10,5926),(1,5928),(1,5929),(8,5930),(34,5932)]
private def wheel2042At0Caps := absTableU 2 21561 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21561 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(13,5937),(20,5940),(13,5942),(2,5945),(2,5947),(14,5949),(2,5953),(36,5955),(1,5964),(18,5965),(1,5970),(0,5971),(13,5972),(5,5974),(8,5978),(1,5980)]
private def wheel2042At16Caps := absTableU 2 21920 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21920 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(36,5981),(14,5986),(13,5988),(6,5990),(6,5991),(2,5993),(2,5994),(5,5996),(2,5998),(38,5999),(0,6010),(4,6011),(19,6014),(0,6015),(1,6016),(15,6017)]
private def wheel2042At32Caps := absTableU 2 22085 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22085 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(16,6024),(1,6027),(1,6028),(5,6029),(7,6030),(1,6031),(0,6032),(14,6033),(15,6036),(7,6039),(3,6042),(2,6044),(5,6045),(3,6047),(16,6049),(20,6051)]
private def wheel2042At48Caps := absTableU 2 22264 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22264 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(1,6055),(3,6056),(3,6058),(0,6059),(4,6060),(0,6062),(17,6063),(2,6066),(6,6067),(10,6068),(23,6070),(3,6074),(7,6076),(6,6080),(4,6081),(0,6083)]
private def wheel2042At64Caps := absTableU 2 22396 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22396 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(3,6084),(3,6085),(3,6087),(4,6089),(2,6091),(5,6093),(2,6095),(15,6096),(1,6098),(17,6099),(10,6100),(12,6102),(0,6104),(1,6105),(2,6106),(3,6107)]
private def wheel2042At80Caps := absTableU 2 22501 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22501 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(8,6108),(1,6110),(5,6111),(15,6113),(4,6116),(1,6117),(6,6118),(0,6120),(4,6121),(11,6124),(6,6125),(3,6128),(6,6130),(4,6131),(18,6133),(3,6134)]
private def wheel2042At96Caps := absTableU 2 22600 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22600 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(14,6136),(8,6140),(5,6144),(2,6145),(3,6146),(1,6149),(16,6150),(3,6151),(4,6152),(1,6153),(10,6154),(0,6156),(3,6158),(0,6160),(2,6161),(7,6163)]
private def wheel2042At112Caps := absTableU 2 22711 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22711 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(1,6164),(1,6165),(1,6166),(14,6167),(15,6168),(4,6171),(2,6173),(8,6174),(2,6178),(4,6179),(1,6180),(22,6181),(0,6183),(1,6184),(5,6185),(8,6186)]
private def wheel2042At128Caps := absTableU 2 22806 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22806 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(3,6188),(4,6189),(7,6193),(1,6195),(5,6196),(10,6197),(27,6198),(4,6206),(0,6207),(14,6209),(1,6212),(20,6213),(5,6215),(12,6216),(1,6220),(3,6221)]
private def wheel2042At144Caps := absTableU 2 22911 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22911 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(6,6223),(1,6224),(4,6225),(9,6226),(16,6229),(22,6233),(1,6239),(0,6240),(3,6241),(5,6242),(11,6244),(1,6247),(10,6248),(23,6250),(1,6254),(0,6256)]
private def wheel2042At160Caps := absTableU 2 23044 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23044 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(11,6257),(10,6260),(11,6262),(29,6263),(15,6268),(4,6271),(0,6272),(4,6272),(2,6274),(6,6275),(14,6278),(5,6281),(16,6283),(18,6285),(0,6290),(4,6291)]
private def wheel2042At176Caps := absTableU 2 23173 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23173 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(10,6292),(9,6296),(28,6300),(9,6309),(8,6310),(4,6312),(41,6314),(17,6320),(2,6323),(2,6325),(3,6326),(41,6328),(14,6338),(17,6343),(1,6346),(3,6347)]
private def wheel2042At192Caps := absTableU 2 23338 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23338 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(37,6349),(11,6356),(18,6361),(15,6370),(27,6372),(26,6378),(3,6383),(13,6385),(9,6387),(29,6391),(10,6398),(6,6400),(2,6404),(12,6406),(62,6409),(17,6423)]
private def wheel2042At208Caps := absTableU 2 23563 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23563 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(36,6426),(20,6438),(3,6440),(71,6441),(16,6460),(59,6465),(5,6480),(70,6480),(75,6502),(0,6522)]
private def wheel2042At224Caps := absTableU 2 23876 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23876 wheel2042At224Qs (by decide +kernel)
def C2042 : List (ℕ×ℕ) := [wheel2042At0Caps,wheel2042At16Caps,wheel2042At32Caps,wheel2042At48Caps,wheel2042At64Caps,wheel2042At80Caps,wheel2042At96Caps,wheel2042At112Caps,wheel2042At128Caps,wheel2042At144Caps,wheel2042At160Caps,wheel2042At176Caps,wheel2042At192Caps,wheel2042At208Caps,wheel2042At224Caps].flatten
private theorem caps2042 : p109.wheel.CapTable C2042 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2042At0 item hit
  · exact wheel2042At16 item hit
  · exact wheel2042At32 item hit
  · exact wheel2042At48 item hit
  · exact wheel2042At64 item hit
  · exact wheel2042At80 item hit
  · exact wheel2042At96 item hit
  · exact wheel2042At112 item hit
  · exact wheel2042At128 item hit
  · exact wheel2042At144 item hit
  · exact wheel2042At160 item hit
  · exact wheel2042At176 item hit
  · exact wheel2042At192 item hit
  · exact wheel2042At208 item hit
  · exact wheel2042At224 item hit
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1232843573438000000 269075000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(52,5483),(22,5496),(27,5499),(16,5511),(39,5515),(0,5525),(13,5526),(6,5528),(31,5530),(9,5537),(2,5540),(5,5541),(13,5543),(20,5546),(1,5551),(11,5553),(2,5557),(14,5558),(7,5562),(1,5565),(0,5566),(22,5567),(17,5570),(5,5572),(12,5574),(1,5575),(1,5576),(1,5577),(2,5578),(30,5579),(1,5589),(1,5591),(6,5592),(7,5593),(8,5594),(12,5596),(1,5599),(3,5600),(2,5601),(11,5603),(1,5607),(0,5608),(20,5610),(4,5613),(17,5614),(8,5616),(14,5619),(0,5621),(6,5622),(4,5624),(1,5627),(10,5628),(7,5629),(4,5632),(1,5633),(1,5634),(25,5635),(0,5639),(1,5640),(3,5641),(1,5643),(5,5644),(17,5645),(3,5648),(18,5649),(5,5652),(7,5654),(2,5655),(1,5656),(14,5657),(18,5659),(4,5666),(4,5667),(16,5669),(8,5671),(8,5673),(5,5675),(6,5678),(12,5680),(24,5683),(13,5684),(1,5687),(1,5688),(1,5689),(3,5690),(12,5691),(1,5696),(0,5697),(8,5698),(10,5702),(1,5705),(4,5706),(6,5708),(4,5709),(4,5711),(5,5712),(19,5716),(8,5717),(3,5719),(4,5720),(0,5721),(4,5722),(7,5724),(3,5725),(3,5726),(1,5728),(26,5729),(2,5730),(1,5731),(0,5733),(9,5734),(1,5735),(2,5737),(9,5738),(7,5743),(7,5746),(1,5747),(1,5748),(11,5749),(8,5751),(3,5752),(1,5754),(5,5756),(0,5757),(20,5758),(2,5760),(11,5762),(7,5764),(11,5765),(0,5767),(10,5768),(8,5770),(5,5773),(14,5774),(23,5776),(15,5783),(10,5785),(0,5787),(2,5788),(1,5789),(8,5790),(9,5793),(5,5797),(7,5798),(4,5799),(11,5801),(10,5804),(4,5805),(16,5807),(1,5810),(0,5811),(10,5812),(25,5814),(8,5820),(20,5822),(4,5829),(3,5830),(3,5831),(6,5833),(10,5835),(1,5837),(5,5838),(12,5839),(1,5841),(2,5842),(10,5843),(15,5848),(2,5852),(3,5853),(22,5855),(5,5860),(15,5863),(8,5864),(7,5864),(8,5867),(0,5871),(13,5872),(0,5873),(4,5874),(5,5877),(3,5880),(1,5882),(9,5883),(2,5887),(43,5888),(18,5893),(1,5897),(1,5898),(8,5898),(1,5901),(13,5903),(12,5906),(3,5909),(2,5911),(21,5912),(2,5915),(6,5917),(7,5920),(24,5925),(17,5931),(7,5934),(24,5937),(20,5940),(10,5942),(2,5944),(0,5945),(1,5946),(0,5947),(5,5948),(25,5950),(32,5958),(9,5967),(32,5970),(1,5979),(34,5980),(11,5986),(10,5987),(16,5989),(29,5991),(14,6002),(9,6004),(6,6007),(4,6011),(32,6014),(43,6023),(25,6033),(16,6038),(10,6044),(26,6048),(15,6053),(56,6057),(13,6072),(17,6074),(16,6080),(35,6085),(70,6097),(0,6112)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(52,5483),(22,5496),(27,5499),(16,5511),(39,5515),(0,5525),(13,5526),(6,5528),(31,5530),(9,5537),(2,5540),(5,5541),(13,5543),(20,5546),(1,5551),(11,5553)]
private def wheel2044At0Caps := absTableU 2 20107 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20107 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(2,5557),(14,5558),(7,5562),(1,5565),(0,5566),(22,5567),(17,5570),(5,5572),(12,5574),(1,5575),(1,5576),(1,5577),(2,5578),(30,5579),(1,5589),(1,5591)]
private def wheel2044At16Caps := absTableU 2 20390 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20390 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(6,5592),(7,5593),(8,5594),(12,5596),(1,5599),(3,5600),(2,5601),(11,5603),(1,5607),(0,5608),(20,5610),(4,5613),(17,5614),(8,5616),(14,5619),(0,5621)]
private def wheel2044At32Caps := absTableU 2 20523 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20523 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(6,5622),(4,5624),(1,5627),(10,5628),(7,5629),(4,5632),(1,5633),(1,5634),(25,5635),(0,5639),(1,5640),(3,5641),(1,5643),(5,5644),(17,5645),(3,5648)]
private def wheel2044At48Caps := absTableU 2 20653 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20653 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(18,5649),(5,5652),(7,5654),(2,5655),(1,5656),(14,5657),(18,5659),(4,5666),(4,5667),(16,5669),(8,5671),(8,5673),(5,5675),(6,5678),(12,5680),(24,5683)]
private def wheel2044At64Caps := absTableU 2 20758 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20758 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(13,5684),(1,5687),(1,5688),(1,5689),(3,5690),(12,5691),(1,5696),(0,5697),(8,5698),(10,5702),(1,5705),(4,5706),(6,5708),(4,5709),(4,5711),(5,5712)]
private def wheel2044At80Caps := absTableU 2 20926 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20926 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(19,5716),(8,5717),(3,5719),(4,5720),(0,5721),(4,5722),(7,5724),(3,5725),(3,5726),(1,5728),(26,5729),(2,5730),(1,5731),(0,5733),(9,5734),(1,5735)]
private def wheel2044At96Caps := absTableU 2 21016 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21016 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(2,5737),(9,5738),(7,5743),(7,5746),(1,5747),(1,5748),(11,5749),(8,5751),(3,5752),(1,5754),(5,5756),(0,5757),(20,5758),(2,5760),(11,5762),(7,5764)]
private def wheel2044At112Caps := absTableU 2 21123 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21123 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(11,5765),(0,5767),(10,5768),(8,5770),(5,5773),(14,5774),(23,5776),(15,5783),(10,5785),(0,5787),(2,5788),(1,5789),(8,5790),(9,5793),(5,5797),(7,5798)]
private def wheel2044At128Caps := absTableU 2 21234 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21234 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(4,5799),(11,5801),(10,5804),(4,5805),(16,5807),(1,5810),(0,5811),(10,5812),(25,5814),(8,5820),(20,5822),(4,5829),(3,5830),(3,5831),(6,5833),(10,5835)]
private def wheel2044At144Caps := absTableU 2 21378 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21378 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(1,5837),(5,5838),(12,5839),(1,5841),(2,5842),(10,5843),(15,5848),(2,5852),(3,5853),(22,5855),(5,5860),(15,5863),(8,5864),(7,5864),(8,5867),(0,5871)]
private def wheel2044At160Caps := absTableU 2 21529 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21529 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(13,5872),(0,5873),(4,5874),(5,5877),(3,5880),(1,5882),(9,5883),(2,5887),(43,5888),(18,5893),(1,5897),(1,5898),(8,5898),(1,5901),(13,5903),(12,5906)]
private def wheel2044At176Caps := absTableU 2 21661 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21661 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(3,5909),(2,5911),(21,5912),(2,5915),(6,5917),(7,5920),(24,5925),(17,5931),(7,5934),(24,5937),(20,5940),(10,5942),(2,5944),(0,5945),(1,5946),(0,5947)]
private def wheel2044At192Caps := absTableU 2 21811 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21811 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(5,5948),(25,5950),(32,5958),(9,5967),(32,5970),(1,5979),(34,5980),(11,5986),(10,5987),(16,5989),(29,5991),(14,6002),(9,6004),(6,6007),(4,6011),(32,6014)]
private def wheel2044At208Caps := absTableU 2 21973 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21973 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(43,6023),(25,6033),(16,6038),(10,6044),(26,6048),(15,6053),(56,6057),(13,6072),(17,6074),(16,6080),(35,6085),(70,6097),(0,6112)]
private def wheel2044At224Caps := absTableU 2 22258 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22258 wheel2044At224Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps,wheel2044At224Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2044At0 item hit
  · exact wheel2044At16 item hit
  · exact wheel2044At32 item hit
  · exact wheel2044At48 item hit
  · exact wheel2044At64 item hit
  · exact wheel2044At80 item hit
  · exact wheel2044At96 item hit
  · exact wheel2044At112 item hit
  · exact wheel2044At128 item hit
  · exact wheel2044At144 item hit
  · exact wheel2044At160 item hit
  · exact wheel2044At176 item hit
  · exact wheel2044At192 item hit
  · exact wheel2044At208 item hit
  · exact wheel2044At224 item hit
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1229818745002000000 268469000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(50,5144),(0,5158),(61,5159),(4,5171),(51,5173),(2,5187),(0,5188),(13,5189),(32,5192),(12,5201),(1,5202),(1,5203),(22,5205),(11,5211),(13,5215),(12,5217),(5,5221),(23,5223),(2,5229),(5,5230),(5,5231),(34,5232),(11,5238),(0,5242),(8,5243),(2,5245),(5,5246),(14,5248),(33,5252),(4,5258),(1,5259),(0,5260),(16,5261),(0,5265),(46,5266),(2,5275),(14,5276),(11,5279),(8,5283),(2,5286),(7,5287),(7,5291),(1,5292),(5,5293),(2,5295),(20,5297),(8,5301),(3,5303),(4,5305),(1,5306),(7,5307),(1,5309),(2,5310),(14,5311),(5,5312),(0,5315),(1,5316),(11,5317),(5,5318),(0,5320),(1,5321),(20,5322),(7,5325),(4,5328),(1,5330),(2,5331),(7,5332),(7,5335),(4,5336),(6,5337),(4,5339),(11,5342),(0,5344),(17,5345),(1,5348),(6,5350),(2,5351),(1,5352),(2,5353),(5,5355),(3,5356),(1,5358),(6,5359),(8,5362),(3,5363),(7,5364),(1,5365),(0,5366),(13,5367),(6,5369),(12,5371),(1,5372),(1,5373),(3,5374),(3,5375),(1,5377),(14,5378),(2,5380),(14,5381),(4,5384),(0,5386),(1,5387),(7,5388),(4,5390),(1,5391),(0,5392),(3,5393),(7,5395),(10,5398),(3,5399),(3,5401),(1,5403),(0,5404),(6,5405),(3,5407),(10,5408),(14,5411),(1,5412),(15,5413),(9,5418),(1,5419),(7,5420),(6,5424),(0,5426),(5,5427),(19,5428),(12,5430),(5,5432),(6,5434),(1,5436),(1,5437),(41,5438),(6,5443),(4,5445),(1,5447),(11,5448),(6,5450),(4,5452),(1,5455),(1,5456),(18,5457),(2,5461),(7,5464),(3,5465),(2,5467),(11,5469),(4,5474),(2,5475),(33,5479),(7,5481),(2,5482),(0,5483),(5,5484),(4,5486),(2,5488),(5,5489),(17,5491),(2,5493),(0,5494),(13,5495),(22,5498),(3,5501),(0,5503),(5,5503),(7,5506),(3,5508),(4,5510),(13,5513),(6,5516),(18,5519),(13,5521),(2,5526),(20,5527),(17,5531),(2,5534),(3,5536),(7,5537),(9,5539),(2,5542),(9,5543),(32,5547),(6,5555),(4,5556),(4,5559),(17,5561),(2,5565),(4,5566),(20,5569),(23,5571),(14,5575),(1,5577),(1,5578),(20,5579),(10,5585),(2,5589),(9,5591),(29,5594),(5,5600),(2,5602),(1,5604),(11,5605),(26,5609),(24,5616),(24,5620),(4,5626),(19,5629),(5,5633),(8,5635),(20,5639),(36,5641),(6,5651),(11,5653),(37,5654),(15,5665),(4,5670),(38,5671),(20,5678),(2,5684),(62,5685),(25,5700),(24,5710),(14,5717),(65,5721),(0,5734)]
def C2046 := absTableU 2 18774 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1226804097899000000 267865000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18774 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(62,4823),(1,4837),(30,4838),(11,4850),(4,4853),(20,4856),(5,4861),(10,4864),(5,4866),(6,4869),(17,4872),(14,4877),(2,4878),(2,4879),(0,4880),(2,4881),(26,4882),(5,4889),(10,4891),(9,4894),(4,4896),(0,4897),(19,4898),(6,4901),(5,4903),(1,4904),(20,4905),(9,4907),(0,4912),(0,4913),(1,4914),(16,4915),(5,4917),(4,4921),(18,4923),(1,4925),(2,4926),(9,4928),(1,4931),(2,4932),(2,4933),(17,4934),(9,4936),(2,4937),(2,4938),(0,4939),(1,4940),(10,4941),(12,4944),(7,4946),(9,4949),(17,4952),(2,4953),(17,4955),(4,4957),(4,4958),(4,4959),(4,4960),(1,4963),(6,4964),(7,4966),(22,4968),(1,4971),(2,4972),(3,4974),(14,4975),(1,4979),(5,4980),(12,4981),(9,4984),(3,4985),(5,4986),(6,4988),(1,4991),(7,4992),(6,4993),(7,4994),(3,4995),(3,4997),(1,4999),(23,5001),(17,5004),(2,5007),(4,5009),(2,5012),(6,5013),(2,5015),(9,5016),(2,5017),(10,5018),(3,5021),(1,5022),(3,5023),(4,5024),(9,5025),(11,5028),(2,5029),(2,5030),(2,5031),(1,5032),(1,5033),(8,5034),(16,5036),(4,5040),(1,5044),(1,5045),(2,5046),(2,5047),(10,5051),(3,5052),(10,5054),(0,5056),(1,5057),(12,5058),(1,5059),(2,5060),(16,5061),(6,5063),(3,5065),(0,5067),(12,5068),(2,5069),(0,5071),(8,5072),(2,5075),(1,5076),(5,5077),(3,5078),(11,5080),(1,5084),(22,5085),(7,5086),(2,5089),(3,5090),(9,5091),(7,5093),(9,5096),(12,5098),(1,5100),(8,5101),(14,5103),(6,5106),(1,5108),(6,5109),(6,5111),(27,5113),(4,5115),(3,5117),(5,5119),(1,5121),(4,5122),(10,5124),(12,5126),(1,5129),(9,5130),(1,5135),(9,5136),(19,5139),(2,5142),(6,5143),(1,5145),(9,5145),(8,5148),(1,5151),(3,5152),(7,5155),(8,5156),(3,5157),(3,5159),(6,5160),(6,5161),(34,5161),(3,5168),(5,5169),(5,5172),(0,5174),(3,5175),(2,5175),(14,5177),(12,5182),(4,5183),(0,5185),(17,5186),(4,5190),(2,5191),(6,5192),(5,5195),(34,5197),(2,5203),(7,5206),(24,5208),(20,5214),(1,5219),(2,5220),(1,5221),(1,5221),(53,5222),(1,5233),(7,5234),(7,5235),(15,5237),(7,5241),(3,5244),(8,5245),(5,5248),(29,5250),(20,5255),(8,5261),(7,5264),(0,5265),(36,5266),(13,5273),(8,5277),(8,5278),(20,5280),(21,5289),(0,5295),(46,5295),(11,5308),(18,5312),(18,5315),(22,5319),(9,5325),(41,5326),(8,5341),(35,5343),(24,5352),(60,5363),(0,5374)]
def C2048 := absTableU 2 17521 qs2048
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1223183626838000000 267263000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p97.wheel.CapTable C2048 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17521 qs2048 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(33,4523),(26,4535),(26,4541),(1,4548),(42,4549),(4,4558),(9,4560),(5,4563),(35,4564),(8,4573),(2,4576),(8,4578),(8,4580),(5,4583),(13,4586),(12,4589),(13,4592),(14,4597),(5,4598),(3,4601),(23,4602),(1,4607),(11,4608),(2,4611),(1,4613),(8,4614),(5,4617),(19,4620),(4,4623),(2,4624),(24,4625),(13,4631),(14,4634),(0,4637),(10,4638),(12,4642),(0,4646),(4,4648),(10,4649),(6,4650),(5,4653),(6,4654),(4,4657),(2,4658),(0,4659),(4,4660),(31,4663),(4,4666),(7,4669),(28,4670),(0,4675),(1,4676),(0,4677),(5,4678),(10,4680),(3,4683),(1,4685),(3,4686),(6,4687),(4,4688),(2,4689),(1,4691),(2,4692),(4,4693),(1,4694),(1,4695),(3,4696),(18,4698),(1,4700),(5,4701),(6,4703),(18,4704),(0,4706),(9,4707),(16,4709),(7,4712),(2,4713),(9,4714),(1,4715),(0,4716),(14,4717),(16,4721),(12,4724),(1,4729),(1,4730),(24,4731),(1,4736),(4,4737),(4,4739),(0,4741),(1,4742),(26,4743),(2,4745),(2,4747),(14,4748),(2,4753),(3,4754),(13,4757),(2,4761),(2,4762),(9,4763),(13,4765),(2,4767),(1,4768),(1,4769),(13,4770),(4,4771),(7,4773),(1,4776),(5,4777),(13,4778),(7,4782),(3,4784),(3,4786),(2,4787),(25,4789),(7,4792),(1,4795),(12,4796),(2,4797),(1,4799),(11,4800),(2,4803),(2,4804),(10,4805),(3,4808),(11,4811),(13,4814),(17,4816),(7,4821),(1,4823),(11,4824),(4,4827),(10,4828),(5,4829),(2,4830),(2,4831),(2,4832),(7,4834),(2,4835),(20,4836),(1,4840),(6,4841),(5,4843),(2,4847),(2,4848),(9,4851),(1,4853),(5,4855),(27,4857),(6,4865),(2,4866),(1,4867),(0,4868),(3,4869),(3,4871),(11,4873),(1,4874),(20,4875),(3,4879),(14,4881),(0,4885),(4,4886),(11,4886),(10,4890),(12,4893),(4,4896),(2,4897),(5,4899),(11,4901),(0,4901),(5,4902),(14,4903),(20,4906),(1,4911),(26,4911),(3,4920),(1,4922),(12,4923),(6,4924),(0,4926),(5,4926),(6,4929),(35,4931),(5,4937),(0,4939),(9,4940),(20,4943),(2,4948),(9,4949),(10,4952),(6,4953),(40,4953),(5,4963),(0,4965),(2,4966),(29,4967),(17,4971),(4,4978),(48,4979),(7,4991),(18,4993),(7,4996),(28,5001),(56,5005),(40,5021),(14,5030),(0,5035)]
def C2050 := absTableU 2 16368 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1219524560600000000 266663000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16368 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(37,4241),(4,4251),(54,4253),(8,4262),(48,4265),(10,4276),(3,4277),(31,4279),(8,4288),(11,4291),(0,4296),(5,4297),(4,4299),(14,4300),(12,4303),(16,4306),(5,4311),(11,4312),(6,4313),(17,4316),(7,4321),(9,4323),(15,4327),(4,4331),(4,4332),(0,4335),(3,4337),(27,4338),(0,4343),(16,4344),(2,4345),(0,4346),(8,4347),(8,4348),(5,4351),(2,4353),(5,4354),(17,4357),(3,4359),(6,4361),(2,4364),(0,4365),(17,4366),(1,4370),(4,4371),(0,4373),(3,4374),(14,4376),(4,4377),(11,4379),(0,4381),(5,4382),(1,4383),(8,4384),(1,4386),(3,4387),(5,4388),(1,4389),(1,4390),(4,4391),(3,4392),(6,4393),(2,4395),(4,4396),(6,4398),(1,4400),(14,4401),(5,4403),(3,4405),(2,4406),(3,4407),(2,4408),(17,4409),(2,4413),(1,4414),(1,4415),(1,4416),(3,4417),(1,4418),(8,4419),(2,4420),(0,4421),(6,4422),(2,4423),(0,4424),(3,4425),(4,4426),(5,4428),(10,4429),(14,4430),(1,4432),(5,4433),(18,4434),(6,4437),(0,4439),(2,4440),(3,4441),(2,4444),(1,4445),(4,4446),(0,4447),(8,4448),(14,4449),(7,4451),(5,4452),(2,4454),(6,4455),(8,4456),(12,4457),(1,4460),(4,4461),(2,4462),(5,4463),(0,4465),(10,4466),(0,4469),(1,4470),(4,4471),(1,4473),(5,4474),(4,4476),(2,4477),(2,4478),(1,4480),(21,4481),(11,4483),(2,4486),(4,4488),(9,4490),(2,4491),(14,4492),(11,4496),(0,4501),(1,4502),(2,4504),(0,4505),(3,4506),(34,4507),(7,4509),(2,4513),(4,4514),(1,4515),(1,4516),(6,4517),(13,4518),(3,4521),(16,4523),(19,4523),(4,4528),(1,4530),(0,4531),(4,4532),(8,4534),(3,4536),(4,4538),(9,4539),(22,4541),(5,4546),(20,4549),(2,4551),(2,4552),(8,4553),(7,4555),(3,4559),(9,4560),(5,4563),(11,4564),(18,4568),(4,4572),(8,4573),(15,4576),(1,4581),(8,4582),(1,4586),(7,4587),(3,4589),(11,4589),(12,4591),(20,4596),(0,4600),(25,4601),(10,4606),(6,4610),(7,4612),(10,4616),(24,4620),(8,4624),(5,4627),(22,4628),(18,4633),(9,4637),(14,4641),(5,4646),(29,4649),(5,4657),(4,4658),(35,4661),(4,4666),(27,4669),(23,4673),(3,4682),(7,4682),(40,4686),(29,4700),(21,4704),(15,4708),(36,4710),(0,4718)]
def C2052 := absTableU 2 15247 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1215919517695000000 266065000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15247 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(40,3977),(11,3988),(30,3992),(11,3999),(16,4002),(11,4007),(3,4010),(10,4013),(14,4017),(4,4021),(4,4023),(25,4025),(6,4030),(1,4032),(4,4033),(10,4035),(9,4037),(3,4040),(12,4041),(4,4043),(12,4044),(17,4047),(7,4050),(2,4052),(11,4054),(5,4057),(3,4059),(8,4062),(10,4064),(32,4065),(0,4072),(19,4073),(1,4075),(9,4076),(8,4077),(14,4080),(3,4086),(5,4087),(0,4089),(6,4090),(24,4091),(4,4094),(5,4096),(1,4098),(3,4099),(2,4101),(0,4102),(16,4103),(2,4109),(6,4111),(16,4113),(2,4116),(8,4118),(8,4120),(1,4121),(2,4122),(6,4123),(8,4124),(8,4126),(1,4129),(1,4130),(1,4131),(5,4132),(4,4133),(6,4134),(2,4135),(2,4137),(8,4139),(4,4141),(1,4142),(4,4143),(0,4144),(2,4146),(6,4147),(1,4148),(4,4149),(0,4150),(1,4151),(6,4152),(12,4153),(1,4155),(4,4156),(0,4158),(1,4159),(2,4160),(14,4161),(5,4162),(2,4163),(1,4165),(3,4166),(11,4167),(5,4169),(2,4170),(0,4171),(14,4172),(4,4173),(0,4175),(14,4176),(3,4179),(6,4181),(0,4183),(1,4184),(14,4185),(6,4188),(1,4189),(2,4190),(0,4191),(10,4192),(7,4194),(4,4195),(1,4197),(0,4198),(2,4199),(1,4200),(4,4201),(1,4202),(1,4203),(13,4204),(3,4206),(1,4207),(3,4209),(0,4212),(0,4213),(15,4214),(5,4216),(0,4217),(3,4218),(11,4220),(1,4221),(5,4222),(2,4224),(6,4225),(4,4226),(1,4227),(12,4228),(1,4231),(3,4232),(1,4233),(4,4234),(21,4236),(16,4239),(1,4242),(1,4242),(6,4243),(1,4245),(2,4246),(11,4248),(17,4251),(0,4255),(1,4256),(14,4256),(0,4258),(1,4259),(20,4260),(5,4262),(3,4265),(1,4266),(23,4267),(6,4271),(7,4273),(1,4274),(16,4276),(2,4278),(5,4279),(11,4283),(8,4284),(10,4288),(5,4290),(5,4292),(2,4295),(5,4296),(5,4298),(8,4300),(4,4301),(3,4302),(3,4304),(22,4305),(11,4311),(9,4313),(6,4315),(7,4317),(8,4318),(4,4322),(3,4323),(3,4325),(3,4327),(28,4328),(14,4338),(0,4341),(42,4341),(3,4348),(4,4350),(4,4351),(0,4352),(8,4353),(26,4357),(0,4363),(47,4364),(11,4377),(7,4380),(27,4382),(0,4389),(46,4389),(10,4403),(37,4405),(48,4416),(0,4430)]
def C2054 := absTableU 2 14245 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1212280499888000000 265468000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14245 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux205WheelTails.admiss Aux205WheelTails.degree 206 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux205LightWAt1896t2302Part9
end
end

-- SmoothPrices.MiddleAux.R205.Physical360
section
namespace ClosedCusp.Aux205Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205Receipt1700.paid pe
  · exact Aux205Receipt1704.paid pe
  · exact Aux205Receipt1708.paid pe
  · exact Aux205Receipt1712.paid pe
  · exact Aux205Receipt1716.paid pe
  · exact Aux205Receipt1720.paid pe
  · exact Aux205Receipt1724.paid pe
  · exact Aux205Receipt1728.paid pe
  · exact Aux205Receipt1732.paid pe
  · exact Aux205Receipt1736.paid pe
  · exact Aux205Receipt1740.paid pe
  · exact Aux205Receipt1744.paid pe
  · exact Aux205Receipt1748.paid pe
  · exact Aux205Receipt1752.paid pe
  · exact Aux205Receipt1756.paid pe
  · exact Aux205Receipt1760.paid pe
  · exact Aux205Receipt1764.paid pe
  · exact Aux205Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205Receipt1772.paid pe
  · exact Aux205Receipt1776.paid pe
  · exact Aux205Receipt1780.paid pe
  · exact Aux205Receipt1784.paid pe
  · exact Aux205PureFixed1788.paid pe
  · exact Aux205PureFixed1792.paid pe
  · exact Aux205PureFixed1796.paid pe
  · exact Aux205PureFixed1800.paid pe
  · exact Aux205PureFixed1804.paid pe
  · exact Aux205PureFixed1808.paid pe
  · exact Aux205PureFixed1812.paid pe
  · exact Aux205PureFixed1816.paid pe
  · exact Aux205PureFixed1820.paid pe
  · exact Aux205PureFixed1824.paid pe
  · exact Aux205PureFixed1828.paid pe
  · exact Aux205PureFixed1832.paid pe
  · exact Aux205PureFixed1836.paid pe
  · exact Aux205PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205PureFixed1844.paid pe
  · exact Aux205PureFixed1848.paid pe
  · exact Aux205PureFixed1852.paid pe
  · exact Aux205PureFixed1856.paid pe
  · exact Aux205PureFixed1860.paid pe
  · exact Aux205PureFixed1864.paid pe
  · exact Aux205PureFixed1868.paid pe
  · exact Aux205PureFixed1872.paid pe
  · exact Aux205PureFixed1876.paid pe
  · exact Aux205PureFixed1880.paid pe
  · exact Aux205PureFixed1884.paid pe
  · exact Aux205PureFixed1888.paid pe
  · exact Aux205PureFixed1892.paid pe
  · exact Aux205LightWAt1896t2302Part0.paid1896
  · exact Aux205LightWAt1896t2302Part0.paid1898
  · exact Aux205LightWAt1896t2302Part0.paid1900
  · exact Aux205LightWAt1896t2302Part0.paid1902
  · exact Aux205LightWAt1896t2302Part0.paid1904
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part0.paid1906
  · exact Aux205LightWAt1896t2302Part0.paid1908
  · exact Aux205LightWAt1896t2302Part0.paid1910
  · exact Aux205LightWAt1896t2302Part1.paid1912
  · exact Aux205LightWAt1896t2302Part1.paid1914
  · exact Aux205LightWAt1896t2302Part1.paid1916
  · exact Aux205LightWAt1896t2302Part1.paid1918
  · exact Aux205LightWAt1896t2302Part1.paid1920
  · exact Aux205LightWAt1896t2302Part1.paid1922
  · exact Aux205LightWAt1896t2302Part1.paid1924
  · exact Aux205LightWAt1896t2302Part1.paid1926
  · exact Aux205LightWAt1896t2302Part2.paid1928
  · exact Aux205LightWAt1896t2302Part2.paid1930
  · exact Aux205LightWAt1896t2302Part2.paid1932
  · exact Aux205LightWAt1896t2302Part2.paid1934
  · exact Aux205LightWAt1896t2302Part2.paid1936
  · exact Aux205LightWAt1896t2302Part2.paid1938
  · exact Aux205LightWAt1896t2302Part2.paid1940
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part2.paid1942
  · exact Aux205LightWAt1896t2302Part3.paid1944
  · exact Aux205LightWAt1896t2302Part3.paid1946
  · exact Aux205LightWAt1896t2302Part3.paid1948
  · exact Aux205LightWAt1896t2302Part3.paid1950
  · exact Aux205LightWAt1896t2302Part3.paid1952
  · exact Aux205LightWAt1896t2302Part3.paid1954
  · exact Aux205LightWAt1896t2302Part3.paid1956
  · exact Aux205LightWAt1896t2302Part3.paid1958
  · exact Aux205LightWAt1896t2302Part4.paid1960
  · exact Aux205LightWAt1896t2302Part4.paid1962
  · exact Aux205LightWAt1896t2302Part4.paid1964
  · exact Aux205LightWAt1896t2302Part4.paid1966
  · exact Aux205LightWAt1896t2302Part4.paid1968
  · exact Aux205LightWAt1896t2302Part4.paid1970
  · exact Aux205LightWAt1896t2302Part4.paid1972
  · exact Aux205LightWAt1896t2302Part4.paid1974
  · exact Aux205LightWAt1896t2302Part5.paid1976
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part5.paid1978
  · exact Aux205LightWAt1896t2302Part5.paid1980
  · exact Aux205LightWAt1896t2302Part5.paid1982
  · exact Aux205LightWAt1896t2302Part5.paid1984
  · exact Aux205LightWAt1896t2302Part5.paid1986
  · exact Aux205LightWAt1896t2302Part5.paid1988
  · exact Aux205LightWAt1896t2302Part5.paid1990
  · exact Aux205LightWAt1896t2302Part6.paid1992
  · exact Aux205LightWAt1896t2302Part6.paid1994
  · exact Aux205LightWAt1896t2302Part6.paid1996
  · exact Aux205LightWAt1896t2302Part6.paid1998
  · exact Aux205LightWAt1896t2302Part6.paid2000
  · exact Aux205LightWAt1896t2302Part6.paid2002
  · exact Aux205LightWAt1896t2302Part6.paid2004
  · exact Aux205LightWAt1896t2302Part6.paid2006
  · exact Aux205LightWAt1896t2302Part7.paid2008
  · exact Aux205LightWAt1896t2302Part7.paid2010
  · exact Aux205LightWAt1896t2302Part7.paid2012
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part7.paid2014
  · exact Aux205LightWAt1896t2302Part7.paid2016
  · exact Aux205LightWAt1896t2302Part7.paid2018
  · exact Aux205LightWAt1896t2302Part7.paid2020
  · exact Aux205LightWAt1896t2302Part7.paid2022
  · exact Aux205LightWAt1896t2302Part8.paid2024
  · exact Aux205LightWAt1896t2302Part8.paid2026
  · exact Aux205LightWAt1896t2302Part8.paid2028
  · exact Aux205LightWAt1896t2302Part8.paid2030
  · exact Aux205LightWAt1896t2302Part8.paid2032
  · exact Aux205LightWAt1896t2302Part8.paid2034
  · exact Aux205LightWAt1896t2302Part8.paid2036
  · exact Aux205LightWAt1896t2302Part8.paid2038
  · exact Aux205LightWAt1896t2302Part9.paid2040
  · exact Aux205LightWAt1896t2302Part9.paid2042
  · exact Aux205LightWAt1896t2302Part9.paid2044
  · exact Aux205LightWAt1896t2302Part9.paid2046
  · exact Aux205LightWAt1896t2302Part9.paid2048
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part9.paid2050
  · exact Aux205LightWAt1896t2302Part9.paid2052
  · exact Aux205LightWAt1896t2302Part9.paid2054
  · exact Aux205LightWAt1896t2302Part10.paid2056
  · exact Aux205LightWAt1896t2302Part10.paid2058
  · exact Aux205LightWAt1896t2302Part10.paid2060
  · exact Aux205LightWAt1896t2302Part10.paid2062
  · exact Aux205LightWAt1896t2302Part10.paid2064
  · exact Aux205LightWAt1896t2302Part10.paid2066
  · exact Aux205LightWAt1896t2302Part10.paid2068
  · exact Aux205LightWAt1896t2302Part10.paid2070
  · exact Aux205LightWAt1896t2302Part11.paid2072
  · exact Aux205LightWAt1896t2302Part11.paid2074
  · exact Aux205LightWAt1896t2302Part11.paid2076
  · exact Aux205LightWAt1896t2302Part11.paid2078
  · exact Aux205LightWAt1896t2302Part11.paid2080
  · exact Aux205LightWAt1896t2302Part11.paid2082
  · exact Aux205LightWAt1896t2302Part11.paid2084
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part11.paid2086
  · exact Aux205LightWAt1896t2302Part12.paid2088
  · exact Aux205LightWAt1896t2302Part12.paid2090
  · exact Aux205LightWAt1896t2302Part12.paid2092
  · exact Aux205LightWAt1896t2302Part12.paid2094
  · exact Aux205LightWAt1896t2302Part12.paid2096
  · exact Aux205LightWAt1896t2302Part12.paid2098
  · exact Aux205LightWAt1896t2302Part12.paid2100
  · exact Aux205LightWAt1896t2302Part12.paid2102
  · exact Aux205LightWAt1896t2302Part13.paid2104
  · exact Aux205LightWAt1896t2302Part13.paid2106
  · exact Aux205LightWAt1896t2302Part13.paid2108
  · exact Aux205LightWAt1896t2302Part13.paid2110
  · exact Aux205LightWAt1896t2302Part13.paid2112
  · exact Aux205LightWAt1896t2302Part13.paid2114
  · exact Aux205LightWAt1896t2302Part13.paid2116
  · exact Aux205LightWAt1896t2302Part13.paid2118
  · exact Aux205LightWAt1896t2302Part14.paid2120
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part14.paid2122
  · exact Aux205LightWAt1896t2302Part14.paid2124
  · exact Aux205LightWAt1896t2302Part14.paid2126
  · exact Aux205LightWAt1896t2302Part14.paid2128
  · exact Aux205LightWAt1896t2302Part14.paid2130
  · exact Aux205LightWAt1896t2302Part14.paid2132
  · exact Aux205LightWAt1896t2302Part14.paid2134
  · exact Aux205LightWAt1896t2302Part15.paid2136
  · exact Aux205LightWAt1896t2302Part15.paid2138
  · exact Aux205LightWAt1896t2302Part15.paid2140
  · exact Aux205LightWAt1896t2302Part15.paid2142
  · exact Aux205LightWAt1896t2302Part15.paid2144
  · exact Aux205LightWAt1896t2302Part15.paid2146
  · exact Aux205LightWAt1896t2302Part15.paid2148
  · exact Aux205LightWAt1896t2302Part15.paid2150
  · exact Aux205LightWAt1896t2302Part16.paid2152
  · exact Aux205LightWAt1896t2302Part16.paid2154
  · exact Aux205LightWAt1896t2302Part16.paid2156
end ClosedCusp.Aux205Funding
end

-- SmoothPrices.MiddleAux.R205.Physical540
section
namespace ClosedCusp.Aux205Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part16.paid2158
  · exact Aux205LightWAt1896t2302Part16.paid2160
  · exact Aux205LightWAt1896t2302Part16.paid2162
  · exact Aux205LightWAt1896t2302Part16.paid2164
  · exact Aux205LightWAt1896t2302Part16.paid2166
  · exact Aux205LightWAt1896t2302Part17.paid2168
  · exact Aux205LightWAt1896t2302Part17.paid2170
  · exact Aux205LightWAt1896t2302Part17.paid2172
  · exact Aux205LightWAt1896t2302Part17.paid2174
  · exact Aux205LightWAt1896t2302Part17.paid2176
  · exact Aux205LightWAt1896t2302Part17.paid2178
  · exact Aux205LightWAt1896t2302Part17.paid2180
  · exact Aux205LightWAt1896t2302Part17.paid2182
  · exact Aux205LightWAt1896t2302Part18.paid2184
  · exact Aux205LightWAt1896t2302Part18.paid2186
  · exact Aux205LightWAt1896t2302Part18.paid2188
  · exact Aux205LightWAt1896t2302Part18.paid2190
  · exact Aux205LightWAt1896t2302Part18.paid2192
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part18.paid2194
  · exact Aux205LightWAt1896t2302Part18.paid2196
  · exact Aux205LightWAt1896t2302Part18.paid2198
  · exact Aux205LightWAt1896t2302Part19.paid2200
  · exact Aux205LightWAt1896t2302Part19.paid2202
  · exact Aux205LightWAt1896t2302Part19.paid2204
  · exact Aux205LightWAt1896t2302Part19.paid2206
  · exact Aux205LightWAt1896t2302Part19.paid2208
  · exact Aux205LightWAt1896t2302Part19.paid2210
  · exact Aux205LightWAt1896t2302Part19.paid2212
  · exact Aux205LightWAt1896t2302Part19.paid2214
  · exact Aux205LightWAt1896t2302Part20.paid2216
  · exact Aux205LightWAt1896t2302Part20.paid2218
  · exact Aux205LightWAt1896t2302Part20.paid2220
  · exact Aux205LightWAt1896t2302Part20.paid2222
  · exact Aux205LightWAt1896t2302Part20.paid2224
  · exact Aux205LightWAt1896t2302Part20.paid2226
  · exact Aux205LightWAt1896t2302Part20.paid2228
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part20.paid2230
  · exact Aux205LightWAt1896t2302Part21.paid2232
  · exact Aux205LightWAt1896t2302Part21.paid2234
  · exact Aux205LightWAt1896t2302Part21.paid2236
  · exact Aux205LightWAt1896t2302Part21.paid2238
  · exact Aux205LightWAt1896t2302Part21.paid2240
  · exact Aux205LightWAt1896t2302Part21.paid2242
  · exact Aux205LightWAt1896t2302Part21.paid2244
  · exact Aux205LightWAt1896t2302Part21.paid2246
  · exact Aux205LightWAt1896t2302Part22.paid2248
  · exact Aux205LightWAt1896t2302Part22.paid2250
  · exact Aux205LightWAt1896t2302Part22.paid2252
  · exact Aux205LightWAt1896t2302Part22.paid2254
  · exact Aux205LightWAt1896t2302Part22.paid2256
  · exact Aux205LightWAt1896t2302Part22.paid2258
  · exact Aux205LightWAt1896t2302Part22.paid2260
  · exact Aux205LightWAt1896t2302Part22.paid2262
  · exact Aux205LightWAt1896t2302Part23.paid2264
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part23.paid2266
  · exact Aux205LightWAt1896t2302Part23.paid2268
  · exact Aux205LightWAt1896t2302Part23.paid2270
  · exact Aux205LightWAt1896t2302Part23.paid2272
  · exact Aux205LightWAt1896t2302Part23.paid2274
  · exact Aux205LightWAt1896t2302Part23.paid2276
  · exact Aux205LightWAt1896t2302Part23.paid2278
  · exact Aux205LightWAt1896t2302Part24.paid2280
  · exact Aux205LightWAt1896t2302Part24.paid2282
  · exact Aux205LightWAt1896t2302Part24.paid2284
  · exact Aux205LightWAt1896t2302Part24.paid2286
  · exact Aux205LightWAt1896t2302Part24.paid2288
  · exact Aux205LightWAt1896t2302Part24.paid2290
  · exact Aux205LightWAt1896t2302Part24.paid2292
  · exact Aux205LightWAt1896t2302Part24.paid2294
  · exact Aux205LightWAt1896t2302Part25.paid2296
  · exact Aux205LightWAt1896t2302Part25.paid2298
  · exact Aux205LightWAt1896t2302Part25.paid2300
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 613) :
    PrimeHeightJob Aux205.row Aux205.job (Aux205.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux205LightWAt1896t2302Part25.paid2302
end ClosedCusp.Aux205Funding
end

-- SmoothPrices.MiddleAux.R205.Complete
section
namespace ClosedCusp.Aux205Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux205
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=613 := by decide +kernel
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
    exact block612 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding24.gain :=
  Aux205.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding24.credit pe) (by decide +kernel) NativeFunding24.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (207:ℚ) at ht
  have e : 207=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux205Funding
namespace ClosedCusp.Aux205Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 205 206 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux205Funding
end
