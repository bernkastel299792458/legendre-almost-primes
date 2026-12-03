import S8.MiddleRows.Wheel1453
import S8.MiddleRows.R206.B00
import S8.MiddleRows.R206.B13
import S8.MiddleRows.R206.B14
import S8.MiddleRows.R206.B15
import S8.MiddleRows.R206.B16
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R206.Wheel01
section
section
namespace ClosedCusp.Aux206LightWAt1896t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At206To207Span6 Aux206WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1992
def C1992 : List (ℕ×ℕ) := [(258707,31156),(261398,31340),(263319,31666),(266110,31898),(268171,32236),(271163,32486),(274779,32849),(278868,33287),(283264,33782),(287899,34314),(292556,34824)]
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1320308287090000000 280701000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1453.wheel.CapTable C1992 := SumWheel293.capDivisor _ (by decide +kernel) C1992 [(112,407),(26,408),(115,408),(75,409),(131,409),(100,410),(59,411),(37,412),(36,413),(50,414),(54,415)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
def C1994 : List (ℕ×ℕ) := [(241978,29201),(243488,29452),(245914,29636),(247724,29931),(250224,30151),(253386,30455),(257144,30840),(259842,31298),(262801,31626),(266644,31986),(270969,32454),(272814,32746)]
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1318055864388000000 280057000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1453.wheel.CapTable C1994 := SumWheel293.capDivisor _ (by decide +kernel) C1994 [(79,403),(120,403),(82,404),(128,404),(101,405),(48,406),(1,407),(129,407),(112,408),(103,409),(91,410),(411,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
private def C1996p0q : List (ℕ×ℕ) := [(187,27279),(176,27366),(210,27450),(196,27547),(225,27645),(245,27744),(315,27851),(314,27976),(341,28130),(337,28280),(380,28448),(423,28613),(458,28802),(478,29007),(523,29225),(0,29463)]
private def C1996p0 := absTableU 4 56130 C1996p0q
private theorem C1996p0Bound : p1453.wheel.CapTable C1996p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 56130 C1996p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C1996p1q : List (ℕ×ℕ) := [(603,29701),(605,29975),(671,30256),(231,30541),(0,30655)]
private def C1996p1 := absTableU 4 61487 C1996p1q
private theorem C1996p1Bound : p1453.wheel.CapTable C1996p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 61487 C1996p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C1996 : List (ℕ×ℕ) := (C1996p0++C1996p1)
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1311589701081000000 279415000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1453.wheel.CapTable C1996 := (PhysicalCap.append C1996p0Bound C1996p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
private def C1998p0q : List (ℕ×ℕ) := [(86,25528),(158,25571),(185,25654),(208,25722),(201,25819),(233,25906),(231,26024),(265,26133),(259,26248),(307,26373),(342,26509),(370,26661),(381,26830),(418,27003),(433,27197),(0,27392)]
private def C1998p0 := absTableU 4 52279 C1998p0q
private theorem C1998p0Bound : p1453.wheel.CapTable C1998p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 52279 C1998p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C1998p1q : List (ℕ×ℕ) := [(521,27606),(478,27844),(613,28048),(642,28327),(215,28623),(0,28727)]
private def C1998p1 := absTableU 4 56836 C1998p1q
private theorem C1998p1Bound : p1453.wheel.CapTable C1998p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 56836 C1998p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C1998 : List (ℕ×ℕ) := (C1998p0++C1998p1)
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1309207505347000000 278775000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1453.wheel.CapTable C1998 := (PhysicalCap.append C1998p0Bound C1998p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2000
private def C2000p0q : List (ℕ×ℕ) := [(138,23949),(164,24003),(116,24079),(173,24134),(185,24213),(211,24297),(213,24394),(218,24494),(264,24595),(294,24713),(306,24843),(326,24986),(367,25139),(391,25301),(406,25479),(0,25664)]
private def C2000p0 := absTableU 4 48785 C2000p0q
private theorem C2000p0Bound : p1453.wheel.CapTable C2000p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 48785 C2000p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2000p1q : List (ℕ×ℕ) := [(491,25875),(515,26103),(541,26338),(540,26582),(180,26827),(0,26908)]
private def C2000p1 := absTableU 4 53035 C2000p1q
private theorem C2000p1Bound : p1453.wheel.CapTable C2000p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 53035 C2000p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2000 : List (ℕ×ℕ) := (C2000p0++C2000p1)
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1306726360008000000 278137000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1453.wheel.CapTable C2000 := (PhysicalCap.append C2000p0Bound C2000p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
private def C2002p0q : List (ℕ×ℕ) := [(161,22451),(179,22522),(150,22604),(167,22679),(195,22759),(215,22846),(240,22941),(267,23052),(305,23173),(300,23304),(313,23450),(342,23602),(340,23759),(365,23928),(392,24087),(0,24267)]
private def C2002p0 := absTableU 4 45554 C2002p0q
private theorem C2002p0Bound : p1453.wheel.CapTable C2002p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 45554 C2002p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2002p1q : List (ℕ×ℕ) := [(479,24468),(455,24683),(523,24890),(184,25134),(0,25215)]
private def C2002p1 := absTableU 4 49930 C2002p1q
private theorem C2002p1Bound : p1453.wheel.CapTable C2002p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 49930 C2002p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2002 : List (ℕ×ℕ) := (C2002p0++C2002p1)
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1304047375688000000 277501000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1453.wheel.CapTable C2002 := (PhysicalCap.append C2002p0Bound C2002p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2004
private def C2004p0q : List (ℕ×ℕ) := [(153,21024),(149,21093),(171,21161),(193,21249),(160,21336),(206,21412),(214,21509),(257,21609),(251,21723),(288,21842),(296,21977),(330,22114),(385,22261),(412,22433),(445,22620),(0,22826)]
private def C2004p0 := absTableU 4 42451 C2004p0q
private theorem C2004p0Bound : p1453.wheel.CapTable C2004p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 42451 C2004p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2004p1q : List (ℕ×ℕ) := [(546,23042),(528,23284),(171,23545),(0,23616)]
private def C2004p1 := absTableU 4 46847 C2004p1q
private theorem C2004p1Bound : p1453.wheel.CapTable C2004p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 46847 C2004p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2004 : List (ℕ×ℕ) := (C2004p0++C2004p1)
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1302275686668000000 276867000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1453.wheel.CapTable C2004 := (PhysicalCap.append C2004p0Bound C2004p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
private def C2006p0q : List (ℕ×ℕ) := [(80,19708),(104,19747),(112,19794),(129,19831),(118,19899),(168,19959),(153,20030),(178,20110),(200,20189),(230,20281),(249,20381),(252,20497),(274,20617),(288,20746),(308,20881),(0,21029)]
private def C2006p0 := absTableU 4 39603 C2006p0q
private theorem C2006p0Bound : p1453.wheel.CapTable C2006p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 39603 C2006p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2006p1q : List (ℕ×ℕ) := [(356,21174),(328,21341),(313,21500),(410,21649),(434,21830),(222,22026),(0,22131)]
private def C2006p1 := absTableU 4 42781 C2006p1q
private theorem C2006p1Bound : p1453.wheel.CapTable C2006p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 42781 C2006p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2006 : List (ℕ×ℕ) := (C2006p0++C2006p1)
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1298351843795000000 276234000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1453.wheel.CapTable C2006 := (PhysicalCap.append C2006p0Bound C2006p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux206LightWAt1896t2302Part6
end
section
namespace ClosedCusp.Aux206LightWAt1896t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At206To207Span6 Aux206WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2008
private def C2008p0q : List (ℕ×ℕ) := [(135,18464),(150,18522),(146,18594),(194,18663),(167,18742),(153,18833),(175,18906),(210,19001),(234,19087),(259,19193),(261,19315),(287,19446),(308,19575),(346,19716),(381,19871),(0,20047)]
private def C2008p0 := absTableU 4 36929 C2008p0q
private theorem C2008p0Bound : p1453.wheel.CapTable C2008p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 36929 C2008p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2008p1q : List (ℕ×ℕ) := [(451,20217),(457,20424),(196,20635),(0,20728)]
private def C2008p1 := absTableU 4 40716 C2008p1q
private theorem C2008p1Bound : p1453.wheel.CapTable C2008p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 40716 C2008p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2008 : List (ℕ×ℕ) := (C2008p0++C2008p1)
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1296868324375000000 275604000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1453.wheel.CapTable C2008 := (PhysicalCap.append C2008p0Bound C2008p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
private def C2010p0q : List (ℕ×ℕ) := [(71,17325),(102,17354),(122,17411),(137,17465),(161,17528),(168,17598),(165,17683),(188,17765),(210,17846),(216,17940),(255,18052),(280,18162),(264,18292),(308,18429),(328,18567),(0,18714)]
private def C2010p0 := absTableU 4 34497 C2010p0q
private theorem C2010p0Bound : p1453.wheel.CapTable C2010p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 34497 C2010p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2010p1q : List (ℕ×ℕ) := [(352,18867),(389,19036),(334,19204),(136,19372),(0,19433)]
private def C2010p1 := absTableU 4 37786 C2010p1q
private theorem C2010p1Bound : p1453.wheel.CapTable C2010p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 37786 C2010p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2010 : List (ℕ×ℕ) := (C2010p0++C2010p1)
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1293707145229000000 274975000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1453.wheel.CapTable C2010 := (PhysicalCap.append C2010p0Bound C2010p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
private def C2012p0q : List (ℕ×ℕ) := [(108,16245),(101,16297),(107,16344),(117,16395),(128,16448),(170,16518),(173,16585),(191,16669),(216,16760),(214,16857),(238,16967),(253,17075),(284,17196),(309,17324),(327,17468),(0,17623)]
private def C2012p0 := absTableU 4 32183 C2012p0q
private theorem C2012p0Bound : p1453.wheel.CapTable C2012p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 32183 C2012p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2012p1q : List (ℕ×ℕ) := [(373,17785),(377,17958),(126,18138),(0,18193)]
private def C2012p1 := absTableU 4 35490 C2012p1q
private theorem C2012p1Bound : p1453.wheel.CapTable C2012p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 35490 C2012p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2012 : List (ℕ×ℕ) := (C2012p0++C2012p1)
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1291465844324000000 274349000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1453.wheel.CapTable C2012 := (PhysicalCap.append C2012p0Bound C2012p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
private def C2014p0q : List (ℕ×ℕ) := [(100,15211),(133,15259),(118,15322),(147,15383),(155,15451),(173,15526),(187,15606),(183,15694),(207,15787),(215,15884),(231,15986),(260,16099),(286,16214),(288,16350),(356,16484),(0,16642)]
private def C2014p0 := absTableU 4 29993 C2014p0q
private theorem C2014p0Bound : p1453.wheel.CapTable C2014p0 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 29993 C2014p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
private def C2014p1q : List (ℕ×ℕ) := [(362,16804),(176,16976),(0,17056)]
private def C2014p1 := absTableU 4 33375 C2014p1q
private theorem C2014p1Bound : p1453.wheel.CapTable C2014p1 := QuotientTable.certify_fast p1453 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1453 33375 C2014p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1453 (by decide +kernel)
def C2014 : List (ℕ×ℕ) := (C2014p0++C2014p1)
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1289481559144000000 273724000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1453.wheel.CapTable C2014 := (PhysicalCap.append C2014p0Bound C2014p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2016
private def C2016p0q : List (ℕ×ℕ) := [(165,14187),(212,14232),(212,14281),(225,14336),(264,14386),(270,14448),(286,14512),(338,14581),(372,14659),(367,14743),(432,14839),(424,14933),(511,15035),(511,15152),(554,15278),(0,15413)]
private def C2016p0 := absTableU 2 55947 C2016p0q
private theorem C2016p0Bound : p1453.wheel.CapTable C2016p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 55947 C2016p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2016p1q : List (ℕ×ℕ) := [(575,15554),(627,15690),(332,15833),(0,15914)]
private def C2016p1 := absTableU 2 61716 C2016p1q
private theorem C2016p1Bound : p1453.wheel.CapTable C2016p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 61716 C2016p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2016 : List (ℕ×ℕ) := (C2016p0++C2016p1)
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1280518683606000000 273102000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1453.wheel.CapTable C2016 := (PhysicalCap.append C2016p0Bound C2016p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
private def C2018p0q : List (ℕ×ℕ) := [(202,13303),(223,13344),(187,13402),(322,13452),(325,13511),(299,13595),(329,13668),(334,13754),(349,13837),(379,13925),(449,14014),(480,14109),(511,14223),(591,14350),(592,14481),(0,14625)]
private def C2018p0 := absTableU 2 52196 C2018p0q
private theorem C2018p0Bound : p1453.wheel.CapTable C2018p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 52196 C2018p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2018p1q : List (ℕ×ℕ) := [(595,14775),(0,14906)]
private def C2018p1 := absTableU 2 58388 C2018p1q
private theorem C2018p1Bound : p1453.wheel.CapTable C2018p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 58388 C2018p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2018 : List (ℕ×ℕ) := (C2018p0++C2018p1)
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1278194955294000000 272481000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1453.wheel.CapTable C2018 := (PhysicalCap.append C2018p0Bound C2018p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(123,12478),(137,12506),(160,12545),(196,12579),(211,12618),(250,12670),(309,12728),(317,12792),(351,12872),(347,12952),(408,13037),(393,13132),(453,13235),(452,13335),(531,13454),(0,13572)]
private def C2020p0 := absTableU 2 48695 C2020p0q
private theorem C2020p0Bound : p1453.wheel.CapTable C2020p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 48695 C2020p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(573,13705),(530,13851),(0,13975)]
private def C2020p1 := absTableU 2 53899 C2020p1q
private theorem C2020p1Bound : p1453.wheel.CapTable C2020p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 53899 C2020p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++C2020p1)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1274788531369000000 271862000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1453.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound C2020p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(141,11686),(181,11722),(176,11765),(245,11805),(218,11859),(234,11919),(269,11980),(265,12038),(290,12110),(321,12176),(359,12253),(398,12338),(393,12428),(470,12532),(472,12634),(0,12749)]
private def C2022p0 := absTableU 2 45414 C2022p0q
private theorem C2022p0Bound : p1453.wheel.CapTable C2022p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 45414 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(557,12879),(303,13014),(0,13080)]
private def C2022p1 := absTableU 2 50430 C2022p1q
private theorem C2022p1Bound : p1453.wheel.CapTable C2022p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 50430 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++C2022p1)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1272322038185000000 271245000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1453.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound C2022p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux206LightWAt1896t2302Part7
end
section
namespace ClosedCusp.Aux206LightWAt1896t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At206To207Span6 Aux206WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(187,10975),(195,11022),(194,11072),(226,11118),(251,11168),(254,11231),(279,11294),(284,11364),(324,11435),(361,11510),(392,11595),(421,11688),(426,11783),(448,11889),(476,12004),(0,12118)]
private def C2024p0 := absTableU 2 42460 C2024p0q
private theorem C2024p0Bound : p1453.wheel.CapTable C2024p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 42460 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(135,12238),(0,12265)]
private def C2024p1 := absTableU 2 47695 C2024p1q
private theorem C2024p1Bound : p1453.wheel.CapTable C2024p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 47695 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++C2024p1)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1269665249564000000 270630000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1453.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound C2024p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(149,10266),(150,10297),(172,10341),(187,10381),(206,10422),(240,10473),(247,10530),(251,10593),(271,10657),(291,10722),(307,10793),(341,10868),(367,10949),(385,11038),(418,11133),(0,11227)]
private def C2026p0 := absTableU 2 39511 C2026p0q
private theorem C2026p0Bound : p1453.wheel.CapTable C2026p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 39511 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(412,11325),(275,11431),(0,11501)]
private def C2026p1 := absTableU 2 43915 C2026p1q
private theorem C2026p1Bound : p1453.wheel.CapTable C2026p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 43915 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++C2026p1)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1266296022251000000 270016000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1453.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound C2026p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(136,9624),(147,9660),(157,9696),(193,9731),(195,9777),(211,9827),(216,9877),(238,9933),(246,9990),(302,10054),(335,10119),(365,10198),(374,10287),(404,10383),(449,10477),(0,10584)]
private def C2028p0 := absTableU 2 36863 C2028p0q
private theorem C2028p0Bound : p1453.wheel.CapTable C2028p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 36863 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(318,10693),(0,10775)]
private def C2028p1 := absTableU 2 41275 C2028p1q
private theorem C2028p1Bound : p1453.wheel.CapTable C2028p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 41275 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++C2028p1)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1263469492873000000 269405000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p1453.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound C2028p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(119,9036),(117,9065),(147,9092),(155,9129),(167,9167),(198,9207),(236,9252),(242,9306),(244,9368),(266,9432),(282,9493),(310,9567),(362,9641),(383,9724),(371,9818),(0,9909)]
private def C2030p0 := absTableU 2 34420 C2030p0q
private theorem C2030p0Bound : p1453.wheel.CapTable C2030p0 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 34420 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(341,10011),(0,10093)]
private def C2030p1 := absTableU 2 38445 C2030p1q
private theorem C2030p1Bound : p1453.wheel.CapTable C2030p1 := QuotientTable.certify_fast p1453 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1453 38445 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1453 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++C2030p1)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1260664536592000000 268795000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p1453.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound C2030p1Bound)
  exact RowWheel.cap_paid (domain:=p1453.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(128,8459),(152,8484),(147,8524),(148,8564),(173,8602),(216,8644),(234,8689),(237,8747),(236,8808),(248,8872),(257,8934),(294,9000),(290,9069),(336,9143),(396,9221),(0,9312)]
private def C2032p0 := absTableU 2 32073 C2032p0q
private theorem C2032p0Bound : p113.wheel.CapTable C2032p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32073 C2032p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(236,9408),(0,9461)]
private def C2032p1 := absTableU 2 35933 C2032p1q
private theorem C2032p1Bound : p113.wheel.CapTable C2032p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35933 C2032p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := (C2032p0++C2032p1)
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1257698861939000000 268187000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p113.wheel.CapTable C2032 := (PhysicalCap.append C2032p0Bound C2032p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(131,7935),(127,7967),(139,8001),(137,8037),(149,8064),(178,8111),(218,8151),(218,8197),(222,8256),(244,8315),(240,8373),(262,8439),(281,8499),(294,8573),(352,8646),(0,8723)]
private def C2034p0 := absTableU 2 29976 C2034p0q
private theorem C2034p0Bound : p113.wheel.CapTable C2034p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29976 C2034p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(218,8806),(0,8865)]
private def C2034p1 := absTableU 2 33510 C2034p1q
private theorem C2034p1Bound : p113.wheel.CapTable C2034p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33510 C2034p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := (C2034p0++C2034p1)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1253563617254000000 267581000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p113.wheel.CapTable C2034 := (PhysicalCap.append C2034p0Bound C2034p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl .leaf job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(79,7433),(25,7448),(67,7454),(8,7470),(8,7474),(68,7476),(33,7495),(40,7498),(6,7514),(6,7516),(15,7518),(49,7519),(12,7534),(5,7537),(0,7538),(14,7539),(55,7542),(2,7554),(7,7555),(3,7557),(17,7558),(3,7562),(15,7564),(27,7569),(17,7575),(1,7580),(14,7581),(7,7586),(23,7590),(4,7594),(2,7596),(2,7598),(9,7599),(13,7604),(12,7606),(11,7608),(4,7610),(0,7611),(13,7612),(17,7615),(17,7618),(3,7622),(4,7623),(5,7625),(1,7627),(1,7628),(8,7629),(10,7631),(6,7635),(4,7639),(0,7641),(2,7642),(3,7643),(19,7644),(7,7647),(6,7648),(13,7650),(9,7653),(1,7654),(2,7655),(9,7656),(2,7660),(5,7661),(39,7663),(6,7665),(0,7666),(11,7667),(4,7672),(6,7673),(2,7675),(9,7676),(7,7677),(1,7681),(18,7682),(2,7686),(2,7687),(13,7689),(2,7693),(0,7694),(9,7695),(6,7696),(4,7697),(18,7698),(5,7702),(8,7705),(8,7707),(6,7708),(1,7710),(16,7712),(2,7715),(4,7716),(7,7718),(24,7720),(11,7723),(2,7726),(1,7727),(12,7728),(37,7732),(2,7737),(3,7738),(5,7739),(0,7742),(1,7743),(4,7744),(2,7745),(3,7746),(4,7747),(11,7749),(8,7752),(16,7756),(9,7761),(0,7762),(19,7763),(13,7764),(1,7766),(13,7768),(0,7769),(8,7770),(5,7773),(1,7778),(0,7779),(4,7780),(15,7781),(4,7785),(14,7786),(0,7790),(4,7791),(8,7792),(0,7794),(11,7795),(3,7796),(12,7797),(0,7799),(3,7800),(4,7801),(14,7802),(14,7804),(4,7808),(0,7809),(7,7810),(2,7813),(3,7815),(2,7816),(2,7819),(1,7820),(18,7821),(4,7824),(9,7825),(1,7827),(21,7828),(8,7833),(13,7834),(9,7835),(8,7838),(12,7840),(4,7842),(5,7844),(21,7848),(16,7851),(19,7854),(0,7857),(1,7858),(0,7859),(18,7861),(7,7864),(21,7866),(3,7873),(10,7874),(6,7878),(14,7879),(24,7883),(2,7887),(2,7888),(1,7889),(2,7890),(9,7891),(14,7895),(32,7899),(7,7905),(3,7908),(6,7909),(6,7911),(11,7913),(7,7917),(7,7919),(11,7921),(1,7924),(30,7925),(20,7930),(4,7933),(11,7933),(20,7937),(12,7940),(32,7945),(1,7950),(2,7952),(5,7954),(2,7955),(10,7956),(3,7959),(29,7961),(3,7967),(3,7968),(2,7970),(1,7971),(34,7972),(0,7981),(2,7982),(13,7984),(19,7987),(39,7993),(4,8000),(6,8003),(9,8005),(1,8010),(3,8011),(31,8013),(9,8018),(1,8020),(9,8021),(38,8023),(1,8031),(3,8032),(5,8032),(10,8034),(44,8037),(8,8049),(6,8052),(15,8055),(60,8057),(2,8065),(0,8066),(1,8067),(10,8069),(20,8073),(52,8081),(1,8091),(6,8093),(24,8096),(2,8105),(8,8106),(10,8109),(37,8110),(2,8120),(47,8121),(13,8134),(3,8136),(2,8137),(0,8139),(25,8140),(51,8148),(49,8155),(12,8167),(14,8172),(16,8175),(4,8178),(33,8181),(16,8182),(49,8185),(49,8197),(39,8210),(9,8217),(61,8222),(39,8239),(32,8250),(53,8260),(13,8273),(101,8278),(0,8307)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(79,7433),(25,7448),(67,7454),(8,7470),(8,7474),(68,7476),(33,7495),(40,7498),(6,7514),(6,7516),(15,7518),(49,7519),(12,7534),(5,7537),(0,7538),(14,7539)]
private def wheel2036At0Caps := absTableU 2 27915 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27915 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(55,7542),(2,7554),(7,7555),(3,7557),(17,7558),(3,7562),(15,7564),(27,7569),(17,7575),(1,7580),(14,7581),(7,7586),(23,7590),(4,7594),(2,7596),(2,7598)]
private def wheel2036At16Caps := absTableU 2 28366 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28366 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(9,7599),(13,7604),(12,7606),(11,7608),(4,7610),(0,7611),(13,7612),(17,7615),(17,7618),(3,7622),(4,7623),(5,7625),(1,7627),(1,7628),(8,7629),(10,7631)]
private def wheel2036At32Caps := absTableU 2 28581 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28581 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(6,7635),(4,7639),(0,7641),(2,7642),(3,7643),(19,7644),(7,7647),(6,7648),(13,7650),(9,7653),(1,7654),(2,7655),(9,7656),(2,7660),(5,7661),(39,7663)]
private def wheel2036At48Caps := absTableU 2 28725 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28725 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(6,7665),(0,7666),(11,7667),(4,7672),(6,7673),(2,7675),(9,7676),(7,7677),(1,7681),(18,7682),(2,7686),(2,7687),(13,7689),(2,7693),(0,7694),(9,7695)]
private def wheel2036At64Caps := absTableU 2 28868 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28868 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(6,7696),(4,7697),(18,7698),(5,7702),(8,7705),(8,7707),(6,7708),(1,7710),(16,7712),(2,7715),(4,7716),(7,7718),(24,7720),(11,7723),(2,7726),(1,7727)]
private def wheel2036At80Caps := absTableU 2 28976 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28976 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(12,7728),(37,7732),(2,7737),(3,7738),(5,7739),(0,7742),(1,7743),(4,7744),(2,7745),(3,7746),(4,7747),(11,7749),(8,7752),(16,7756),(9,7761),(0,7762)]
private def wheel2036At96Caps := absTableU 2 29115 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29115 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(19,7763),(13,7764),(1,7766),(13,7768),(0,7769),(8,7770),(5,7773),(1,7778),(0,7779),(4,7780),(15,7781),(4,7785),(14,7786),(0,7790),(4,7791),(8,7792)]
private def wheel2036At112Caps := absTableU 2 29248 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29248 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(0,7794),(11,7795),(3,7796),(12,7797),(0,7799),(3,7800),(4,7801),(14,7802),(14,7804),(4,7808),(0,7809),(7,7810),(2,7813),(3,7815),(2,7816),(2,7819)]
private def wheel2036At128Caps := absTableU 2 29373 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29373 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(1,7820),(18,7821),(4,7824),(9,7825),(1,7827),(21,7828),(8,7833),(13,7834),(9,7835),(8,7838),(12,7840),(4,7842),(5,7844),(21,7848),(16,7851),(19,7854)]
private def wheel2036At144Caps := absTableU 2 29470 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29470 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(0,7857),(1,7858),(0,7859),(18,7861),(7,7864),(21,7866),(3,7873),(10,7874),(6,7878),(14,7879),(24,7883),(2,7887),(2,7888),(1,7889),(2,7890),(9,7891)]
private def wheel2036At160Caps := absTableU 2 29655 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29655 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(14,7895),(32,7899),(7,7905),(3,7908),(6,7909),(6,7911),(11,7913),(7,7917),(7,7919),(11,7921),(1,7924),(30,7925),(20,7930),(4,7933),(11,7933),(20,7937)]
private def wheel2036At176Caps := absTableU 2 29791 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29791 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(12,7940),(32,7945),(1,7950),(2,7952),(5,7954),(2,7955),(10,7956),(3,7959),(29,7961),(3,7967),(3,7968),(2,7970),(1,7971),(34,7972),(0,7981),(2,7982)]
private def wheel2036At192Caps := absTableU 2 29997 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29997 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(13,7984),(19,7987),(39,7993),(4,8000),(6,8003),(9,8005),(1,8010),(3,8011),(31,8013),(9,8018),(1,8020),(9,8021),(38,8023),(1,8031),(3,8032),(5,8032)]
private def wheel2036At208Caps := absTableU 2 30154 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30154 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(10,8034),(44,8037),(8,8049),(6,8052),(15,8055),(60,8057),(2,8065),(0,8066),(1,8067),(10,8069),(20,8073),(52,8081),(1,8091),(6,8093),(24,8096),(2,8105)]
private def wheel2036At224Caps := absTableU 2 30361 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30361 wheel2036At224Qs (by decide +kernel)
private def wheel2036At240Qs : List (ℕ×ℕ) := [(8,8106),(10,8109),(37,8110),(2,8120),(47,8121),(13,8134),(3,8136),(2,8137),(0,8139),(25,8140),(51,8148),(49,8155),(12,8167),(14,8172),(16,8175),(4,8178)]
private def wheel2036At240Caps := absTableU 2 30638 wheel2036At240Qs
private theorem wheel2036At240 : p109.wheel.CapTable wheel2036At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30638 wheel2036At240Qs (by decide +kernel)
private def wheel2036At256Qs : List (ℕ×ℕ) := [(33,8181),(16,8182),(49,8185),(49,8197),(39,8210),(9,8217),(61,8222),(39,8239),(32,8250),(53,8260),(13,8273),(101,8278),(0,8307)]
private def wheel2036At256Caps := absTableU 2 30947 wheel2036At256Qs
private theorem wheel2036At256 : p109.wheel.CapTable wheel2036At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30947 wheel2036At256Qs (by decide +kernel)
def C2036 : List (ℕ×ℕ) := [wheel2036At0Caps,wheel2036At16Caps,wheel2036At32Caps,wheel2036At48Caps,wheel2036At64Caps,wheel2036At80Caps,wheel2036At96Caps,wheel2036At112Caps,wheel2036At128Caps,wheel2036At144Caps,wheel2036At160Caps,wheel2036At176Caps,wheel2036At192Caps,wheel2036At208Caps,wheel2036At224Caps,wheel2036At240Caps,wheel2036At256Caps].flatten
private theorem caps2036 : p109.wheel.CapTable C2036 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2036At256 item hit
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1243424127762000000 266977000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(91,6974),(0,6994),(86,6995),(4,7015),(0,7017),(67,7018),(9,7036),(16,7038),(3,7041),(40,7044),(8,7055),(9,7056),(26,7060),(9,7067),(16,7070),(4,7075),(23,7076),(51,7082),(3,7091),(9,7094),(24,7096),(14,7097),(28,7104),(10,7112),(12,7114),(1,7117),(6,7118),(33,7120),(14,7126),(1,7133),(5,7134),(11,7137),(13,7138),(6,7139),(7,7141),(15,7144),(11,7151),(6,7154),(2,7155),(11,7156),(5,7159),(2,7162),(8,7163),(4,7165),(14,7167),(11,7172),(0,7173),(22,7174),(11,7179),(14,7182),(1,7185),(1,7186),(16,7188),(20,7191),(9,7196),(2,7200),(1,7201),(29,7202),(2,7204),(3,7206),(5,7207),(4,7211),(9,7214),(20,7216),(13,7217),(2,7222),(6,7223),(4,7225),(4,7226),(0,7228),(9,7229),(4,7232),(6,7233),(3,7234),(4,7237),(16,7239),(5,7243),(2,7246),(8,7247),(14,7248),(11,7249),(0,7251),(1,7252),(12,7253),(16,7254),(0,7256),(11,7257),(13,7260),(0,7263),(13,7264),(2,7268),(0,7269),(8,7270),(0,7275),(23,7276),(6,7277),(7,7279),(14,7281),(6,7283),(0,7285),(10,7286),(5,7287),(0,7290),(11,7291),(10,7292),(5,7295),(0,7296),(1,7297),(5,7298),(25,7300),(3,7305),(27,7306),(4,7312),(9,7314),(4,7319),(0,7320),(14,7322),(6,7324),(6,7326),(9,7329),(23,7331),(10,7335),(3,7338),(6,7340),(0,7341),(2,7342),(5,7343),(2,7346),(0,7347),(5,7348),(4,7349),(3,7351),(4,7353),(6,7355),(4,7356),(0,7359),(13,7360),(5,7362),(27,7363),(22,7366),(2,7368),(0,7369),(3,7370),(10,7372),(14,7373),(16,7375),(7,7378),(9,7381),(9,7385),(1,7387),(5,7388),(8,7390),(11,7393),(5,7396),(19,7399),(3,7401),(11,7403),(26,7407),(9,7412),(14,7414),(1,7416),(11,7418),(3,7423),(18,7425),(11,7430),(9,7432),(4,7433),(0,7435),(1,7436),(23,7437),(31,7440),(20,7445),(7,7450),(15,7451),(12,7455),(3,7457),(2,7459),(32,7460),(15,7469),(1,7472),(12,7473),(2,7477),(7,7478),(0,7481),(6,7483),(28,7484),(16,7488),(2,7493),(41,7495),(14,7500),(11,7508),(3,7511),(15,7513),(42,7518),(0,7527),(0,7528),(4,7528),(22,7529),(2,7535),(24,7536),(34,7542),(0,7550),(25,7550),(19,7556),(10,7560),(15,7564),(16,7569),(22,7573),(11,7579),(22,7584),(4,7591),(28,7593),(6,7602),(10,7604),(42,7605),(7,7613),(2,7616),(19,7617),(22,7619),(14,7626),(17,7631),(12,7639),(23,7644),(21,7648),(21,7652),(48,7658),(37,7665),(12,7675),(41,7677),(54,7692),(37,7703),(51,7714),(0,7724),(40,7725),(93,7736),(74,7761),(19,7776),(0,7784)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(91,6974),(0,6994),(86,6995),(4,7015),(0,7017),(67,7018),(9,7036),(16,7038),(3,7041),(40,7044),(8,7055),(9,7056),(26,7060),(9,7067),(16,7070),(4,7075)]
private def wheel2038At0Caps := absTableU 2 26056 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26056 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(23,7076),(51,7082),(3,7091),(9,7094),(24,7096),(14,7097),(28,7104),(10,7112),(12,7114),(1,7117),(6,7118),(33,7120),(14,7126),(1,7133),(5,7134),(11,7137)]
private def wheel2038At16Caps := absTableU 2 26460 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26460 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(13,7138),(6,7139),(7,7141),(15,7144),(11,7151),(6,7154),(2,7155),(11,7156),(5,7159),(2,7162),(8,7163),(4,7165),(14,7167),(11,7172),(0,7173),(22,7174)]
private def wheel2038At32Caps := absTableU 2 26721 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26721 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(11,7179),(14,7182),(1,7185),(1,7186),(16,7188),(20,7191),(9,7196),(2,7200),(1,7201),(29,7202),(2,7204),(3,7206),(5,7207),(4,7211),(9,7214),(20,7216)]
private def wheel2038At48Caps := absTableU 2 26874 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26874 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(13,7217),(2,7222),(6,7223),(4,7225),(4,7226),(0,7228),(9,7229),(4,7232),(6,7233),(3,7234),(4,7237),(16,7239),(5,7243),(2,7246),(8,7247),(14,7248)]
private def wheel2038At64Caps := absTableU 2 27037 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27037 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(11,7249),(0,7251),(1,7252),(12,7253),(16,7254),(0,7256),(11,7257),(13,7260),(0,7263),(13,7264),(2,7268),(0,7269),(8,7270),(0,7275),(23,7276),(6,7277)]
private def wheel2038At80Caps := absTableU 2 27153 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27153 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(7,7279),(14,7281),(6,7283),(0,7285),(10,7286),(5,7287),(0,7290),(11,7291),(10,7292),(5,7295),(0,7296),(1,7297),(5,7298),(25,7300),(3,7305),(27,7306)]
private def wheel2038At96Caps := absTableU 2 27285 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27285 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(4,7312),(9,7314),(4,7319),(0,7320),(14,7322),(6,7324),(6,7326),(9,7329),(23,7331),(10,7335),(3,7338),(6,7340),(0,7341),(2,7342),(5,7343),(2,7346)]
private def wheel2038At112Caps := absTableU 2 27430 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27430 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(0,7347),(5,7348),(4,7349),(3,7351),(4,7353),(6,7355),(4,7356),(0,7359),(13,7360),(5,7362),(27,7363),(22,7366),(2,7368),(0,7369),(3,7370),(10,7372)]
private def wheel2038At128Caps := absTableU 2 27549 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27549 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(14,7373),(16,7375),(7,7378),(9,7381),(9,7385),(1,7387),(5,7388),(8,7390),(11,7393),(5,7396),(19,7399),(3,7401),(11,7403),(26,7407),(9,7412),(14,7414)]
private def wheel2038At144Caps := absTableU 2 27673 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27673 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(1,7416),(11,7418),(3,7423),(18,7425),(11,7430),(9,7432),(4,7433),(0,7435),(1,7436),(23,7437),(31,7440),(20,7445),(7,7450),(15,7451),(12,7455),(3,7457)]
private def wheel2038At160Caps := absTableU 2 27856 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27856 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(2,7459),(32,7460),(15,7469),(1,7472),(12,7473),(2,7477),(7,7478),(0,7481),(6,7483),(28,7484),(16,7488),(2,7493),(41,7495),(14,7500),(11,7508),(3,7511)]
private def wheel2038At176Caps := absTableU 2 28041 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28041 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(15,7513),(42,7518),(0,7527),(0,7528),(4,7528),(22,7529),(2,7535),(24,7536),(34,7542),(0,7550),(25,7550),(19,7556),(10,7560),(15,7564),(16,7569),(22,7573)]
private def wheel2038At192Caps := absTableU 2 28249 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28249 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(11,7579),(22,7584),(4,7591),(28,7593),(6,7602),(10,7604),(42,7605),(7,7613),(2,7616),(19,7617),(22,7619),(14,7626),(17,7631),(12,7639),(23,7644),(21,7648)]
private def wheel2038At208Caps := absTableU 2 28515 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28515 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(21,7652),(48,7658),(37,7665),(12,7675),(41,7677),(54,7692),(37,7703),(51,7714),(0,7724),(40,7725),(93,7736),(74,7761),(19,7776),(0,7784)]
private def wheel2038At224Caps := absTableU 2 28791 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28791 wheel2038At224Qs (by decide +kernel)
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
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1241474589182000000 266375000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux206LightWAt1896t2302Part8
end
section
namespace ClosedCusp.Aux206LightWAt1896t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At206To207Span6 Aux206WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(77,6544),(27,6563),(58,6568),(11,6582),(40,6587),(5,6597),(24,6600),(14,6608),(47,6614),(7,6620),(16,6623),(19,6627),(13,6632),(3,6638),(25,6639),(23,6645),(29,6649),(1,6658),(11,6659),(27,6661),(8,6666),(33,6669),(4,6677),(29,6679),(33,6682),(1,6691),(9,6692),(8,6696),(8,6697),(15,6700),(15,6703),(17,6708),(17,6713),(8,6715),(26,6720),(13,6727),(2,6729),(7,6730),(3,6733),(22,6735),(10,6739),(3,6741),(4,6743),(3,6744),(22,6745),(4,6754),(3,6755),(18,6756),(2,6763),(1,6765),(9,6767),(19,6769),(9,6773),(2,6774),(7,6776),(5,6778),(9,6781),(13,6783),(20,6786),(4,6790),(1,6791),(10,6793),(8,6796),(12,6798),(12,6803),(6,6807),(0,6808),(8,6809),(6,6813),(10,6814),(2,6816),(10,6818),(0,6819),(5,6820),(2,6821),(5,6822),(4,6824),(11,6826),(1,6829),(9,6830),(0,6832),(1,6833),(14,6834),(1,6838),(10,6839),(1,6841),(1,6842),(4,6843),(4,6845),(7,6847),(2,6849),(4,6850),(6,6852),(15,6855),(8,6856),(5,6858),(2,6859),(8,6860),(25,6862),(20,6865),(0,6866),(1,6867),(6,6868),(12,6869),(5,6873),(16,6874),(3,6877),(19,6878),(1,6882),(28,6883),(8,6888),(1,6891),(9,6892),(7,6894),(4,6896),(1,6899),(1,6901),(3,6902),(25,6904),(2,6910),(2,6912),(6,6913),(7,6916),(15,6919),(14,6920),(32,6922),(4,6927),(6,6928),(7,6930),(6,6931),(5,6934),(10,6936),(2,6939),(11,6940),(18,6943),(20,6947),(18,6951),(0,6958),(11,6959),(6,6961),(5,6963),(16,6965),(2,6967),(2,6968),(34,6969),(42,6976),(5,6983),(6,6985),(1,6988),(10,6989),(7,6991),(1,6993),(0,6994),(3,6995),(37,6996),(25,7001),(10,7009),(8,7011),(18,7016),(33,7021),(4,7028),(14,7031),(10,7036),(15,7039),(2,7041),(0,7042),(17,7044),(31,7049),(3,7056),(5,7058),(3,7060),(34,7062),(27,7071),(21,7079),(45,7083),(3,7091),(6,7094),(2,7095),(24,7096),(19,7097),(17,7105),(5,7110),(36,7112),(3,7122),(36,7124),(10,7131),(36,7136),(3,7142),(38,7143),(14,7156),(27,7160),(6,7170),(12,7172),(22,7174),(42,7179),(68,7190),(13,7203),(2,7209),(12,7212),(40,7216),(32,7224),(86,7234),(33,7254),(38,7260),(13,7273),(86,7277),(0,7295)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(77,6544),(27,6563),(58,6568),(11,6582),(40,6587),(5,6597),(24,6600),(14,6608),(47,6614),(7,6620),(16,6623),(19,6627),(13,6632),(3,6638),(25,6639),(23,6645)]
private def wheel2040At0Caps := absTableU 2 24331 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24331 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(29,6649),(1,6658),(11,6659),(27,6661),(8,6666),(33,6669),(4,6677),(29,6679),(33,6682),(1,6691),(9,6692),(8,6696),(8,6697),(15,6700),(15,6703),(17,6708)]
private def wheel2040At16Caps := absTableU 2 24756 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24756 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(17,6713),(8,6715),(26,6720),(13,6727),(2,6729),(7,6730),(3,6733),(22,6735),(10,6739),(3,6741),(4,6743),(3,6744),(22,6745),(4,6754),(3,6755),(18,6756)]
private def wheel2040At32Caps := absTableU 2 25020 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25020 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(2,6763),(1,6765),(9,6767),(19,6769),(9,6773),(2,6774),(7,6776),(5,6778),(9,6781),(13,6783),(20,6786),(4,6790),(1,6791),(10,6793),(8,6796),(12,6798)]
private def wheel2040At48Caps := absTableU 2 25201 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25201 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(12,6803),(6,6807),(0,6808),(8,6809),(6,6813),(10,6814),(2,6816),(10,6818),(0,6819),(5,6820),(2,6821),(5,6822),(4,6824),(11,6826),(1,6829),(9,6830)]
private def wheel2040At64Caps := absTableU 2 25348 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25348 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(0,6832),(1,6833),(14,6834),(1,6838),(10,6839),(1,6841),(1,6842),(4,6843),(4,6845),(7,6847),(2,6849),(4,6850),(6,6852),(15,6855),(8,6856),(5,6858)]
private def wheel2040At80Caps := absTableU 2 25455 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25455 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(2,6859),(8,6860),(25,6862),(20,6865),(0,6866),(1,6867),(6,6868),(12,6869),(5,6873),(16,6874),(3,6877),(19,6878),(1,6882),(28,6883),(8,6888),(1,6891)]
private def wheel2040At96Caps := absTableU 2 25554 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25554 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(9,6892),(7,6894),(4,6896),(1,6899),(1,6901),(3,6902),(25,6904),(2,6910),(2,6912),(6,6913),(7,6916),(15,6919),(14,6920),(32,6922),(4,6927),(6,6928)]
private def wheel2040At112Caps := absTableU 2 25725 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25725 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(7,6930),(6,6931),(5,6934),(10,6936),(2,6939),(11,6940),(18,6943),(20,6947),(18,6951),(0,6958),(11,6959),(6,6961),(5,6963),(16,6965),(2,6967),(2,6968)]
private def wheel2040At128Caps := absTableU 2 25879 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25879 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(34,6969),(42,6976),(5,6983),(6,6985),(1,6988),(10,6989),(7,6991),(1,6993),(0,6994),(3,6995),(37,6996),(25,7001),(10,7009),(8,7011),(18,7016),(33,7021)]
private def wheel2040At144Caps := absTableU 2 26034 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26034 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(4,7028),(14,7031),(10,7036),(15,7039),(2,7041),(0,7042),(17,7044),(31,7049),(3,7056),(5,7058),(3,7060),(34,7062),(27,7071),(21,7079),(45,7083),(3,7091)]
private def wheel2040At160Caps := absTableU 2 26290 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26290 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(6,7094),(2,7095),(24,7096),(19,7097),(17,7105),(5,7110),(36,7112),(3,7122),(36,7124),(10,7131),(36,7136),(3,7142),(38,7143),(14,7156),(27,7160),(6,7170)]
private def wheel2040At176Caps := absTableU 2 26540 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26540 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(12,7172),(22,7174),(42,7179),(68,7190),(13,7203),(2,7209),(12,7212),(40,7216),(32,7224),(86,7234),(33,7254),(38,7260),(13,7273),(86,7277),(0,7295)]
private def wheel2040At192Caps := absTableU 2 26838 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26838 wheel2040At192Qs (by decide +kernel)
def C2040 : List (ℕ×ℕ) := [wheel2040At0Caps,wheel2040At16Caps,wheel2040At32Caps,wheel2040At48Caps,wheel2040At64Caps,wheel2040At80Caps,wheel2040At96Caps,wheel2040At112Caps,wheel2040At128Caps,wheel2040At144Caps,wheel2040At160Caps,wheel2040At176Caps,wheel2040At192Caps].flatten
private theorem caps2040 : p109.wheel.CapTable C2040 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1239254913850000000 265774000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(55,6125),(7,6139),(48,6142),(7,6154),(7,6155),(41,6160),(6,6170),(16,6171),(33,6178),(7,6184),(3,6186),(21,6187),(18,6195),(7,6198),(12,6199),(27,6203),(1,6212),(17,6213),(8,6214),(12,6216),(1,6220),(3,6221),(8,6223),(7,6225),(18,6227),(20,6231),(2,6235),(3,6236),(1,6239),(2,6240),(1,6241),(19,6242),(9,6248),(2,6249),(1,6252),(19,6253),(1,6254),(0,6256),(19,6257),(14,6261),(2,6263),(23,6265),(27,6266),(4,6273),(1,6275),(4,6276),(1,6278),(14,6279),(10,6282),(26,6284),(0,6288),(6,6289),(7,6292),(6,6295),(11,6297),(2,6301),(4,6302),(1,6303),(4,6304),(1,6306),(5,6307),(9,6309),(2,6310),(5,6311),(10,6312),(27,6316),(7,6318),(14,6320),(5,6322),(2,6325),(2,6326),(0,6327),(17,6328),(2,6331),(5,6332),(5,6334),(10,6335),(8,6339),(2,6340),(0,6342),(13,6343),(8,6345),(0,6348),(26,6349),(10,6353),(3,6356),(1,6357),(2,6358),(2,6359),(2,6361),(2,6363),(9,6364),(1,6368),(1,6369),(6,6370),(7,6371),(12,6372),(6,6374),(2,6375),(2,6376),(1,6377),(24,6378),(1,6382),(1,6383),(10,6384),(4,6386),(2,6387),(8,6388),(0,6392),(10,6393),(2,6395),(23,6397),(2,6400),(3,6402),(5,6404),(9,6407),(1,6409),(4,6410),(7,6411),(2,6413),(1,6414),(23,6415),(7,6417),(2,6420),(15,6421),(9,6425),(3,6426),(0,6427),(2,6428),(7,6429),(18,6433),(1,6437),(1,6438),(20,6439),(11,6440),(1,6444),(7,6445),(4,6446),(7,6448),(13,6449),(0,6452),(1,6453),(9,6454),(7,6456),(18,6459),(5,6464),(4,6466),(4,6468),(6,6471),(2,6474),(12,6475),(3,6478),(24,6479),(2,6480),(8,6481),(4,6482),(6,6484),(0,6486),(6,6487),(4,6489),(1,6490),(19,6492),(3,6496),(6,6498),(13,6501),(6,6505),(4,6506),(2,6507),(6,6508),(1,6511),(20,6512),(5,6517),(8,6519),(11,6521),(9,6523),(1,6526),(8,6527),(0,6531),(8,6532),(9,6533),(10,6535),(1,6537),(1,6538),(12,6539),(6,6540),(2,6541),(4,6543),(6,6545),(5,6547),(1,6549),(2,6550),(24,6551),(18,6555),(11,6561),(1,6562),(8,6563),(11,6564),(6,6565),(7,6568),(4,6569),(5,6570),(11,6572),(4,6575),(21,6577),(0,6581),(26,6582),(4,6591),(20,6593),(1,6597),(3,6598),(3,6600),(7,6601),(6,6603),(1,6605),(11,6606),(4,6611),(30,6613),(4,6617),(16,6619),(4,6621),(12,6623),(3,6626),(1,6627),(17,6628),(13,6632),(4,6638),(22,6640),(14,6644),(10,6648),(5,6649),(23,6651),(6,6658),(16,6660),(0,6662),(19,6663),(13,6667),(19,6672),(0,6675),(4,6675),(65,6677),(5,6690),(0,6693),(36,6694),(4,6702),(7,6703),(7,6706),(21,6708),(66,6715),(9,6730),(1,6734),(26,6735),(6,6740),(8,6741),(36,6744),(41,6757),(23,6772),(14,6776),(2,6782),(5,6782),(70,6783),(23,6802),(28,6808),(27,6817),(51,6823),(28,6840),(0,6849)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(55,6125),(7,6139),(48,6142),(7,6154),(7,6155),(41,6160),(6,6170),(16,6171),(33,6178),(7,6184),(3,6186),(21,6187),(18,6195),(7,6198),(12,6199),(27,6203)]
private def wheel2042At0Caps := absTableU 2 22665 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22665 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(1,6212),(17,6213),(8,6214),(12,6216),(1,6220),(3,6221),(8,6223),(7,6225),(18,6227),(20,6231),(2,6235),(3,6236),(1,6239),(2,6240),(1,6241),(19,6242)]
private def wheel2042At16Caps := absTableU 2 22996 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22996 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(9,6248),(2,6249),(1,6252),(19,6253),(1,6254),(0,6256),(19,6257),(14,6261),(2,6263),(23,6265),(27,6266),(4,6273),(1,6275),(4,6276),(1,6278),(14,6279)]
private def wheel2042At32Caps := absTableU 2 23135 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23135 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(10,6282),(26,6284),(0,6288),(6,6289),(7,6292),(6,6295),(11,6297),(2,6301),(4,6302),(1,6303),(4,6304),(1,6306),(5,6307),(9,6309),(2,6310),(5,6311)]
private def wheel2042At48Caps := absTableU 2 23292 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23292 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(10,6312),(27,6316),(7,6318),(14,6320),(5,6322),(2,6325),(2,6326),(0,6327),(17,6328),(2,6331),(5,6332),(5,6334),(10,6335),(8,6339),(2,6340),(0,6342)]
private def wheel2042At64Caps := absTableU 2 23407 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23407 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(13,6343),(8,6345),(0,6348),(26,6349),(10,6353),(3,6356),(1,6357),(2,6358),(2,6359),(2,6361),(2,6363),(9,6364),(1,6368),(1,6369),(6,6370),(7,6371)]
private def wheel2042At80Caps := absTableU 2 23539 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23539 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(12,6372),(6,6374),(2,6375),(2,6376),(1,6377),(24,6378),(1,6382),(1,6383),(10,6384),(4,6386),(2,6387),(8,6388),(0,6392),(10,6393),(2,6395),(23,6397)]
private def wheel2042At96Caps := absTableU 2 23648 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23648 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(2,6400),(3,6402),(5,6404),(9,6407),(1,6409),(4,6410),(7,6411),(2,6413),(1,6414),(23,6415),(7,6417),(2,6420),(15,6421),(9,6425),(3,6426),(0,6427)]
private def wheel2042At112Caps := absTableU 2 23772 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23772 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(2,6428),(7,6429),(18,6433),(1,6437),(1,6438),(20,6439),(11,6440),(1,6444),(7,6445),(4,6446),(7,6448),(13,6449),(0,6452),(1,6453),(9,6454),(7,6456)]
private def wheel2042At128Caps := absTableU 2 23881 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23881 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(18,6459),(5,6464),(4,6466),(4,6468),(6,6471),(2,6474),(12,6475),(3,6478),(24,6479),(2,6480),(8,6481),(4,6482),(6,6484),(0,6486),(6,6487),(4,6489)]
private def wheel2042At144Caps := absTableU 2 24006 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24006 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(1,6490),(19,6492),(3,6496),(6,6498),(13,6501),(6,6505),(4,6506),(2,6507),(6,6508),(1,6511),(20,6512),(5,6517),(8,6519),(11,6521),(9,6523),(1,6526)]
private def wheel2042At160Caps := absTableU 2 24130 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24130 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(8,6527),(0,6531),(8,6532),(9,6533),(10,6535),(1,6537),(1,6538),(12,6539),(6,6540),(2,6541),(4,6543),(6,6545),(5,6547),(1,6549),(2,6550),(24,6551)]
private def wheel2042At176Caps := absTableU 2 24261 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24261 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(18,6555),(11,6561),(1,6562),(8,6563),(11,6564),(6,6565),(7,6568),(4,6569),(5,6570),(11,6572),(4,6575),(21,6577),(0,6581),(26,6582),(4,6591),(20,6593)]
private def wheel2042At192Caps := absTableU 2 24376 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24376 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(1,6597),(3,6598),(3,6600),(7,6601),(6,6603),(1,6605),(11,6606),(4,6611),(30,6613),(4,6617),(16,6619),(4,6621),(12,6623),(3,6626),(1,6627),(17,6628)]
private def wheel2042At208Caps := absTableU 2 24549 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24549 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(13,6632),(4,6638),(22,6640),(14,6644),(10,6648),(5,6649),(23,6651),(6,6658),(16,6660),(0,6662),(19,6663),(13,6667),(19,6672),(0,6675),(4,6675),(65,6677)]
private def wheel2042At224Caps := absTableU 2 24688 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24688 wheel2042At224Qs (by decide +kernel)
private def wheel2042At240Qs : List (ℕ×ℕ) := [(5,6690),(0,6693),(36,6694),(4,6702),(7,6703),(7,6706),(21,6708),(66,6715),(9,6730),(1,6734),(26,6735),(6,6740),(8,6741),(36,6744),(41,6757),(23,6772)]
private def wheel2042At240Caps := absTableU 2 24937 wheel2042At240Qs
private theorem wheel2042At240 : p109.wheel.CapTable wheel2042At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24937 wheel2042At240Qs (by decide +kernel)
private def wheel2042At256Qs : List (ℕ×ℕ) := [(14,6776),(2,6782),(5,6782),(70,6783),(23,6802),(28,6808),(27,6817),(51,6823),(28,6840),(0,6849)]
private def wheel2042At256Caps := absTableU 2 25249 wheel2042At256Qs
private theorem wheel2042At256 : p109.wheel.CapTable wheel2042At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25249 wheel2042At256Qs (by decide +kernel)
def C2042 : List (ℕ×ℕ) := [wheel2042At0Caps,wheel2042At16Caps,wheel2042At32Caps,wheel2042At48Caps,wheel2042At64Caps,wheel2042At80Caps,wheel2042At96Caps,wheel2042At112Caps,wheel2042At128Caps,wheel2042At144Caps,wheel2042At160Caps,wheel2042At176Caps,wheel2042At192Caps,wheel2042At208Caps,wheel2042At224Caps,wheel2042At240Caps,wheel2042At256Caps].flatten
private theorem caps2042 : p109.wheel.CapTable C2042 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2042At240 item hit
  · exact wheel2042At256 item hit
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1234038445871000000 265175000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(42,5742),(11,5753),(43,5758),(2,5765),(35,5766),(29,5774),(2,5779),(32,5780),(6,5787),(17,5791),(15,5797),(25,5800),(4,5805),(30,5807),(25,5814),(6,5820),(1,5821),(0,5822),(39,5823),(12,5835),(5,5838),(3,5839),(8,5840),(4,5841),(0,5843),(25,5844),(2,5852),(3,5853),(1,5855),(3,5856),(19,5857),(27,5861),(1,5864),(2,5865),(4,5866),(0,5868),(20,5869),(0,5873),(4,5874),(5,5877),(0,5880),(7,5881),(5,5884),(2,5886),(0,5887),(32,5888),(1,5890),(8,5891),(0,5893),(13,5894),(3,5896),(5,5897),(6,5899),(9,5901),(5,5905),(6,5906),(7,5907),(6,5910),(22,5913),(5,5917),(2,5919),(0,5921),(1,5922),(0,5923),(1,5924),(5,5925),(7,5927),(3,5928),(14,5930),(11,5933),(2,5935),(13,5936),(13,5937),(3,5940),(16,5941),(5,5942),(4,5943),(2,5944),(3,5945),(1,5948),(7,5949),(10,5950),(7,5956),(2,5957),(12,5958),(4,5960),(1,5961),(4,5962),(1,5964),(3,5965),(1,5966),(4,5967),(9,5969),(0,5971),(13,5972),(2,5974),(9,5976),(1,5979),(1,5980),(6,5981),(2,5982),(12,5983),(21,5984),(6,5987),(3,5988),(9,5989),(6,5990),(9,5991),(7,5994),(6,5997),(14,6000),(4,6003),(9,6004),(1,6007),(4,6009),(1,6011),(0,6012),(22,6013),(2,6016),(2,6018),(10,6020),(0,6023),(1,6024),(16,6025),(7,6028),(7,6030),(2,6031),(11,6033),(2,6035),(14,6036),(0,6038),(2,6039),(7,6040),(3,6043),(4,6045),(2,6046),(1,6048),(10,6049),(5,6050),(25,6051),(5,6057),(4,6060),(0,6062),(0,6063),(19,6064),(6,6067),(10,6068),(14,6070),(8,6073),(3,6074),(4,6076),(9,6078),(2,6081),(1,6082),(0,6083),(4,6084),(5,6086),(3,6088),(1,6090),(0,6091),(10,6092),(14,6096),(20,6097),(9,6100),(2,6101),(10,6103),(9,6104),(8,6108),(14,6110),(13,6115),(1,6117),(6,6118),(0,6120),(2,6121),(14,6123),(4,6126),(4,6127),(7,6130),(25,6132),(0,6135),(14,6136),(1,6140),(12,6141),(6,6145),(1,6149),(5,6150),(14,6151),(14,6152),(3,6155),(3,6158),(0,6160),(2,6161),(9,6163),(1,6165),(17,6166),(17,6169),(10,6172),(2,6177),(9,6178),(20,6181),(8,6182),(5,6186),(11,6187),(1,6191),(5,6193),(1,6194),(1,6195),(16,6196),(15,6198),(8,6201),(7,6205),(0,6207),(14,6209),(22,6212),(5,6215),(14,6216),(4,6221),(5,6224),(6,6224),(21,6226),(4,6231),(22,6233),(1,6239),(4,6240),(2,6242),(26,6244),(2,6249),(21,6252),(1,6254),(18,6256),(1,6260),(15,6261),(54,6264),(5,6274),(4,6276),(14,6278),(35,6281),(5,6287),(2,6290),(2,6291),(43,6292),(5,6307),(23,6309),(62,6314),(6,6325),(3,6328),(34,6329),(14,6336),(23,6341),(55,6348),(18,6363),(25,6371),(48,6374),(74,6386),(0,6407)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(42,5742),(11,5753),(43,5758),(2,5765),(35,5766),(29,5774),(2,5779),(32,5780),(6,5787),(17,5791),(15,5797),(25,5800),(4,5805),(30,5807),(25,5814),(6,5820)]
private def wheel2044At0Caps := absTableU 2 21135 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21135 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(1,5821),(0,5822),(39,5823),(12,5835),(5,5838),(3,5839),(8,5840),(4,5841),(0,5843),(25,5844),(2,5852),(3,5853),(1,5855),(3,5856),(19,5857),(27,5861)]
private def wheel2044At16Caps := absTableU 2 21475 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21475 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(1,5864),(2,5865),(4,5866),(0,5868),(20,5869),(0,5873),(4,5874),(5,5877),(0,5880),(7,5881),(5,5884),(2,5886),(0,5887),(32,5888),(1,5890),(8,5891)]
private def wheel2044At32Caps := absTableU 2 21643 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21643 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(0,5893),(13,5894),(3,5896),(5,5897),(6,5899),(9,5901),(5,5905),(6,5906),(7,5907),(6,5910),(22,5913),(5,5917),(2,5919),(0,5921),(1,5922),(0,5923)]
private def wheel2044At48Caps := absTableU 2 21750 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21750 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(1,5924),(5,5925),(7,5927),(3,5928),(14,5930),(11,5933),(2,5935),(13,5936),(13,5937),(3,5940),(16,5941),(5,5942),(4,5943),(2,5944),(3,5945),(1,5948)]
private def wheel2044At64Caps := absTableU 2 21856 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21856 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(7,5949),(10,5950),(7,5956),(2,5957),(12,5958),(4,5960),(1,5961),(4,5962),(1,5964),(3,5965),(1,5966),(4,5967),(9,5969),(0,5971),(13,5972),(2,5974)]
private def wheel2044At80Caps := absTableU 2 21975 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21975 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(9,5976),(1,5979),(1,5980),(6,5981),(2,5982),(12,5983),(21,5984),(6,5987),(3,5988),(9,5989),(6,5990),(9,5991),(7,5994),(6,5997),(14,6000),(4,6003)]
private def wheel2044At96Caps := absTableU 2 22071 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22071 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(9,6004),(1,6007),(4,6009),(1,6011),(0,6012),(22,6013),(2,6016),(2,6018),(10,6020),(0,6023),(1,6024),(16,6025),(7,6028),(7,6030),(2,6031),(11,6033)]
private def wheel2044At112Caps := absTableU 2 22203 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22203 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(2,6035),(14,6036),(0,6038),(2,6039),(7,6040),(3,6043),(4,6045),(2,6046),(1,6048),(10,6049),(5,6050),(25,6051),(5,6057),(4,6060),(0,6062),(0,6063)]
private def wheel2044At128Caps := absTableU 2 22314 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22314 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(19,6064),(6,6067),(10,6068),(14,6070),(8,6073),(3,6074),(4,6076),(9,6078),(2,6081),(1,6082),(0,6083),(4,6084),(5,6086),(3,6088),(1,6090),(0,6091)]
private def wheel2044At144Caps := absTableU 2 22414 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22414 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(10,6092),(14,6096),(20,6097),(9,6100),(2,6101),(10,6103),(9,6104),(8,6108),(14,6110),(13,6115),(1,6117),(6,6118),(0,6120),(2,6121),(14,6123),(4,6126)]
private def wheel2044At160Caps := absTableU 2 22519 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22519 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(4,6127),(7,6130),(25,6132),(0,6135),(14,6136),(1,6140),(12,6141),(6,6145),(1,6149),(5,6150),(14,6151),(14,6152),(3,6155),(3,6158),(0,6160),(2,6161)]
private def wheel2044At176Caps := absTableU 2 22671 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22671 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(9,6163),(1,6165),(17,6166),(17,6169),(10,6172),(2,6177),(9,6178),(20,6181),(8,6182),(5,6186),(11,6187),(1,6191),(5,6193),(1,6194),(1,6195),(16,6196)]
private def wheel2044At192Caps := absTableU 2 22798 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22798 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(15,6198),(8,6201),(7,6205),(0,6207),(14,6209),(22,6212),(5,6215),(14,6216),(4,6221),(5,6224),(6,6224),(21,6226),(4,6231),(22,6233),(1,6239),(4,6240)]
private def wheel2044At208Caps := absTableU 2 22947 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22947 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(2,6242),(26,6244),(2,6249),(21,6252),(1,6254),(18,6256),(1,6260),(15,6261),(54,6264),(5,6274),(4,6276),(14,6278),(35,6281),(5,6287),(2,6290),(2,6291)]
private def wheel2044At224Caps := absTableU 2 23115 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23115 wheel2044At224Qs (by decide +kernel)
private def wheel2044At240Qs : List (ℕ×ℕ) := [(43,6292),(5,6307),(23,6309),(62,6314),(6,6325),(3,6328),(34,6329),(14,6336),(23,6341),(55,6348),(18,6363),(25,6371),(48,6374),(74,6386),(0,6407)]
private def wheel2044At240Caps := absTableU 2 23338 wheel2044At240Qs
private theorem wheel2044At240 : p109.wheel.CapTable wheel2044At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23338 wheel2044At240Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps,wheel2044At224Caps,wheel2044At240Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2044At240 item hit
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1230645742995000000 264578000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(44,5388),(1,5402),(44,5403),(6,5414),(15,5415),(16,5419),(24,5426),(1,5429),(18,5430),(8,5434),(43,5437),(6,5443),(1,5445),(8,5446),(14,5449),(28,5452),(0,5462),(0,5463),(7,5464),(3,5465),(8,5467),(10,5473),(0,5475),(1,5477),(14,5479),(30,5480),(2,5484),(2,5485),(1,5486),(5,5487),(27,5489),(10,5495),(8,5497),(18,5499),(5,5502),(2,5505),(4,5506),(6,5507),(1,5510),(16,5511),(2,5516),(9,5517),(17,5520),(6,5522),(1,5525),(2,5526),(0,5527),(11,5528),(7,5529),(0,5531),(16,5532),(6,5534),(2,5537),(5,5538),(8,5540),(10,5542),(1,5546),(10,5547),(16,5549),(0,5551),(1,5552),(8,5553),(0,5556),(19,5557),(1,5562),(2,5563),(4,5564),(1,5566),(0,5567),(18,5568),(3,5570),(17,5571),(18,5573),(1,5576),(3,5577),(4,5579),(0,5581),(4,5582),(9,5583),(6,5585),(1,5587),(1,5588),(2,5589),(2,5591),(6,5593),(7,5594),(6,5595),(4,5596),(0,5598),(8,5599),(1,5600),(6,5601),(1,5604),(8,5605),(0,5607),(1,5608),(0,5609),(16,5611),(1,5613),(1,5614),(4,5615),(17,5616),(6,5618),(7,5620),(8,5622),(5,5623),(1,5625),(4,5626),(1,5629),(10,5630),(3,5631),(2,5632),(5,5633),(3,5635),(2,5637),(17,5638),(4,5640),(0,5641),(1,5642),(2,5643),(8,5644),(14,5647),(2,5649),(10,5650),(11,5653),(1,5654),(3,5655),(7,5656),(2,5657),(11,5658),(7,5661),(5,5664),(2,5667),(6,5668),(4,5669),(0,5670),(20,5671),(8,5674),(10,5676),(3,5679),(6,5681),(7,5683),(4,5684),(20,5686),(3,5687),(15,5688),(3,5692),(3,5694),(7,5695),(6,5699),(4,5701),(11,5704),(5,5708),(2,5710),(1,5711),(6,5712),(9,5713),(2,5716),(1,5717),(33,5719),(4,5724),(3,5725),(1,5727),(11,5728),(3,5730),(1,5732),(31,5733),(10,5737),(1,5739),(6,5741),(5,5744),(15,5747),(1,5751),(5,5752),(1,5754),(5,5754),(9,5755),(2,5757),(1,5758),(9,5760),(16,5763),(14,5764),(0,5769),(7,5770),(12,5771),(10,5774),(0,5776),(16,5777),(16,5781),(7,5783),(1,5784),(2,5785),(21,5786),(9,5792),(0,5793),(0,5794),(4,5795),(14,5797),(26,5803),(5,5809),(1,5810),(15,5811),(9,5814),(5,5815),(0,5817),(2,5817),(6,5819),(5,5820),(9,5822),(40,5824),(2,5835),(4,5836),(17,5837),(19,5842),(14,5846),(2,5850),(2,5851),(7,5853),(0,5854),(19,5855),(5,5862),(32,5864),(20,5870),(3,5874),(20,5877),(4,5881),(3,5884),(1,5886),(8,5887),(1,5891),(67,5892),(2,5904),(16,5904),(18,5911),(9,5914),(2,5918),(15,5919),(39,5922),(10,5936),(17,5939),(51,5942),(5,5949),(10,5950),(32,5954),(2,5965),(32,5966),(68,5976),(47,5992),(21,5999),(0,6007)]
def C2046 := absTableU 2 19728 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1228519054516000000 263983000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19728 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(29,5047),(22,5057),(20,5062),(18,5065),(14,5070),(1,5076),(9,5077),(11,5080),(26,5084),(5,5087),(2,5089),(36,5090),(7,5099),(1,5100),(20,5101),(11,5105),(13,5109),(27,5113),(2,5115),(5,5116),(5,5119),(17,5121),(17,5126),(2,5131),(0,5132),(2,5133),(1,5135),(8,5136),(23,5138),(2,5143),(5,5144),(9,5145),(4,5148),(3,5149),(1,5151),(3,5152),(7,5155),(8,5156),(3,5157),(17,5159),(1,5161),(14,5162),(3,5164),(17,5165),(2,5169),(1,5170),(4,5171),(1,5173),(5,5174),(1,5176),(2,5177),(6,5178),(4,5181),(14,5182),(11,5184),(2,5187),(0,5188),(10,5189),(2,5191),(0,5192),(11,5193),(1,5197),(12,5198),(1,5199),(2,5200),(16,5201),(6,5205),(9,5207),(10,5210),(5,5212),(0,5214),(19,5215),(1,5219),(4,5220),(5,5221),(6,5223),(12,5226),(3,5227),(2,5229),(5,5230),(5,5231),(10,5232),(3,5233),(5,5234),(2,5235),(4,5236),(5,5237),(6,5238),(2,5240),(1,5241),(0,5242),(4,5243),(3,5244),(5,5245),(6,5247),(4,5249),(26,5251),(0,5255),(9,5256),(1,5257),(4,5258),(4,5259),(7,5262),(6,5264),(14,5265),(3,5269),(3,5270),(3,5271),(10,5272),(22,5273),(4,5278),(3,5279),(7,5280),(2,5283),(5,5285),(2,5286),(0,5287),(3,5289),(2,5290),(15,5291),(2,5295),(18,5297),(1,5300),(11,5301),(0,5304),(6,5305),(7,5307),(1,5309),(2,5310),(18,5311),(1,5314),(14,5315),(3,5318),(1,5319),(2,5320),(8,5322),(18,5324),(0,5326),(4,5328),(1,5330),(3,5331),(1,5333),(12,5334),(8,5336),(4,5338),(2,5340),(8,5342),(2,5343),(12,5344),(3,5346),(3,5347),(6,5350),(2,5351),(10,5352),(0,5356),(2,5357),(1,5358),(6,5359),(8,5362),(3,5363),(22,5364),(8,5368),(12,5371),(1,5372),(1,5373),(3,5374),(1,5375),(1,5376),(21,5377),(12,5382),(5,5384),(4,5387),(6,5389),(4,5391),(0,5392),(1,5393),(8,5394),(0,5397),(13,5398),(6,5400),(11,5404),(5,5408),(4,5410),(14,5411),(1,5412),(9,5413),(3,5415),(1,5417),(11,5418),(0,5420),(11,5421),(1,5425),(1,5426),(25,5428),(16,5431),(0,5433),(3,5434),(4,5435),(1,5437),(6,5438),(31,5440),(9,5442),(1,5445),(16,5446),(0,5450),(2,5451),(2,5451),(1,5452),(4,5453),(16,5456),(5,5460),(8,5463),(5,5465),(6,5468),(3,5473),(6,5474),(0,5475),(1,5477),(48,5479),(3,5485),(3,5487),(20,5488),(3,5491),(5,5492),(13,5495),(13,5498),(10,5501),(13,5502),(23,5507),(1,5514),(4,5516),(1,5518),(4,5519),(18,5520),(8,5522),(17,5526),(16,5530),(21,5533),(9,5539),(4,5542),(3,5544),(21,5545),(12,5550),(1,5553),(34,5555),(13,5565),(10,5570),(21,5570),(22,5573),(7,5578),(27,5582),(31,5590),(2,5599),(26,5600),(37,5608),(63,5617),(0,5633)]
def C2048 := absTableU 2 18388 qs2048
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1224260666078000000 263390000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p97.wheel.CapTable C2048 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18388 qs2048 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(48,4737),(18,4750),(19,4757),(28,4763),(28,4769),(7,4776),(29,4778),(2,4787),(27,4789),(7,4793),(12,4796),(16,4797),(12,4803),(13,4806),(19,4812),(9,4816),(7,4819),(3,4821),(33,4822),(5,4829),(2,4830),(13,4831),(9,4835),(8,4837),(13,4839),(2,4843),(0,4845),(4,4846),(12,4848),(4,4853),(9,4856),(10,4859),(5,4861),(3,4864),(12,4865),(0,4869),(5,4870),(12,4872),(1,4874),(2,4875),(14,4877),(2,4878),(3,4879),(2,4881),(4,4882),(12,4883),(4,4886),(3,4888),(2,4889),(7,4890),(11,4892),(3,4895),(4,4896),(0,4897),(1,4898),(3,4899),(13,4900),(0,4901),(5,4902),(14,4903),(16,4906),(5,4909),(1,4911),(0,4913),(1,4914),(16,4915),(2,4917),(1,4919),(0,4920),(17,4921),(5,4924),(1,4925),(2,4926),(4,4928),(4,4930),(1,4931),(2,4932),(2,4933),(17,4934),(9,4936),(2,4937),(3,4938),(1,4940),(7,4941),(2,4943),(12,4944),(7,4946),(0,4949),(8,4950),(17,4952),(1,4953),(0,4954),(16,4955),(10,4956),(4,4959),(1,4960),(0,4961),(3,4962),(16,4964),(15,4969),(4,4970),(1,4971),(2,4972),(3,4974),(1,4975),(6,4976),(5,4978),(1,4979),(17,4980),(0,4983),(13,4984),(9,4986),(2,4989),(1,4991),(14,4992),(11,4994),(3,4997),(1,4999),(8,5001),(20,5003),(6,5005),(4,5006),(2,5007),(0,5009),(3,5010),(9,5012),(15,5015),(3,5018),(16,5019),(26,5024),(5,5029),(13,5031),(12,5035),(5,5039),(1,5040),(2,5043),(1,5044),(4,5045),(2,5047),(14,5051),(5,5054),(22,5056),(2,5060),(23,5061),(2,5065),(0,5066),(2,5067),(11,5069),(2,5070),(5,5072),(2,5074),(4,5075),(6,5077),(2,5079),(11,5080),(6,5084),(19,5086),(5,5087),(16,5089),(0,5093),(12,5094),(1,5097),(14,5097),(1,5100),(18,5101),(4,5104),(4,5106),(3,5107),(5,5109),(10,5111),(29,5114),(15,5117),(11,5124),(20,5126),(0,5132),(1,5133),(2,5134),(0,5136),(17,5137),(8,5141),(23,5141),(25,5148),(13,5157),(13,5160),(23,5161),(5,5166),(4,5167),(13,5168),(12,5173),(25,5178),(4,5184),(22,5186),(15,5191),(14,5197),(17,5199),(12,5202),(7,5208),(17,5210),(1,5215),(30,5216),(27,5223),(58,5231),(11,5243),(42,5246),(4,5256),(58,5257),(0,5272)]
def C2050 := absTableU 2 17195 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1221850536690000000 262798000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17195 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(45,4437),(11,4450),(44,4452),(2,4462),(11,4463),(15,4468),(13,4474),(2,4478),(31,4480),(3,4485),(17,4486),(4,4491),(19,4493),(5,4499),(5,4502),(38,4506),(3,4509),(1,4511),(13,4512),(6,4517),(34,4518),(4,4523),(7,4524),(6,4526),(1,4528),(9,4529),(9,4533),(3,4536),(4,4538),(9,4539),(22,4541),(3,4546),(1,4548),(23,4549),(2,4552),(2,4553),(11,4554),(5,4557),(1,4560),(13,4561),(11,4564),(10,4568),(11,4569),(0,4572),(7,4573),(2,4575),(0,4577),(22,4578),(0,4585),(1,4586),(6,4587),(4,4588),(11,4589),(0,4591),(6,4592),(3,4594),(0,4595),(19,4596),(0,4599),(1,4600),(3,4601),(7,4602),(2,4603),(8,4604),(0,4605),(2,4606),(1,4607),(2,4608),(2,4609),(6,4610),(3,4612),(9,4614),(1,4618),(2,4619),(6,4620),(12,4621),(4,4623),(2,4624),(3,4625),(1,4626),(12,4627),(5,4628),(9,4631),(3,4633),(0,4634),(13,4635),(0,4637),(1,4638),(8,4639),(11,4642),(0,4645),(0,4646),(4,4648),(10,4649),(0,4650),(1,4651),(3,4652),(7,4653),(0,4655),(3,4656),(4,4657),(3,4658),(0,4660),(17,4661),(17,4665),(2,4666),(1,4668),(7,4669),(19,4670),(1,4673),(6,4674),(0,4675),(2,4676),(5,4678),(1,4680),(6,4681),(1,4682),(16,4683),(4,4688),(1,4689),(0,4690),(1,4691),(2,4692),(6,4693),(1,4695),(0,4696),(2,4697),(22,4698),(3,4702),(25,4703),(0,4706),(7,4707),(9,4708),(1,4710),(6,4711),(7,4712),(2,4713),(11,4714),(8,4716),(3,4718),(21,4720),(0,4726),(11,4727),(3,4730),(4,4732),(19,4733),(2,4737),(1,4738),(4,4739),(2,4741),(19,4743),(12,4745),(2,4748),(11,4750),(2,4753),(2,4754),(2,4755),(15,4758),(23,4763),(4,4766),(17,4768),(0,4771),(3,4772),(0,4773),(0,4774),(13,4774),(0,4778),(2,4779),(25,4781),(2,4787),(5,4789),(23,4790),(3,4794),(16,4795),(0,4798),(3,4799),(2,4801),(9,4802),(9,4804),(1,4806),(31,4807),(6,4816),(25,4817),(2,4825),(17,4826),(13,4829),(20,4832),(8,4837),(9,4839),(1,4842),(13,4842),(9,4851),(4,4853),(22,4856),(0,4863),(13,4863),(6,4866),(2,4870),(17,4871),(11,4875),(11,4878),(26,4880),(6,4888),(2,4890),(4,4891),(21,4892),(32,4898),(25,4904),(8,4909),(19,4914),(54,4919),(14,4935),(39,4936),(0,4946)]
def C2052 := absTableU 2 16025 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1217437771746000000 262209000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16025 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(47,4161),(3,4170),(46,4172),(0,4183),(48,4184),(1,4195),(2,4196),(34,4197),(0,4207),(0,4208),(1,4209),(2,4211),(22,4213),(0,4217),(1,4218),(13,4219),(1,4221),(5,4222),(2,4224),(6,4225),(6,4226),(10,4228),(3,4230),(3,4232),(4,4233),(1,4235),(19,4236),(1,4238),(0,4239),(5,4240),(20,4241),(4,4245),(6,4248),(7,4249),(1,4252),(12,4253),(12,4255),(4,4257),(0,4258),(1,4259),(11,4260),(11,4261),(6,4264),(5,4266),(5,4269),(28,4270),(6,4274),(14,4276),(2,4279),(1,4280),(12,4282),(1,4284),(11,4285),(0,4288),(14,4289),(1,4294),(8,4295),(0,4298),(4,4299),(13,4300),(0,4302),(2,4303),(11,4304),(6,4307),(5,4309),(1,4310),(17,4311),(1,4313),(1,4314),(2,4315),(3,4316),(10,4317),(2,4319),(7,4321),(6,4323),(4,4326),(5,4328),(7,4329),(4,4331),(1,4332),(2,4334),(0,4335),(16,4337),(2,4340),(11,4341),(17,4343),(3,4345),(8,4347),(1,4348),(2,4349),(3,4350),(5,4351),(2,4353),(2,4354),(1,4355),(0,4356),(17,4357),(1,4359),(4,4360),(3,4362),(2,4364),(20,4365),(1,4371),(3,4372),(2,4374),(0,4375),(14,4376),(2,4377),(6,4378),(6,4380),(0,4381),(14,4382),(3,4385),(3,4387),(5,4388),(3,4389),(4,4391),(3,4392),(6,4393),(12,4395),(1,4399),(16,4400),(1,4403),(3,4404),(6,4405),(16,4407),(2,4411),(9,4412),(7,4415),(1,4418),(11,4419),(0,4421),(6,4422),(3,4423),(5,4425),(19,4427),(1,4430),(12,4431),(1,4432),(8,4433),(11,4435),(3,4437),(4,4437),(2,4438),(2,4440),(6,4441),(7,4445),(18,4448),(12,4450),(15,4452),(8,4456),(11,4457),(0,4459),(1,4460),(4,4461),(2,4462),(18,4463),(14,4470),(3,4476),(33,4477),(4,4484),(6,4485),(0,4488),(1,4489),(11,4490),(4,4491),(1,4493),(23,4494),(5,4502),(0,4506),(2,4507),(36,4507),(8,4510),(0,4514),(7,4515),(8,4517),(14,4519),(16,4522),(5,4523),(7,4524),(28,4526),(3,4536),(3,4538),(16,4539),(20,4542),(11,4548),(16,4550),(14,4553),(14,4557),(2,4562),(8,4564),(38,4567),(2,4575),(21,4577),(19,4584),(7,4590),(0,4591),(49,4591),(32,4604),(14,4614),(2,4620),(50,4621),(0,4632)]
def C2054 := absTableU 2 14931 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1214054104389000000 261621000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14931 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux206WheelTails.admiss Aux206WheelTails.degree 207 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux206LightWAt1896t2302Part9
end
end

-- SmoothPrices.MiddleAux.R206.Physical360
section
namespace ClosedCusp.Aux206Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206Receipt1700.paid pe
  · exact Aux206Receipt1704.paid pe
  · exact Aux206Receipt1708.paid pe
  · exact Aux206Receipt1712.paid pe
  · exact Aux206Receipt1716.paid pe
  · exact Aux206Receipt1720.paid pe
  · exact Aux206Receipt1724.paid pe
  · exact Aux206Receipt1728.paid pe
  · exact Aux206Receipt1732.paid pe
  · exact Aux206Receipt1736.paid pe
  · exact Aux206Receipt1740.paid pe
  · exact Aux206Receipt1744.paid pe
  · exact Aux206Receipt1748.paid pe
  · exact Aux206Receipt1752.paid pe
  · exact Aux206Receipt1756.paid pe
  · exact Aux206Receipt1760.paid pe
  · exact Aux206Receipt1764.paid pe
  · exact Aux206Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206Receipt1772.paid pe
  · exact Aux206Receipt1776.paid pe
  · exact Aux206Receipt1780.paid pe
  · exact Aux206Receipt1784.paid pe
  · exact Aux206PureFixed1788.paid pe
  · exact Aux206PureFixed1792.paid pe
  · exact Aux206PureFixed1796.paid pe
  · exact Aux206PureFixed1800.paid pe
  · exact Aux206PureFixed1804.paid pe
  · exact Aux206PureFixed1808.paid pe
  · exact Aux206PureFixed1812.paid pe
  · exact Aux206PureFixed1816.paid pe
  · exact Aux206PureFixed1820.paid pe
  · exact Aux206PureFixed1824.paid pe
  · exact Aux206PureFixed1828.paid pe
  · exact Aux206PureFixed1832.paid pe
  · exact Aux206PureFixed1836.paid pe
  · exact Aux206PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206PureFixed1844.paid pe
  · exact Aux206PureFixed1848.paid pe
  · exact Aux206PureFixed1852.paid pe
  · exact Aux206PureFixed1856.paid pe
  · exact Aux206PureFixed1860.paid pe
  · exact Aux206PureFixed1864.paid pe
  · exact Aux206PureFixed1868.paid pe
  · exact Aux206PureFixed1872.paid pe
  · exact Aux206PureFixed1876.paid pe
  · exact Aux206PureFixed1880.paid pe
  · exact Aux206PureFixed1884.paid pe
  · exact Aux206PureFixed1888.paid pe
  · exact Aux206PureFixed1892.paid pe
  · exact Aux206LightWAt1896t2302Part0.paid1896
  · exact Aux206LightWAt1896t2302Part0.paid1898
  · exact Aux206LightWAt1896t2302Part0.paid1900
  · exact Aux206LightWAt1896t2302Part0.paid1902
  · exact Aux206LightWAt1896t2302Part0.paid1904
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part0.paid1906
  · exact Aux206LightWAt1896t2302Part0.paid1908
  · exact Aux206LightWAt1896t2302Part0.paid1910
  · exact Aux206LightWAt1896t2302Part1.paid1912
  · exact Aux206LightWAt1896t2302Part1.paid1914
  · exact Aux206LightWAt1896t2302Part1.paid1916
  · exact Aux206LightWAt1896t2302Part1.paid1918
  · exact Aux206LightWAt1896t2302Part1.paid1920
  · exact Aux206LightWAt1896t2302Part1.paid1922
  · exact Aux206LightWAt1896t2302Part1.paid1924
  · exact Aux206LightWAt1896t2302Part1.paid1926
  · exact Aux206LightWAt1896t2302Part2.paid1928
  · exact Aux206LightWAt1896t2302Part2.paid1930
  · exact Aux206LightWAt1896t2302Part2.paid1932
  · exact Aux206LightWAt1896t2302Part2.paid1934
  · exact Aux206LightWAt1896t2302Part2.paid1936
  · exact Aux206LightWAt1896t2302Part2.paid1938
  · exact Aux206LightWAt1896t2302Part2.paid1940
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part2.paid1942
  · exact Aux206LightWAt1896t2302Part3.paid1944
  · exact Aux206LightWAt1896t2302Part3.paid1946
  · exact Aux206LightWAt1896t2302Part3.paid1948
  · exact Aux206LightWAt1896t2302Part3.paid1950
  · exact Aux206LightWAt1896t2302Part3.paid1952
  · exact Aux206LightWAt1896t2302Part3.paid1954
  · exact Aux206LightWAt1896t2302Part3.paid1956
  · exact Aux206LightWAt1896t2302Part3.paid1958
  · exact Aux206LightWAt1896t2302Part4.paid1960
  · exact Aux206LightWAt1896t2302Part4.paid1962
  · exact Aux206LightWAt1896t2302Part4.paid1964
  · exact Aux206LightWAt1896t2302Part4.paid1966
  · exact Aux206LightWAt1896t2302Part4.paid1968
  · exact Aux206LightWAt1896t2302Part4.paid1970
  · exact Aux206LightWAt1896t2302Part4.paid1972
  · exact Aux206LightWAt1896t2302Part4.paid1974
  · exact Aux206LightWAt1896t2302Part5.paid1976
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part5.paid1978
  · exact Aux206LightWAt1896t2302Part5.paid1980
  · exact Aux206LightWAt1896t2302Part5.paid1982
  · exact Aux206LightWAt1896t2302Part5.paid1984
  · exact Aux206LightWAt1896t2302Part5.paid1986
  · exact Aux206LightWAt1896t2302Part5.paid1988
  · exact Aux206LightWAt1896t2302Part5.paid1990
  · exact Aux206LightWAt1896t2302Part6.paid1992
  · exact Aux206LightWAt1896t2302Part6.paid1994
  · exact Aux206LightWAt1896t2302Part6.paid1996
  · exact Aux206LightWAt1896t2302Part6.paid1998
  · exact Aux206LightWAt1896t2302Part6.paid2000
  · exact Aux206LightWAt1896t2302Part6.paid2002
  · exact Aux206LightWAt1896t2302Part6.paid2004
  · exact Aux206LightWAt1896t2302Part6.paid2006
  · exact Aux206LightWAt1896t2302Part7.paid2008
  · exact Aux206LightWAt1896t2302Part7.paid2010
  · exact Aux206LightWAt1896t2302Part7.paid2012
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part7.paid2014
  · exact Aux206LightWAt1896t2302Part7.paid2016
  · exact Aux206LightWAt1896t2302Part7.paid2018
  · exact Aux206LightWAt1896t2302Part7.paid2020
  · exact Aux206LightWAt1896t2302Part7.paid2022
  · exact Aux206LightWAt1896t2302Part8.paid2024
  · exact Aux206LightWAt1896t2302Part8.paid2026
  · exact Aux206LightWAt1896t2302Part8.paid2028
  · exact Aux206LightWAt1896t2302Part8.paid2030
  · exact Aux206LightWAt1896t2302Part8.paid2032
  · exact Aux206LightWAt1896t2302Part8.paid2034
  · exact Aux206LightWAt1896t2302Part8.paid2036
  · exact Aux206LightWAt1896t2302Part8.paid2038
  · exact Aux206LightWAt1896t2302Part9.paid2040
  · exact Aux206LightWAt1896t2302Part9.paid2042
  · exact Aux206LightWAt1896t2302Part9.paid2044
  · exact Aux206LightWAt1896t2302Part9.paid2046
  · exact Aux206LightWAt1896t2302Part9.paid2048
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part9.paid2050
  · exact Aux206LightWAt1896t2302Part9.paid2052
  · exact Aux206LightWAt1896t2302Part9.paid2054
  · exact Aux206LightWAt1896t2302Part10.paid2056
  · exact Aux206LightWAt1896t2302Part10.paid2058
  · exact Aux206LightWAt1896t2302Part10.paid2060
  · exact Aux206LightWAt1896t2302Part10.paid2062
  · exact Aux206LightWAt1896t2302Part10.paid2064
  · exact Aux206LightWAt1896t2302Part10.paid2066
  · exact Aux206LightWAt1896t2302Part10.paid2068
  · exact Aux206LightWAt1896t2302Part10.paid2070
  · exact Aux206LightWAt1896t2302Part11.paid2072
  · exact Aux206LightWAt1896t2302Part11.paid2074
  · exact Aux206LightWAt1896t2302Part11.paid2076
  · exact Aux206LightWAt1896t2302Part11.paid2078
  · exact Aux206LightWAt1896t2302Part11.paid2080
  · exact Aux206LightWAt1896t2302Part11.paid2082
  · exact Aux206LightWAt1896t2302Part11.paid2084
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part11.paid2086
  · exact Aux206LightWAt1896t2302Part12.paid2088
  · exact Aux206LightWAt1896t2302Part12.paid2090
  · exact Aux206LightWAt1896t2302Part12.paid2092
  · exact Aux206LightWAt1896t2302Part12.paid2094
  · exact Aux206LightWAt1896t2302Part12.paid2096
  · exact Aux206LightWAt1896t2302Part12.paid2098
  · exact Aux206LightWAt1896t2302Part12.paid2100
  · exact Aux206LightWAt1896t2302Part12.paid2102
  · exact Aux206LightWAt1896t2302Part13.paid2104
  · exact Aux206LightWAt1896t2302Part13.paid2106
  · exact Aux206LightWAt1896t2302Part13.paid2108
  · exact Aux206LightWAt1896t2302Part13.paid2110
  · exact Aux206LightWAt1896t2302Part13.paid2112
  · exact Aux206LightWAt1896t2302Part13.paid2114
  · exact Aux206LightWAt1896t2302Part13.paid2116
  · exact Aux206LightWAt1896t2302Part13.paid2118
  · exact Aux206LightWAt1896t2302Part14.paid2120
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part14.paid2122
  · exact Aux206LightWAt1896t2302Part14.paid2124
  · exact Aux206LightWAt1896t2302Part14.paid2126
  · exact Aux206LightWAt1896t2302Part14.paid2128
  · exact Aux206LightWAt1896t2302Part14.paid2130
  · exact Aux206LightWAt1896t2302Part14.paid2132
  · exact Aux206LightWAt1896t2302Part14.paid2134
  · exact Aux206LightWAt1896t2302Part15.paid2136
  · exact Aux206LightWAt1896t2302Part15.paid2138
  · exact Aux206LightWAt1896t2302Part15.paid2140
  · exact Aux206LightWAt1896t2302Part15.paid2142
  · exact Aux206LightWAt1896t2302Part15.paid2144
  · exact Aux206LightWAt1896t2302Part15.paid2146
  · exact Aux206LightWAt1896t2302Part15.paid2148
  · exact Aux206LightWAt1896t2302Part15.paid2150
  · exact Aux206LightWAt1896t2302Part16.paid2152
  · exact Aux206LightWAt1896t2302Part16.paid2154
  · exact Aux206LightWAt1896t2302Part16.paid2156
end ClosedCusp.Aux206Funding
end

-- SmoothPrices.MiddleAux.R206.Physical540
section
namespace ClosedCusp.Aux206Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part16.paid2158
  · exact Aux206LightWAt1896t2302Part16.paid2160
  · exact Aux206LightWAt1896t2302Part16.paid2162
  · exact Aux206LightWAt1896t2302Part16.paid2164
  · exact Aux206LightWAt1896t2302Part16.paid2166
  · exact Aux206LightWAt1896t2302Part17.paid2168
  · exact Aux206LightWAt1896t2302Part17.paid2170
  · exact Aux206LightWAt1896t2302Part17.paid2172
  · exact Aux206LightWAt1896t2302Part17.paid2174
  · exact Aux206LightWAt1896t2302Part17.paid2176
  · exact Aux206LightWAt1896t2302Part17.paid2178
  · exact Aux206LightWAt1896t2302Part17.paid2180
  · exact Aux206LightWAt1896t2302Part17.paid2182
  · exact Aux206LightWAt1896t2302Part18.paid2184
  · exact Aux206LightWAt1896t2302Part18.paid2186
  · exact Aux206LightWAt1896t2302Part18.paid2188
  · exact Aux206LightWAt1896t2302Part18.paid2190
  · exact Aux206LightWAt1896t2302Part18.paid2192
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part18.paid2194
  · exact Aux206LightWAt1896t2302Part18.paid2196
  · exact Aux206LightWAt1896t2302Part18.paid2198
  · exact Aux206LightWAt1896t2302Part19.paid2200
  · exact Aux206LightWAt1896t2302Part19.paid2202
  · exact Aux206LightWAt1896t2302Part19.paid2204
  · exact Aux206LightWAt1896t2302Part19.paid2206
  · exact Aux206LightWAt1896t2302Part19.paid2208
  · exact Aux206LightWAt1896t2302Part19.paid2210
  · exact Aux206LightWAt1896t2302Part19.paid2212
  · exact Aux206LightWAt1896t2302Part19.paid2214
  · exact Aux206LightWAt1896t2302Part20.paid2216
  · exact Aux206LightWAt1896t2302Part20.paid2218
  · exact Aux206LightWAt1896t2302Part20.paid2220
  · exact Aux206LightWAt1896t2302Part20.paid2222
  · exact Aux206LightWAt1896t2302Part20.paid2224
  · exact Aux206LightWAt1896t2302Part20.paid2226
  · exact Aux206LightWAt1896t2302Part20.paid2228
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part20.paid2230
  · exact Aux206LightWAt1896t2302Part21.paid2232
  · exact Aux206LightWAt1896t2302Part21.paid2234
  · exact Aux206LightWAt1896t2302Part21.paid2236
  · exact Aux206LightWAt1896t2302Part21.paid2238
  · exact Aux206LightWAt1896t2302Part21.paid2240
  · exact Aux206LightWAt1896t2302Part21.paid2242
  · exact Aux206LightWAt1896t2302Part21.paid2244
  · exact Aux206LightWAt1896t2302Part21.paid2246
  · exact Aux206LightWAt1896t2302Part22.paid2248
  · exact Aux206LightWAt1896t2302Part22.paid2250
  · exact Aux206LightWAt1896t2302Part22.paid2252
  · exact Aux206LightWAt1896t2302Part22.paid2254
  · exact Aux206LightWAt1896t2302Part22.paid2256
  · exact Aux206LightWAt1896t2302Part22.paid2258
  · exact Aux206LightWAt1896t2302Part22.paid2260
  · exact Aux206LightWAt1896t2302Part22.paid2262
  · exact Aux206LightWAt1896t2302Part23.paid2264
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part23.paid2266
  · exact Aux206LightWAt1896t2302Part23.paid2268
  · exact Aux206LightWAt1896t2302Part23.paid2270
  · exact Aux206LightWAt1896t2302Part23.paid2272
  · exact Aux206LightWAt1896t2302Part23.paid2274
  · exact Aux206LightWAt1896t2302Part23.paid2276
  · exact Aux206LightWAt1896t2302Part23.paid2278
  · exact Aux206LightWAt1896t2302Part24.paid2280
  · exact Aux206LightWAt1896t2302Part24.paid2282
  · exact Aux206LightWAt1896t2302Part24.paid2284
  · exact Aux206LightWAt1896t2302Part24.paid2286
  · exact Aux206LightWAt1896t2302Part24.paid2288
  · exact Aux206LightWAt1896t2302Part24.paid2290
  · exact Aux206LightWAt1896t2302Part24.paid2292
  · exact Aux206LightWAt1896t2302Part24.paid2294
  · exact Aux206LightWAt1896t2302Part25.paid2296
  · exact Aux206LightWAt1896t2302Part25.paid2298
  · exact Aux206LightWAt1896t2302Part25.paid2300
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 613) :
    PrimeHeightJob Aux206.row Aux206.job (Aux206.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux206LightWAt1896t2302Part25.paid2302
end ClosedCusp.Aux206Funding
end

-- SmoothPrices.MiddleAux.R206.Complete
section
namespace ClosedCusp.Aux206Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux206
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
  Aux206.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding24.credit pe) (by decide +kernel) NativeFunding24.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (207:ℚ) at ht
  have e : 207=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux206Funding
namespace ClosedCusp.Aux206Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 206 207 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux206Funding
end
