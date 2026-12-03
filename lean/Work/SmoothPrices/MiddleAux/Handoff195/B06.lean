import WindowUnion
import S8.SumWheel293
import SmoothPrices.MiddleAux.Handoff195.B04
import SmoothPrices.MiddleAux.Handoff195.B02
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import SmoothPrices.MiddleAux.Handoff195.B03
import SmoothPrices.MiddleAux.Handoff195.B05

-- SmoothPrices.MiddleAux.R195Light.Wheel1
section
section
namespace ClosedCusp.Aux195LightWAt1872t2178Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1968
def C1968 : List (ℕ×ℕ) := [(298286,35517),(299898,35776),(302556,35970),(304500,36288),(307507,36522),(309779,36882),(313113,37155),(317160,37555),(321836,38040),(325243,38601),(329471,39009),(334061,39517),(336965,39775)]
def step1968 := priorityStep (10479153333333333333333347/12480000000000000000000000) (50338817333333333333333399/59904000000000000000000000) 1332974487420000000 340229000000 772691116000000
theorem paid1968 : PrimeHeightJob row job step1968 := by
  have caps : p983.wheel.CapTable C1968 := SumWheel293.capDivisor _ (by decide +kernel) C1968 [(112,416),(137,416),(92,417),(134,417),(101,418),(144,418),(107,419),(50,420),(19,421),(144,421),(121,422),(112,423),(424,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1968 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1970
def C1970 : List (ℕ×ℕ) := [(279527,33399),(281168,33671),(283761,33869),(285669,34181),(288477,34411),(292148,34749),(294794,35191),(298232,35510),(302273,35924),(306844,36411),(311967,36961),(315395,37470)]
def step1970 := priorityStep (50338817333333333333333399/59904000000000000000000000) (125944246666666666666666831/149760000000000000000000000) 1330756627538000000 339441000000 772094525000000
theorem paid1970 : PrimeHeightJob row job step1970 := by
  have caps : p983.wheel.CapTable C1970 := SumWheel293.capDivisor _ (by decide +kernel) C1970 [(86,412),(126,412),(76,413),(128,413),(87,414),(11,415),(129,415),(110,416),(76,417),(61,418),(32,419),(420,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1970 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1972
def C1972 : List (ℕ×ℕ) := [(261859,31421),(263527,31694),(266098,31896),(267977,32207),(270851,32434),(274400,32782),(276995,33212),(280151,33526),(284006,33908),(288251,34374),(292926,34888),(295206,35250)]
def step1972 := priorityStep (125944246666666666666666831/149760000000000000000000000) (84027633333333333333333443/99840000000000000000000000) 1329121450734000000 338656000000 771498855000000
theorem paid1972 : PrimeHeightJob row job step1972 := by
  have caps : p983.wheel.CapTable C1972 := SumWheel293.capDivisor _ (by decide +kernel) C1972 [(67,408),(120,408),(74,409),(127,409),(85,410),(24,411),(130,411),(112,412),(90,413),(73,414),(81,415),(416,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1972 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1974
def C1974 : List (ℕ×ℕ) := [(245400,29546),(246664,29829),(249232,29983),(251054,30295),(253734,30516),(257154,30842),(259606,31258),(262661,31556),(266290,31927),(270460,32368),(274934,32875),(276310,33109)]
def step1974 := priorityStep (84027633333333333333333443/99840000000000000000000000) (4851486666666666666666673/5760000000000000000000000) 1326790659318000000 337873000000 770904103000000
theorem paid1974 : PrimeHeightJob row job step1974 := by
  have caps : p983.wheel.CapTable C1974 := SumWheel293.capDivisor _ (by decide +kernel) C1974 [(47,404),(112,404),(33,405),(114,405),(71,406),(3,407),(124,407),(109,408),(86,409),(57,410),(71,411),(115,411)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1974 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1976
private def C1976p0q : List (ℕ×ℕ) := [(228,27714),(247,27808),(289,27915),(314,28047),(323,28192),(345,28342),(385,28504),(422,28668),(456,28861),(483,29064),(512,29289),(571,29521),(579,29773),(643,30045),(631,30330),(0,30616)]
private def C1976p0 := absTableU 4 57065 C1976p0q
private theorem C1976p0Bound : p983.wheel.CapTable C1976p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 57065 C1976p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1976p1q : List (ℕ×ℕ) := [(498,30894),(0,31127)]
private def C1976p1 := absTableU 4 64157 C1976p1q
private theorem C1976p1Bound : p983.wheel.CapTable C1976p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 64157 C1976p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1976 : List (ℕ×ℕ) := (C1976p0++C1976p1)
def step1976 := priorityStep (4851486666666666666666673/5760000000000000000000000) (252471713333333333333333663/299520000000000000000000000) 1322261444730000000 337092000000 770310268000000
theorem paid1976 : PrimeHeightJob row job step1976 := by
  have caps : p983.wheel.CapTable C1976 := (PhysicalCap.append C1976p0Bound C1976p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1976 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1978
private def C1978p0q : List (ℕ×ℕ) := [(197,26057),(264,26147),(260,26260),(290,26389),(319,26519),(344,26656),(380,26822),(407,26989),(440,27175),(470,27374),(521,27593),(538,27824),(587,28066),(531,28329),(604,28577),(0,28850)]
private def C1978p0 := absTableU 4 53424 C1978p0q
private theorem C1978p0Bound : p983.wheel.CapTable C1978p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 53424 C1978p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1978p1q : List (ℕ×ℕ) := [(194,29168),(0,29270)]
private def C1978p1 := absTableU 4 60322 C1978p1q
private theorem C1978p1Bound : p983.wheel.CapTable C1978p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 60322 C1978p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1978 : List (ℕ×ℕ) := (C1978p0++C1978p1)
def step1978 := priorityStep (252471713333333333333333663/299520000000000000000000000) (2807401333333333333333337/3328000000000000000000000) 1320422839071000000 336314000000 769717347000000
theorem paid1978 : PrimeHeightJob row job step1978 := by
  have caps : p983.wheel.CapTable C1978 := (PhysicalCap.append C1978p0Bound C1978p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1978 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1980
private def C1980p0q : List (ℕ×ℕ) := [(220,24524),(229,24621),(266,24729),(288,24846),(304,24978),(335,25120),(355,25267),(385,25434),(434,25611),(451,25801),(477,26014),(496,26233),(541,26457),(582,26709),(561,26971),(0,27220)]
private def C1980p0 := absTableU 4 50057 C1980p0q
private theorem C1980p0Bound : p983.wheel.CapTable C1980p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 50057 C1980p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1980p1q : List (ℕ×ℕ) := [(0,27518)]
private def C1980p1 := absTableU 4 56644 C1980p1q
private theorem C1980p1Bound : p983.wheel.CapTable C1980p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 56644 C1980p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1980 : List (ℕ×ℕ) := (C1980p0++C1980p1)
def step1980 := priorityStep (2807401333333333333333337/3328000000000000000000000) (252860526666666666666666997/299520000000000000000000000) 1318024393440000000 335539000000 769125338000000
theorem paid1980 : PrimeHeightJob row job step1980 := by
  have caps : p983.wheel.CapTable C1980 := (PhysicalCap.append C1980p0Bound C1980p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1980 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1982
private def C1982p0q : List (ℕ×ℕ) := [(217,23062),(273,23157),(234,23275),(288,23390),(302,23531),(329,23668),(345,23824),(357,23986),(400,24153),(434,24331),(455,24532),(505,24738),(562,24970),(617,25219),(600,25498),(0,25776)]
private def C1982p0 := absTableU 4 46883 C1982p0q
private theorem C1982p0Bound : p983.wheel.CapTable C1982p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 46883 C1982p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1982p1q : List (ℕ×ℕ) := [(0,25867)]
private def C1982p1 := absTableU 4 53018 C1982p1q
private theorem C1982p1Bound : p983.wheel.CapTable C1982p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 53018 C1982p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1982 : List (ℕ×ℕ) := (C1982p0++C1982p1)
def step1982 := priorityStep (252860526666666666666666997/299520000000000000000000000) (7907966666666666666666677/9360000000000000000000000) 1316022546118000000 334765000000 768534238000000
theorem paid1982 : PrimeHeightJob row job step1982 := by
  have caps : p983.wheel.CapTable C1982 := (PhysicalCap.append C1982p0Bound C1982p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1982 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt1872t2178Part6
end
section
namespace ClosedCusp.Aux195LightWAt1872t2178Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1984
private def C1984p0q : List (ℕ×ℕ) := [(172,21689),(205,21770),(213,21865),(236,21964),(259,22070),(271,22189),(312,22313),(349,22454),(364,22609),(378,22782),(441,22954),(474,23152),(453,23366),(520,23586),(519,23831),(0,24069)]
private def C1984p0 := absTableU 4 43882 C1984p0q
private theorem C1984p0Bound : p983.wheel.CapTable C1984p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 43882 C1984p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1984p1q : List (ℕ×ℕ) := [(0,24326)]
private def C1984p1 := absTableU 4 49624 C1984p1q
private theorem C1984p1Bound : p983.wheel.CapTable C1984p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 49624 C1984p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1984 : List (ℕ×ℕ) := (C1984p0++C1984p1)
def step1984 := priorityStep (7907966666666666666666677/9360000000000000000000000) (84416446666666666666666777/99840000000000000000000000) 1313358431614000000 333994000000 767944047000000
theorem paid1984 : PrimeHeightJob row job step1984 := by
  have caps : p983.wheel.CapTable C1984 := (PhysicalCap.append C1984p0Bound C1984p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1984 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1986
def qs1986 : List (ℕ×ℕ) := [(236,20404),(222,20513),(237,20618),(274,20731),(288,20856),(293,20994),(335,21133),(334,21289),(378,21452),(416,21619),(447,21811),(480,22016),(530,22235),(486,22482),(348,22707),(0,22867)]
def C1986 := absTableU 4 41129 qs1986
def step1986 := priorityStep (84416446666666666666666777/99840000000000000000000000) (126721873333333333333333499/149760000000000000000000000) 1311502587239000000 333226000000 767354762000000
theorem paid1986 : PrimeHeightJob row job step1986 := by
  have caps : p983.wheel.CapTable C1986 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 41129 qs1986 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1986 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1988
private def C1988p0q : List (ℕ×ℕ) := [(184,19187),(161,19270),(188,19354),(188,19444),(230,19534),(239,19631),(270,19745),(292,19866),(334,20002),(374,20151),(376,20319),(384,20495),(422,20677),(450,20875),(481,21089),(0,21308)]
private def C1988p0 := absTableU 4 38486 C1988p0q
private theorem C1988p0Bound : p983.wheel.CapTable C1988p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 38486 C1988p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1988p1q : List (ℕ×ℕ) := [(0,21501)]
private def C1988p1 := absTableU 4 43474 C1988p1q
private theorem C1988p1Bound : p983.wheel.CapTable C1988p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 43474 C1988p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1988 : List (ℕ×ℕ) := (C1988p0++C1988p1)
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1308366387503000000 332460000000 766766380000000
theorem paid1988 : PrimeHeightJob row job step1988 := by
  have caps : p983.wheel.CapTable C1988 := (PhysicalCap.append C1988p0Bound C1988p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1990
def qs1990 : List (ℕ×ℕ) := [(181,18052),(175,18134),(221,18210),(238,18319),(230,18433),(273,18542),(300,18664),(313,18807),(334,18959),(378,19114),(379,19284),(415,19468),(443,19662),(448,19857),(302,20068),(0,20206)]
def C1990 := absTableU 4 36047 qs1990
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1306724826639000000 331696000000 766178899000000
theorem paid1990 : PrimeHeightJob row job step1990 := by
  have caps : p983.wheel.CapTable C1990 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 36047 qs1990 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1992
def qs1992 : List (ℕ×ℕ) := [(158,16975),(165,17048),(186,17127),(214,17211),(217,17305),(248,17416),(250,17526),(286,17651),(322,17778),(331,17923),(369,18084),(378,18250),(428,18436),(385,18630),(398,18814),(0,19016)]
def C1992 := absTableU 4 33737 qs1992
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1303789867379000000 330934000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p983.wheel.CapTable C1992 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 33737 qs1992 QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
private def C1994p0q : List (ℕ×ℕ) := [(123,15963),(136,16030),(147,16088),(183,16159),(199,16236),(209,16332),(234,16432),(266,16540),(272,16659),(293,16793),(321,16933),(356,17082),(389,17241),(410,17427),(390,17618),(0,17797)]
private def C1994p0 := absTableU 4 31575 C1994p0q
private theorem C1994p0Bound : p983.wheel.CapTable C1994p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 31575 C1994p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1994p1q : List (ℕ×ℕ) := [(0,17859)]
private def C1994p1 := absTableU 4 35649 C1994p1q
private theorem C1994p1Bound : p983.wheel.CapTable C1994p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 35649 C1994p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1994 : List (ℕ×ℕ) := (C1994p0++C1994p1)
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1301477498873000000 330175000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p983.wheel.CapTable C1994 := (PhysicalCap.append C1994p0Bound C1994p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
private def C1996p0q : List (ℕ×ℕ) := [(128,15020),(137,15085),(149,15151),(170,15213),(196,15290),(200,15389),(229,15483),(241,15592),(258,15708),(279,15828),(277,15963),(329,16099),(349,16245),(391,16408),(334,16587),(0,16751)]
private def C1996p0 := absTableU 4 29578 C1996p0q
private theorem C1996p0Bound : p983.wheel.CapTable C1996p0 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 29578 C1996p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
private def C1996p1q : List (ℕ×ℕ) := [(0,16803)]
private def C1996p1 := absTableU 4 33367 C1996p1q
private theorem C1996p1Bound : p983.wheel.CapTable C1996p1 := QuotientTable.certify_fast p983 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book983 33367 C1996p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered983 (by decide +kernel)
def C1996 : List (ℕ×ℕ) := (C1996p0++C1996p1)
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1299280342707000000 329418000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p983.wheel.CapTable C1996 := (PhysicalCap.append C1996p0Bound C1996p1Bound)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
def qs1998 : List (ℕ×ℕ) := [(237,14053),(311,14108),(339,14179),(342,14264),(374,14350),(392,14437),(428,14533),(504,14628),(520,14743),(555,14871),(613,15000),(636,15145),(705,15298),(726,15462),(400,15634),(0,15730)]
def C1998 := absTableU 2 55365 qs1998
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1290982903453000000 328663000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p983.wheel.CapTable C1998 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 55365 qs1998 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step1998 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt1872t2178Part7
end
section
namespace ClosedCusp.Aux195LightWAt1872t2178Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2000
def qs2000 : List (ℕ×ℕ) := [(280,13233),(304,13298),(323,13375),(381,13453),(428,13530),(418,13633),(429,13741),(463,13852),(530,13960),(587,14081),(561,14216),(661,14353),(576,14508),(603,14642),(0,14794)]
def C2000 := absTableU 2 51905 qs2000
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1288646169573000000 327911000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p983.wheel.CapTable C2000 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 51905 qs2000 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
def qs2002 : List (ℕ×ℕ) := [(235,12444),(255,12498),(289,12559),(332,12620),(350,12699),(383,12785),(414,12872),(466,12973),(498,13078),(452,13201),(544,13315),(617,13444),(570,13583),(617,13722),(128,13876),(0,13907)]
def C2002 := absTableU 2 48556 qs2002
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1285620332891000000 327161000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p983.wheel.CapTable C2002 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 48556 qs2002 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2002 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2004
def qs2004 : List (ℕ×ℕ) := [(236,11702),(274,11760),(296,11825),(297,11895),(346,11973),(338,12049),(381,12136),(415,12228),(456,12325),(478,12432),(518,12552),(602,12670),(540,12808),(546,12932),(0,13061)]
def C2004 := absTableU 2 45481 qs2004
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1283344615707000000 326414000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p983.wheel.CapTable C2004 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 45481 qs2004 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
def qs2006 : List (ℕ×ℕ) := [(211,11009),(222,11063),(262,11113),(282,11176),(311,11246),(327,11313),(353,11400),(401,11487),(439,11580),(471,11683),(510,11794),(548,11922),(524,12052),(475,12183),(0,12295)]
def C2006 := absTableU 2 42590 qs2006
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1280749076285000000 325668000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p983.wheel.CapTable C2006 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 42590 qs2006 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2006 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2008
def qs2008 : List (ℕ×ℕ) := [(211,10349),(237,10397),(268,10452),(291,10511),(278,10586),(326,10661),(337,10735),(356,10820),(401,10908),(423,11002),(475,11105),(522,11214),(421,11342),(473,11450),(0,11555)]
def C2008 := absTableU 2 39838 qs2008
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1277785583353000000 324925000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p983.wheel.CapTable C2008 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 39838 qs2008 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
def qs2010 : List (ℕ×ℕ) := [(204,9734),(239,9782),(238,9840),(256,9903),(250,9966),(306,10033),(325,10099),(358,10178),(362,10265),(414,10357),(443,10452),(435,10561),(484,10670),(345,10783),(0,10870)]
def C2010 := absTableU 2 37326 qs2010
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1274843099908000000 324184000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p983.wheel.CapTable C2010 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 37326 qs2010 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
def qs2012 : List (ℕ×ℕ) := [(175,9170),(206,9215),(239,9259),(248,9316),(261,9378),(283,9445),(306,9510),(350,9588),(381,9669),(412,9760),(394,9860),(453,9960),(477,10074),(137,10182),(0,10217)]
def C2012 := absTableU 2 34975 qs2012
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1272384428832000000 323445000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p983.wheel.CapTable C2012 := QuotientTable.certify_fast p983 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book983 34975 qs2012 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered983 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
def qs2014 : List (ℕ×ℕ) := [(230,8631),(254,8681),(217,8744),(250,8801),(265,8867),(279,8936),(306,9005),(348,9081),(349,9162),(411,9251),(426,9341),(473,9452),(189,9570),(0,9615)]
def C2014 := absTableU 2 32784 qs2014
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1270395911164000000 322709000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p113.wheel.CapTable C2014 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32784 qs2014 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2014 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt1872t2178Part8
end
section
namespace ClosedCusp.Aux195LightWAt1872t2178Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2016
def qs2016 : List (ℕ×ℕ) := [(186,8114),(204,8155),(229,8199),(232,8261),(258,8323),(261,8386),(302,8455),(299,8524),(379,8603),(405,8685),(407,8786),(395,8892),(193,8995),(0,9042)]
def C2016 := absTableU 2 30676 qs2016
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1266792094666000000 321975000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p113.wheel.CapTable C2016 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30676 qs2016 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
def qs2018 : List (ℕ×ℕ) := [(62,7608),(48,7621),(57,7637),(17,7651),(68,7655),(64,7666),(10,7685),(55,7690),(30,7702),(18,7710),(15,7715),(41,7720),(14,7728),(35,7733),(15,7737),(17,7744),(20,7750),(15,7757),(9,7761),(53,7762),(9,7771),(10,7776),(9,7781),(17,7784),(35,7788),(4,7796),(16,7798),(27,7801),(5,7806),(5,7807),(15,7809),(7,7816),(42,7821),(7,7829),(15,7831),(17,7834),(14,7836),(12,7840),(9,7842),(48,7847),(6,7855),(7,7856),(26,7861),(14,7866),(10,7871),(17,7874),(15,7879),(26,7884),(4,7888),(3,7890),(8,7892),(1,7895),(30,7896),(26,7903),(6,7909),(2,7911),(4,7912),(10,7915),(7,7917),(10,7919),(8,7922),(4,7924),(30,7926),(41,7931),(19,7938),(4,7943),(29,7944),(7,7948),(13,7953),(7,7956),(1,7959),(37,7960),(30,7969),(10,7977),(0,7981),(26,7982),(16,7989),(4,7994),(32,7995),(2,8003),(3,8004),(7,8005),(6,8009),(29,8012),(38,8017),(6,8026),(29,8029),(4,8034),(25,8036),(10,8041),(1,8045),(12,8046),(10,8050),(35,8053),(44,8057),(2,8065),(12,8066),(2,8071),(11,8075),(59,8077),(4,8091),(5,8095),(12,8097),(7,8101),(30,8104),(5,8114),(4,8115),(5,8116),(62,8119),(20,8132),(2,8137),(12,8139),(24,8144),(7,8150),(37,8151),(8,8155),(16,8157),(1,8161),(20,8162),(8,8169),(102,8172),(10,8188),(32,8192),(30,8197),(69,8206),(13,8225),(45,8230),(1,8243),(40,8244),(24,8252),(24,8261),(8,8268),(77,8270),(18,8288),(8,8294),(8,8298),(31,8301),(74,8309),(17,8329),(71,8335),(8,8348),(30,8350),(13,8362),(106,8365),(24,8392),(132,8397),(4,8434),(159,8436),(7,8472),(110,8474),(0,8499)]
def C2018 := absTableU 2 28618 qs2018
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1254053621133000000 321243000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p109.wheel.CapTable C2018 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28618 qs2018 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
def qs2020 : List (ℕ×ℕ) := [(58,7162),(63,7177),(61,7193),(8,7206),(50,7209),(20,7222),(27,7229),(52,7238),(8,7249),(2,7250),(59,7251),(17,7263),(0,7269),(46,7270),(41,7280),(23,7290),(8,7295),(59,7298),(8,7311),(7,7314),(27,7318),(8,7325),(45,7329),(2,7339),(6,7340),(4,7341),(22,7344),(5,7352),(12,7355),(11,7360),(58,7361),(3,7368),(1,7370),(46,7371),(10,7379),(4,7382),(9,7385),(14,7387),(19,7392),(1,7399),(33,7400),(13,7407),(10,7409),(13,7410),(23,7415),(8,7422),(18,7426),(37,7431),(24,7439),(1,7440),(18,7441),(58,7445),(6,7457),(5,7461),(6,7462),(30,7464),(3,7470),(14,7472),(2,7477),(38,7478),(20,7487),(38,7492),(15,7498),(6,7503),(5,7508),(5,7509),(3,7511),(50,7513),(7,7524),(41,7527),(3,7538),(20,7540),(8,7545),(10,7546),(24,7548),(4,7553),(25,7555),(15,7561),(6,7566),(10,7568),(15,7571),(23,7574),(16,7582),(39,7588),(2,7600),(19,7602),(0,7606),(11,7607),(47,7608),(23,7618),(1,7623),(10,7624),(31,7628),(5,7640),(46,7643),(5,7651),(9,7653),(17,7654),(53,7661),(19,7667),(23,7674),(21,7680),(19,7686),(44,7693),(2,7702),(37,7703),(14,7714),(60,7717),(3,7730),(30,7732),(36,7736),(50,7748),(20,7762),(2,7764),(36,7765),(35,7773),(68,7787),(37,7802),(23,7811),(30,7822),(65,7827),(88,7840),(38,7862),(44,7870),(118,7883),(70,7913),(132,7929),(102,7959),(0,7989)]
def C2020 := absTableU 2 26806 qs2020
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1252052062012000000 320513000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p109.wheel.CapTable C2020 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26806 qs2020 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
def qs2022 : List (ℕ×ℕ) := [(66,6741),(62,6765),(12,6782),(48,6784),(24,6797),(23,6805),(47,6813),(8,6824),(29,6827),(22,6835),(4,6842),(4,6844),(22,6846),(17,6854),(24,6856),(1,6861),(46,6862),(10,6866),(3,6870),(49,6872),(4,6881),(33,6882),(16,6889),(12,6893),(28,6898),(11,6908),(8,6913),(21,6917),(14,6920),(44,6922),(10,6930),(32,6932),(29,6941),(11,6949),(0,6950),(2,6951),(25,6952),(32,6960),(14,6967),(32,6971),(15,6977),(5,6978),(14,6981),(11,6984),(15,6988),(67,6992),(1,7005),(5,7006),(24,7009),(8,7018),(11,7020),(28,7023),(5,7030),(6,7033),(31,7035),(5,7041),(15,7045),(7,7049),(23,7050),(9,7056),(2,7060),(5,7061),(22,7063),(4,7069),(7,7070),(8,7073),(5,7075),(16,7077),(47,7081),(9,7088),(38,7091),(4,7097),(8,7100),(0,7103),(16,7104),(7,7107),(12,7111),(3,7113),(67,7115),(2,7132),(4,7134),(29,7136),(11,7140),(9,7144),(7,7148),(16,7152),(32,7155),(10,7165),(0,7168),(6,7169),(27,7171),(41,7177),(14,7189),(9,7191),(1,7194),(17,7195),(0,7199),(35,7200),(59,7205),(1,7221),(15,7222),(4,7227),(25,7229),(27,7237),(26,7246),(14,7249),(51,7253),(29,7262),(3,7273),(53,7276),(6,7283),(77,7285),(51,7303),(20,7319),(39,7324),(22,7332),(28,7340),(71,7350),(40,7365),(30,7373),(15,7377),(41,7382),(57,7394),(51,7409),(83,7423),(119,7440),(69,7468),(95,7485),(0,7510)]
def C2022 := absTableU 2 25137 qs2022
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1249808550578000000 319786000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p109.wheel.CapTable C2022 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25137 qs2022 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
def qs2024 : List (ℕ×ℕ) := [(82,6338),(63,6358),(28,6376),(33,6381),(49,6393),(17,6406),(12,6411),(65,6415),(2,6428),(76,6429),(20,6447),(5,6451),(2,6454),(44,6455),(4,6468),(22,6471),(45,6478),(1,6484),(10,6485),(11,6488),(24,6493),(16,6500),(11,6505),(11,6507),(20,6512),(14,6517),(10,6521),(10,6522),(20,6526),(7,6533),(36,6534),(1,6541),(12,6542),(1,6547),(21,6548),(3,6553),(38,6554),(22,6562),(30,6565),(19,6573),(2,6578),(2,6579),(7,6580),(0,6581),(4,6582),(5,6584),(44,6586),(2,6598),(6,6600),(17,6602),(5,6608),(1,6610),(32,6611),(6,6616),(14,6618),(4,6620),(9,6622),(29,6625),(1,6632),(2,6633),(36,6635),(1,6644),(23,6645),(3,6649),(5,6650),(7,6652),(9,6654),(8,6657),(34,6660),(6,6666),(12,6668),(54,6673),(26,6681),(2,6685),(16,6688),(12,6695),(12,6699),(4,6701),(35,6702),(29,6712),(2,6720),(22,6722),(29,6726),(1,6735),(24,6736),(10,6740),(11,6743),(9,6747),(24,6749),(8,6760),(5,6762),(54,6764),(1,6779),(2,6780),(3,6781),(23,6782),(21,6787),(15,6791),(6,6797),(11,6799),(5,6803),(40,6805),(30,6815),(1,6824),(6,6825),(14,6827),(5,6831),(8,6833),(32,6835),(12,6846),(11,6850),(22,6855),(43,6857),(1,6864),(31,6865),(53,6870),(6,6881),(12,6883),(24,6886),(59,6891),(7,6911),(27,6915),(40,6920),(53,6926),(66,6940),(9,6956),(13,6960),(49,6963),(127,6973),(7,7000),(36,7001),(114,7011),(88,7045),(0,7069)]
def C2024 := absTableU 2 23524 qs2024
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1246104011340000000 319060000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p109.wheel.CapTable C2024 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23524 qs2024 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
def qs2026 : List (ℕ×ℕ) := [(66,5963),(84,5983),(5,5999),(65,6001),(25,6020),(35,6026),(21,6035),(38,6040),(7,6051),(28,6053),(42,6062),(0,6071),(26,6072),(16,6077),(8,6083),(8,6087),(58,6091),(15,6102),(2,6106),(3,6107),(46,6108),(0,6120),(27,6121),(11,6130),(21,6133),(0,6135),(9,6136),(19,6139),(25,6145),(3,6151),(17,6152),(0,6156),(0,6158),(35,6159),(3,6168),(4,6169),(18,6170),(4,6176),(30,6178),(4,6182),(5,6185),(17,6186),(15,6193),(18,6197),(1,6199),(5,6200),(4,6201),(12,6203),(16,6209),(26,6213),(0,6216),(11,6217),(3,6220),(18,6222),(6,6227),(20,6229),(11,6234),(4,6235),(0,6237),(7,6238),(17,6242),(1,6247),(10,6248),(23,6250),(1,6254),(8,6256),(14,6259),(14,6262),(23,6265),(24,6266),(2,6272),(1,6273),(4,6274),(21,6276),(10,6282),(9,6284),(24,6285),(1,6292),(14,6293),(42,6298),(11,6310),(4,6313),(36,6315),(16,6319),(2,6322),(0,6323),(4,6324),(21,6326),(14,6331),(22,6335),(23,6342),(33,6348),(18,6355),(12,6362),(4,6367),(6,6370),(33,6371),(49,6377),(5,6388),(2,6389),(50,6392),(10,6406),(14,6409),(28,6413),(7,6417),(12,6420),(97,6423),(2,6446),(18,6447),(4,6450),(29,6452),(48,6460),(60,6478),(26,6489),(12,6496),(23,6502),(71,6507),(56,6527),(8,6540),(90,6542),(49,6564),(26,6575),(79,6581),(45,6606),(118,6616),(0,6646)]
def C2026 := absTableU 2 22028 qs2026
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1243217922386000000 318337000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p109.wheel.CapTable C2026 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22028 qs2026 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
def qs2028 : List (ℕ×ℕ) := [(28,5607),(41,5614),(38,5621),(32,5633),(5,5641),(27,5644),(24,5649),(14,5654),(41,5658),(29,5669),(25,5674),(29,5681),(1,5684),(34,5685),(8,5696),(20,5701),(19,5708),(1,5713),(38,5715),(5,5721),(11,5724),(3,5726),(32,5728),(13,5732),(12,5737),(5,5743),(9,5745),(9,5747),(18,5750),(7,5754),(0,5757),(34,5758),(8,5763),(12,5765),(10,5768),(41,5770),(24,5777),(12,5784),(7,5786),(11,5791),(36,5795),(10,5804),(23,5805),(0,5811),(12,5812),(0,5815),(8,5816),(23,5817),(13,5823),(0,5826),(9,5827),(7,5830),(9,5833),(28,5836),(8,5841),(1,5845),(1,5846),(7,5847),(2,5849),(1,5850),(12,5851),(11,5855),(14,5859),(28,5862),(8,5865),(0,5869),(20,5870),(4,5874),(5,5877),(8,5880),(3,5884),(37,5885),(2,5889),(16,5891),(6,5895),(9,5896),(5,5899),(0,5900),(1,5901),(28,5903),(4,5910),(22,5912),(11,5915),(18,5922),(3,5928),(6,5930),(1,5931),(34,5932),(17,5937),(16,5941),(5,5942),(8,5943),(22,5946),(31,5955),(6,5962),(5,5965),(19,5967),(12,5973),(13,5976),(44,5981),(6,5987),(3,5988),(9,5989),(24,5990),(6,5997),(2,6000),(58,6001),(4,6015),(6,6020),(5,6022),(2,6023),(34,6025),(15,6032),(26,6036),(0,6043),(37,6044),(28,6053),(28,6062),(13,6068),(0,6071),(49,6072),(15,6086),(53,6094),(23,6101),(32,6108),(8,6116),(64,6119),(36,6134),(3,6146),(26,6149),(60,6153),(18,6170),(62,6176),(8,6191),(47,6195),(64,6206),(39,6221),(76,6231),(0,6254)]
def C2028 := absTableU 2 20581 qs2028
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1239540992231000000 317616000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p109.wheel.CapTable C2028 := QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20581 qs2028 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
def qs2030 : List (ℕ×ℕ) := [(76,5280),(23,5303),(53,5311),(18,5324),(52,5326),(3,5343),(15,5345),(28,5347),(31,5358),(0,5366),(33,5367),(7,5372),(38,5375),(5,5384),(4,5387),(4,5389),(36,5390),(8,5402),(2,5406),(14,5407),(19,5411),(25,5414),(1,5421),(12,5423),(26,5427),(11,5431),(14,5432),(1,5437),(3,5438),(17,5439),(16,5441),(14,5442),(22,5447),(4,5453),(4,5456),(11,5459),(3,5460),(13,5461),(6,5466),(8,5471),(5,5474),(1,5477),(33,5479),(10,5481),(11,5483),(3,5488),(16,5490),(3,5491),(5,5492),(10,5495),(30,5497),(1,5503),(12,5504),(5,5509),(13,5512),(4,5514),(1,5517),(1,5518),(18,5519),(4,5521),(2,5522),(5,5524),(3,5526),(20,5528),(31,5532),(5,5539),(6,5541),(27,5543),(10,5550),(1,5552),(1,5553),(11,5555),(20,5559),(7,5564),(22,5568),(17,5571),(18,5573),(5,5576),(2,5579),(17,5580),(3,5585),(4,5586),(35,5588),(8,5599),(1,5600),(5,5601),(14,5603),(0,5609),(25,5611),(15,5616),(16,5617),(8,5622),(7,5623),(21,5626),(2,5632),(7,5633),(34,5636),(22,5645),(11,5649),(32,5652),(9,5659),(11,5661),(1,5666),(2,5667),(33,5668),(43,5674),(30,5686),(13,5690),(16,5694),(6,5700),(11,5704),(77,5708),(7,5728),(3,5729),(36,5730),(58,5736),(9,5755),(2,5757),(94,5758),(32,5781),(9,5787),(20,5790),(52,5795),(51,5810),(17,5823),(57,5826),(66,5842),(14,5860),(70,5866),(0,5880)]
def C2030 := absTableU 2 19330 qs2030
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1237649762340000000 316898000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p97.wheel.CapTable C2030 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19330 qs2030 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2030 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt1872t2178Part9
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part0
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2180
def C2180 : List (ℕ×ℕ) := [(278,56),(288,57),(296,58),(297,59),(298,60),(300,60),(302,60),(304,60)]
def step2180 := priorityStep (27210678666666666666666703/29952000000000000000000000) (272301193333333333333333697/299520000000000000000000000) 837893518079000000 268637000000 714194803000000
theorem paid2180 : PrimeHeightJob row job step2180 := by
  have caps : p983.wheel.CapTable C2180 := SumWheel293.capDivisor _ (by decide +kernel) C2180 [(38,624),(39,624),(40,624),(40,624),(40,624),(41,624),(41,624),(41,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2180 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2182
def qs2182 : List (ℕ×ℕ) := [(3,53),(1,54),(5,55),(6,56),(0,57)]
def C2182 := absTableU 1 266 qs2182
def step2182 := priorityStep (272301193333333333333333697/299520000000000000000000000) (1746766666666666666666669/1920000000000000000000000) 831361825328000000 268062000000 713685093000000
theorem paid2182 : PrimeHeightJob row job step2182 := by
  have caps : p67.wheel.CapTable C2182 := DirectGrid.certified p67 1 286 266 (by decide) qs2182 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2182 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2184
def C2184 : List (ℕ×ℕ) := [(246,50),(252,51),(260,52),(261,53),(262,53),(263,53),(264,53),(265,53),(266,53)]
def step2184 := priorityStep (1746766666666666666666669/1920000000000000000000000) (272690006666666666666667031/299520000000000000000000000) 821316838889000000 267489000000 713176110000000
theorem paid2184 : PrimeHeightJob row job step2184 := by
  have caps : p983.wheel.CapTable C2184 := SumWheel293.capDivisor _ (by decide +kernel) C2184 [(33,624),(34,624),(35,624),(35,624),(36,624),(36,624),(36,624),(36,624),(36,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2184 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2186
def C2186 : List (ℕ×ℕ) := [(230,47),(240,48),(241,49),(243,50),(244,50),(245,50),(246,50),(247,51),(248,51),(249,51)]
def step2186 := priorityStep (272690006666666666666667031/299520000000000000000000000) (136442206666666666666666849/149760000000000000000000000) 812881141799000000 266917000000 712667852000000
theorem paid2186 : PrimeHeightJob row job step2186 := by
  have caps : p983.wheel.CapTable C2186 := SumWheel293.capDivisor _ (by decide +kernel) C2186 [(31,624),(32,624),(32,624),(33,624),(33,624),(33,624),(33,624),(33,624),(34,624),(34,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2186 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2188
def qs2188 : List (ℕ×ℕ) := [(11,46),(2,47),(0,48)]
def C2188 := absTableU 1 218 qs2188
def step2188 := priorityStep (136442206666666666666666849/149760000000000000000000000) (18205254666666666666666691/19968000000000000000000000) 827773248616000000 266347000000 712160318000000
theorem paid2188 : PrimeHeightJob row job step2188 := by
  have caps : p67.wheel.CapTable C2188 := DirectGrid.certified p67 1 234 218 (by decide) qs2188 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2188 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2190
def qs2190 : List (ℕ×ℕ) := [(5,43),(1,45),(0,46),(0,47)]
def C2190 := absTableU 1 210 qs2190
def step2190 := priorityStep (18205254666666666666666691/19968000000000000000000000) (34159153333333333333333379/37440000000000000000000000) 813508209847000000 265778000000 711653507000000
theorem paid2190 : PrimeHeightJob row job step2190 := by
  have caps : p67.wheel.CapTable C2190 := DirectGrid.certified p67 1 220 210 (by decide) qs2190 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2190 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2192
def qs2192 : List (ℕ×ℕ) := [(7,40),(3,41),(4,42),(0,43)]
def C2192 := absTableU 1 188 qs2192
def step2192 := priorityStep (34159153333333333333333379/37440000000000000000000000) (273467633333333333333333699/299520000000000000000000000) 805891484227000000 265212000000 711147416000000
theorem paid2192 : PrimeHeightJob row job step2192 := by
  have caps : p67.wheel.CapTable C2192 := DirectGrid.certified p67 1 206 188 (by decide) qs2192 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2192 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2194
def qs2194 : List (ℕ×ℕ) := [(3,38),(1,39),(3,40),(0,41)]
def C2194 := absTableU 1 182 qs2194
def step2194 := priorityStep (273467633333333333333333699/299520000000000000000000000) (15203446666666666666666687/16640000000000000000000000) 794035043524000000 264646000000 710642045000000
theorem paid2194 : PrimeHeightJob row job step2194 := by
  have caps : p67.wheel.CapTable C2194 := DirectGrid.certified p67 1 193 182 (by decide) qs2194 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2194 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part0
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part1
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2196
def C2196 : List (ℕ×ℕ) := [(168,36),(176,37),(177,38),(179,38)]
def step2196 := priorityStep (15203446666666666666666687/16640000000000000000000000) (273856446666666666666667033/299520000000000000000000000) 786897827063000000 264083000000 710137392000000
theorem paid2196 : PrimeHeightJob row job step2196 := by
  have caps : p983.wheel.CapTable C2196 := SumWheel293.capDivisor _ (by decide +kernel) C2196 [(24,624),(25,624),(25,624),(26,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2196 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2198
def qs2198 : List (ℕ×ℕ) := [(3,34),(5,35),(0,36)]
def C2198 := absTableU 1 158 qs2198
def step2198 := priorityStep (273856446666666666666667033/299520000000000000000000000) (2740508533333333333333337/2995200000000000000000000) 779683543451000000 263521000000 709633454000000
theorem paid2198 : PrimeHeightJob row job step2198 := by
  have caps : p67.wheel.CapTable C2198 := DirectGrid.certified p67 1 169 158 (by decide) qs2198 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2198 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2200
def qs2200 : List (ℕ×ℕ) := [(5,31),(3,32),(0,33),(0,34)]
def C2200 := absTableU 1 146 qs2200
def step2200 := priorityStep (2740508533333333333333337/2995200000000000000000000) (91415086666666666666666789/99840000000000000000000000) 754025478370000000 262960000000 709130232000000
theorem paid2200 : PrimeHeightJob row job step2200 := by
  have caps : p67.wheel.CapTable C2200 := DirectGrid.certified p67 1 158 146 (by decide) qs2200 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2200 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2202
def qs2202 : List (ℕ×ℕ) := [(3,29),(5,30),(0,31),(0,32)]
def C2202 := absTableU 1 136 qs2202
def step2202 := priorityStep (91415086666666666666666789/99840000000000000000000000) (137219833333333333333333517/149760000000000000000000000) 747598527680000000 262402000000 708627722000000
theorem paid2202 : PrimeHeightJob row job step2202 := by
  have caps : p67.wheel.CapTable C2202 := DirectGrid.certified p67 1 148 136 (by decide) qs2202 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2202 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2204
def qs2204 : List (ℕ×ℕ) := [(5,28),(1,29),(0,30)]
def C2204 := absTableU 1 130 qs2204
def step2204 := priorityStep (137219833333333333333333517/149760000000000000000000000) (274634073333333333333333701/299520000000000000000000000) 738400796229000000 261844000000 708125925000000
theorem paid2204 : PrimeHeightJob row job step2204 := by
  have caps : p67.wheel.CapTable C2204 := DirectGrid.certified p67 1 139 130 (by decide) qs2204 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2204 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2206
def qs2206 : List (ℕ×ℕ) := [(5,26),(2,27),(0,28)]
def C2206 := absTableU 1 120 qs2206
def step2206 := priorityStep (274634073333333333333333701/299520000000000000000000000) (5725593333333333333333341/6240000000000000000000000) 729643013087000000 261289000000 707624837000000
theorem paid2206 : PrimeHeightJob row job step2206 := by
  have caps : p67.wheel.CapTable C2206 := DirectGrid.certified p67 1 130 120 (by decide) qs2206 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2206 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2208
def C2208 : List (ℕ×ℕ) := [(114,25),(120,26),(121,27)]
def step2208 := priorityStep (5725593333333333333333341/6240000000000000000000000) (4231121333333333333333339/4608000000000000000000000) 724339094012000000 260735000000 707124458000000
theorem paid2208 : PrimeHeightJob row job step2208 := by
  have caps : p983.wheel.CapTable C2208 := SumWheel293.capDivisor _ (by decide +kernel) C2208 [(20,624),(21,624),(21,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2208 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2210
def C2210 : List (ℕ×ℕ) := [(110,24),(111,25),(112,25),(113,25)]
def step2210 := priorityStep (4231121333333333333333339/4608000000000000000000000) (137608646666666666666666851/149760000000000000000000000) 720974539721000000 260182000000 706624787000000
theorem paid2210 : PrimeHeightJob row job step2210 := by
  have caps : p983.wheel.CapTable C2210 := SumWheel293.capDivisor _ (by decide +kernel) C2210 [(19,624),(19,624),(20,624),(20,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2210 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part1
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part2
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2212
def C2212 : List (ℕ×ℕ) := [(100,23),(106,24)]
def step2212 := priorityStep (137608646666666666666666851/149760000000000000000000000) (30601300000000000000000041/33280000000000000000000000) 730468108654000000 259631000000 706125821000000
theorem paid2212 : PrimeHeightJob row job step2212 := by
  have caps : p983.wheel.CapTable C2212 := SumWheel293.capDivisor _ (by decide +kernel) C2212 [(18,624),(19,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2212 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2214
def C2214 : List (ℕ×ℕ) := [(94,22),(99,23)]
def step2214 := priorityStep (30601300000000000000000041/33280000000000000000000000) (68901526666666666666666759/74880000000000000000000000) 728525376982000000 259082000000 705627559000000
theorem paid2214 : PrimeHeightJob row job step2214 := by
  have caps : p983.wheel.CapTable C2214 := SumWheel293.capDivisor _ (by decide +kernel) C2214 [(17,624),(18,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2214 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2216
def C2216 : List (ℕ×ℕ) := [(90,21),(91,22),(92,22),(93,22)]
def step2216 := priorityStep (68901526666666666666666759/74880000000000000000000000) (275800513333333333333333703/299520000000000000000000000) 719501590915000000 258534000000 705130000000000
theorem paid2216 : PrimeHeightJob row job step2216 := by
  have caps : p983.wheel.CapTable C2216 := SumWheel293.capDivisor _ (by decide +kernel) C2216 [(16,624),(16,624),(17,624),(17,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2216 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2218
def C2218 : List (ℕ×ℕ) := [(80,19),(84,20),(87,21)]
def step2218 := priorityStep (275800513333333333333333703/299520000000000000000000000) (9199830666666666666666679/9984000000000000000000000) 711280113952000000 257987000000 704633142000000
theorem paid2218 : PrimeHeightJob row job step2218 := by
  have caps : p983.wheel.CapTable C2218 := SumWheel293.capDivisor _ (by decide +kernel) C2218 [(14,624),(15,624),(16,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2218 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2220
def C2220 : List (ℕ×ℕ) := [(76,18),(80,19),(81,20)]
def step2220 := priorityStep (9199830666666666666666679/9984000000000000000000000) (276189326666666666666667037/299520000000000000000000000) 694738739209000000 257443000000 704136983000000
theorem paid2220 : PrimeHeightJob row job step2220 := by
  have caps : p983.wheel.CapTable C2220 := SumWheel293.capDivisor _ (by decide +kernel) C2220 [(13,624),(14,624),(14,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2220 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2222
def C2222 : List (ℕ×ℕ) := [(70,17),(75,18),(76,18)]
def step2222 := priorityStep (276189326666666666666667037/299520000000000000000000000) (34547966666666666666666713/37440000000000000000000000) 695572438964000000 256899000000 703641523000000
theorem paid2222 : PrimeHeightJob row job step2222 := by
  have caps : p983.wheel.CapTable C2222 := SumWheel293.capDivisor _ (by decide +kernel) C2222 [(12,624),(13,624),(13,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2222 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2224
def C2224 : List (ℕ×ℕ) := [(66,16),(70,17),(71,18)]
def step2224 := priorityStep (34547966666666666666666713/37440000000000000000000000) (92192713333333333333333457/99840000000000000000000000) 681053999529000000 256358000000 703146760000000
theorem paid2224 : PrimeHeightJob row job step2224 := by
  have caps : p983.wheel.CapTable C2224 := SumWheel293.capDivisor _ (by decide +kernel) C2224 [(11,624),(12,624),(12,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2224 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2226
def C2226 : List (ℕ×ℕ) := [(66,16),(67,17)]
def step2226 := priorityStep (92192713333333333333333457/99840000000000000000000000) (138386273333333333333333519/149760000000000000000000000) 675241841234000000 255817000000 702652692000000
theorem paid2226 : PrimeHeightJob row job step2226 := by
  have caps : p983.wheel.CapTable C2226 := SumWheel293.capDivisor _ (by decide +kernel) C2226 [(11,624),(11,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2226 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part2
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part3
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2228
def C2228 : List (ℕ×ℕ) := [(60,15),(63,16)]
def step2228 := priorityStep (138386273333333333333333519/149760000000000000000000000) (55393390666666666666666741/59904000000000000000000000) 670478056252000000 255279000000 702159318000000
theorem paid2228 : PrimeHeightJob row job step2228 := by
  have caps : p983.wheel.CapTable C2228 := SumWheel293.capDivisor _ (by decide +kernel) C2228 [(10,624),(11,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2228 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2230
def C2230 : List (ℕ×ℕ) := [(56,14),(59,15)]
def step2230 := priorityStep (55393390666666666666666741/59904000000000000000000000) (7698926666666666666666677/8320000000000000000000000) 655748355886000000 254742000000 701666636000000
theorem paid2230 : PrimeHeightJob row job step2230 := by
  have caps : p983.wheel.CapTable C2230 := SumWheel293.capDivisor _ (by decide +kernel) C2230 [(9,624),(10,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2230 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2232
def C2232 : List (ℕ×ℕ) := [(50,13),(54,14),(55,14)]
def step2232 := priorityStep (7698926666666666666666677/8320000000000000000000000) (277355766666666666666667039/299520000000000000000000000) 663883373319000000 254206000000 701174645000000
theorem paid2232 : PrimeHeightJob row job step2232 := by
  have caps : p983.wheel.CapTable C2232 := SumWheel293.capDivisor _ (by decide +kernel) C2232 [(8,624),(9,624),(9,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2232 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2234
def C2234 : List (ℕ×ℕ) := [(50,13),(51,14)]
def step2234 := priorityStep (277355766666666666666667039/299520000000000000000000000) (10675006666666666666666681/11520000000000000000000000) 648422889928000000 253672000000 700683344000000
theorem paid2234 : PrimeHeightJob row job step2234 := by
  have caps : p983.wheel.CapTable C2234 := SumWheel293.capDivisor _ (by decide +kernel) C2234 [(8,624),(2,2)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2234 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2236
def C2236 : List (ℕ×ℕ) := [(47,12),(48,12)]
def step2236 := priorityStep (10675006666666666666666681/11520000000000000000000000) (92581526666666666666666791/99840000000000000000000000) 613549932054000000 253139000000 700192730000000
theorem paid2236 : PrimeHeightJob row job step2236 := by
  have caps : p983.wheel.CapTable C2236 := SumWheel293.capDivisor _ (by decide +kernel) C2236 [(7,624),(7,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2236 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2238
def C2238 : List (ℕ×ℕ) := [(42,11),(45,12)]
def step2238 := priorityStep (92581526666666666666666791/99840000000000000000000000) (1737118666666666666666669/1872000000000000000000000) 623847133167000000 252608000000 699702804000000
theorem paid2238 : PrimeHeightJob row job step2238 := by
  have caps : p983.wheel.CapTable C2238 := SumWheel293.capDivisor _ (by decide +kernel) C2238 [(6,624),(7,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2238 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2240
def C2240 : List (ℕ×ℕ) := [(42,11)]
def step2240 := priorityStep (1737118666666666666666669/1872000000000000000000000) (278133393333333333333333707/299520000000000000000000000) 603807350578000000 252078000000 699213562000000
theorem paid2240 : PrimeHeightJob row job step2240 := by
  have caps : p983.wheel.CapTable C2240 := SumWheel293.capDivisor _ (by decide +kernel) C2240 [(6,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2240 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2242
def C2242 : List (ℕ×ℕ) := [(36,10),(39,11),(40,11)]
def step2242 := priorityStep (278133393333333333333333707/299520000000000000000000000) (46387966666666666666666729/49920000000000000000000000) 623937388684000000 251550000000 698725004000000
theorem paid2242 : PrimeHeightJob row job step2242 := by
  have caps : p983.wheel.CapTable C2242 := SumWheel293.capDivisor _ (by decide +kernel) C2242 [(5,624),(6,624),(6,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2242 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part3
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part4
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2244
def C2244 : List (ℕ×ℕ) := [(36,10),(37,11)]
def step2244 := priorityStep (46387966666666666666666729/49920000000000000000000000) (278522206666666666666667041/299520000000000000000000000) 606518073913000000 251023000000 698237128000000
theorem paid2244 : PrimeHeightJob row job step2244 := by
  have caps : p983.wheel.CapTable C2244 := SumWheel293.capDivisor _ (by decide +kernel) C2244 [(5,624),(5,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2244 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2246
def C2246 : List (ℕ×ℕ) := [(32,9),(35,10)]
def step2246 := priorityStep (278522206666666666666667041/299520000000000000000000000) (69679153333333333333333427/74880000000000000000000000) 599625834436000000 250498000000 697749933000000
theorem paid2246 : PrimeHeightJob row job step2246 := by
  have caps : p983.wheel.CapTable C2246 := SumWheel293.capDivisor _ (by decide +kernel) C2246 [(4,624),(5,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2246 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2248
def C2248 : List (ℕ×ℕ) := [(32,9),(33,10)]
def step2248 := priorityStep (69679153333333333333333427/74880000000000000000000000) (247920906666666666666667/266240000000000000000000) 578949116007000000 249974000000 697263418000000
theorem paid2248 : PrimeHeightJob row job step2248 := by
  have caps : p983.wheel.CapTable C2248 := SumWheel293.capDivisor _ (by decide +kernel) C2248 [(4,624),(4,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2248 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2250
def C2250 : List (ℕ×ℕ) := [(30,8)]
def step2250 := priorityStep (247920906666666666666667/266240000000000000000000) (139552713333333333333333521/149760000000000000000000000) 514901949816000000 249452000000 696777580000000
theorem paid2250 : PrimeHeightJob row job step2250 := by
  have caps : p983.wheel.CapTable C2250 := SumWheel293.capDivisor _ (by decide +kernel) C2250 [(3,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2250 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2252
def C2252 : List (ℕ×ℕ) := [(26,7),(28,8),(29,8)]
def step2252 := priorityStep (139552713333333333333333521/149760000000000000000000000) (279299833333333333333333709/299520000000000000000000000) 527637096396000000 248931000000 696292419000000
theorem paid2252 : PrimeHeightJob row job step2252 := by
  have caps : p983.wheel.CapTable C2252 := SumWheel293.capDivisor _ (by decide +kernel) C2252 [(2,624),(3,624),(3,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2252 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2254
def C2254 : List (ℕ×ℕ) := [(26,7),(27,8)]
def step2254 := priorityStep (279299833333333333333333709/299520000000000000000000000) (11645593333333333333333349/12480000000000000000000000) 508966376710000000 248412000000 695807933000000
theorem paid2254 : PrimeHeightJob row job step2254 := by
  have caps : p983.wheel.CapTable C2254 := SumWheel293.capDivisor _ (by decide +kernel) C2254 [(2,624),(2,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2254 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2256
def C2256 : List (ℕ×ℕ) := [(25,7)]
def step2256 := priorityStep (11645593333333333333333349/12480000000000000000000000) (279688646666666666666667043/299520000000000000000000000) 487898037208000000 247894000000 695324121000000
theorem paid2256 : PrimeHeightJob row job step2256 := by
  have caps : p983.wheel.CapTable C2256 := SumWheel293.capDivisor _ (by decide +kernel) C2256 [(2,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2256 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2258
def C2258 : List (ℕ×ℕ) := [(23,7),(24,7)]
def step2258 := priorityStep (279688646666666666666667043/299520000000000000000000000) (27988305333333333333333371/29952000000000000000000000) 499377108748000000 247377000000 694840982000000
theorem paid2258 : PrimeHeightJob row job step2258 := by
  have caps : p983.wheel.CapTable C2258 := SumWheel293.capDivisor _ (by decide +kernel) C2258 [(2,624),(2,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2258 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part4
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part5
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2260
def C2260 : List (ℕ×ℕ) := [(20,6),(22,7)]
def step2260 := priorityStep (27988305333333333333333371/29952000000000000000000000) (7181473333333333333333343/7680000000000000000000000) 508175662643000000 246862000000 694358513000000
theorem paid2260 : PrimeHeightJob row job step2260 := by
  have caps : p983.wheel.CapTable C2260 := SumWheel293.capDivisor _ (by decide +kernel) C2260 [(1,624),(2,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2260 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2262
def C2262 : List (ℕ×ℕ) := [(20,6),(21,7)]
def step2262 := priorityStep (7181473333333333333333343/7680000000000000000000000) (70067966666666666666666761/74880000000000000000000000) 486317417446000000 246348000000 693876714000000
theorem paid2262 : PrimeHeightJob row job step2262 := by
  have caps : p983.wheel.CapTable C2262 := SumWheel293.capDivisor _ (by decide +kernel) C2262 [(1,624),(1,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2262 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2264
def C2264 : List (ℕ×ℕ) := [(19,6)]
def step2264 := priorityStep (70067966666666666666666761/74880000000000000000000000) (280466273333333333333333711/299520000000000000000000000) 453453800301000000 245836000000 693395583000000
theorem paid2264 : PrimeHeightJob row job step2264 := by
  have caps : p983.wheel.CapTable C2264 := SumWheel293.capDivisor _ (by decide +kernel) C2264 [(1,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2264 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2266
def C2266 : List (ℕ×ℕ) := [(18,6)]
def step2266 := priorityStep (280466273333333333333333711/299520000000000000000000000) (15592260000000000000000021/16640000000000000000000000) 460086640878000000 245325000000 692915118000000
theorem paid2266 : PrimeHeightJob row job step2266 := by
  have caps : p983.wheel.CapTable C2266 := SumWheel293.capDivisor _ (by decide +kernel) C2266 [(1,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2266 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2268
def C2268 : List (ℕ×ℕ) := [(16,5),(17,6)]
def step2268 := priorityStep (15592260000000000000000021/16640000000000000000000000) (56171017333333333333333409/59904000000000000000000000) 446618118063000000 244816000000 692435319000000
theorem paid2268 : PrimeHeightJob row job step2268 := by
  have caps : p983.wheel.CapTable C2268 := SumWheel293.capDivisor _ (by decide +kernel) C2268 [(0,624),(0,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2268 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2270
def C2270 : List (ℕ×ℕ) := [(16,5)]
def step2270 := priorityStep (56171017333333333333333409/59904000000000000000000000) (17565593333333333333333357/18720000000000000000000000) 391308998545000000 244308000000 691956184000000
theorem paid2270 : PrimeHeightJob row job step2270 := by
  have caps : p983.wheel.CapTable C2270 := SumWheel293.capDivisor _ (by decide +kernel) C2270 [(0,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2270 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2272
def C2272 : List (ℕ×ℕ) := [(15,5)]
def step2272 := priorityStep (17565593333333333333333357/18720000000000000000000000) (93747966666666666666666793/99840000000000000000000000) 393345219494000000 243801000000 691477712000000
theorem paid2272 : PrimeHeightJob row job step2272 := by
  have caps : p983.wheel.CapTable C2272 := SumWheel293.capDivisor _ (by decide +kernel) C2272 [(0,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2272 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2274
def C2274 : List (ℕ×ℕ) := [(14,5)]
def step2274 := priorityStep (93747966666666666666666793/99840000000000000000000000) (140719153333333333333333523/149760000000000000000000000) 393847539943000000 243296000000 690999901000000
theorem paid2274 : PrimeHeightJob row job step2274 := by
  have caps : p983.wheel.CapTable C2274 := SumWheel293.capDivisor _ (by decide +kernel) C2274 [(0,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p983.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2274 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part5
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2276
def qs2276 : List (ℕ×ℕ) := [(0,4),(0,5)]
def C2276 := absTableU 1 12 qs2276
def step2276 := priorityStep (140719153333333333333333523/149760000000000000000000000) (281632713333333333333333713/299520000000000000000000000) 386366410672000000 242792000000 690522750000000
theorem paid2276 : PrimeHeightJob row job step2276 := by
  have caps : p67.wheel.CapTable C2276 := DirectGrid.certified p67 1 14 12 (by decide) qs2276 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2276 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2278
def qs2278 : List (ℕ×ℕ) := [(0,4)]
def C2278 := absTableU 1 12 qs2278
def step2278 := priorityStep (281632713333333333333333713/299520000000000000000000000) (4697118666666666666666673/4992000000000000000000000) 311884528815000000 242289000000 690046257000000
theorem paid2278 : PrimeHeightJob row job step2278 := by
  have caps : p67.wheel.CapTable C2278 := DirectGrid.certified p67 1 13 12 (by decide) qs2278 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2278 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2280
def qs2280 : List (ℕ×ℕ) := [(0,4)]
def C2280 := absTableU 1 12 qs2280
def step2280 := priorityStep (4697118666666666666666673/4992000000000000000000000) (282021526666666666666667047/299520000000000000000000000) 307484135039000000 241788000000 689570422000000
theorem paid2280 : PrimeHeightJob row job step2280 := by
  have caps : p67.wheel.CapTable C2280 := DirectGrid.certified p67 1 13 12 (by decide) qs2280 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2280 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2282
def qs2282 : List (ℕ×ℕ) := [(0,4)]
def C2282 := absTableU 1 11 qs2282
def step2282 := priorityStep (282021526666666666666667047/299520000000000000000000000) (141107966666666666666666857/149760000000000000000000000) 301043511374000000 241289000000 689095242000000
theorem paid2282 : PrimeHeightJob row job step2282 := by
  have caps : p67.wheel.CapTable C2282 := DirectGrid.certified p67 1 12 11 (by decide) qs2282 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2282 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2284
def qs2284 : List (ℕ×ℕ) := [(0,4)]
def C2284 := absTableU 1 10 qs2284
def step2284 := priorityStep (141107966666666666666666857/149760000000000000000000000) (31378926666666666666666709/33280000000000000000000000) 292305433509000000 240790000000 688620717000000
theorem paid2284 : PrimeHeightJob row job step2284 := by
  have caps : p67.wheel.CapTable C2284 := DirectGrid.certified p67 1 11 10 (by decide) qs2284 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2284 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2286
def qs2286 : List (ℕ×ℕ) := [(0,4)]
def C2286 := absTableU 1 10 qs2286
def step2286 := priorityStep (31378926666666666666666709/33280000000000000000000000) (2717353333333333333333337/2880000000000000000000000) 280987121815000000 240294000000 688146845000000
theorem paid2286 : PrimeHeightJob row job step2286 := by
  have caps : p67.wheel.CapTable C2286 := DirectGrid.certified p67 1 11 10 (by decide) qs2286 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2286 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2288
def qs2288 : List (ℕ×ℕ) := [(0,3),(0,4)]
def C2288 := absTableU 1 8 qs2288
def step2288 := priorityStep (2717353333333333333333337/2880000000000000000000000) (56559830666666666666666743/59904000000000000000000000) 265062995889000000 239798000000 687673624000000
theorem paid2288 : PrimeHeightJob row job step2288 := by
  have caps : p67.wheel.CapTable C2288 := DirectGrid.certified p67 1 10 8 (by decide) qs2288 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2288 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2290
def qs2290 : List (ℕ×ℕ) := [(0,3)]
def C2290 := absTableU 1 8 qs2290
def step2290 := priorityStep (56559830666666666666666743/59904000000000000000000000) (47165593333333333333333397/49920000000000000000000000) 187102992117000000 239304000000 687201054000000
theorem paid2290 : PrimeHeightJob row job step2290 := by
  have caps : p67.wheel.CapTable C2290 := DirectGrid.certified p67 1 9 8 (by decide) qs2290 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2290 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part6
end
section
namespace ClosedCusp.Aux195LightWAt2180t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open Window194Plan195To196 Aux195WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2292
def qs2292 : List (ℕ×ℕ) := [(0,3)]
def C2292 := absTableU 1 8 qs2292
def step2292 := priorityStep (47165593333333333333333397/49920000000000000000000000) (283187966666666666666667049/299520000000000000000000000) 171317955426000000 238811000000 686729133000000
theorem paid2292 : PrimeHeightJob row job step2292 := by
  have caps : p67.wheel.CapTable C2292 := DirectGrid.certified p67 1 9 8 (by decide) qs2292 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2292 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2294
def qs2294 : List (ℕ×ℕ) := [(0,3)]
def C2294 := absTableU 1 7 qs2294
def step2294 := priorityStep (283187966666666666666667049/299520000000000000000000000) (70845593333333333333333429/74880000000000000000000000) 152521200015000000 238319000000 686257860000000
theorem paid2294 : PrimeHeightJob row job step2294 := by
  have caps : p67.wheel.CapTable C2294 := DirectGrid.certified p67 1 8 7 (by decide) qs2294 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2294 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2296
def qs2296 : List (ℕ×ℕ) := [(0,3)]
def C2296 := absTableU 1 7 qs2296
def step2296 := priorityStep (70845593333333333333333429/74880000000000000000000000) (94525593333333333333333461/99840000000000000000000000) 130376010303000000 237829000000 685787233000000
theorem paid2296 : PrimeHeightJob row job step2296 := by
  have caps : p67.wheel.CapTable C2296 := DirectGrid.certified p67 1 8 7 (by decide) qs2296 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl (.slab .leaf .leaf) job step2296 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2298
def qs2298 : List (ℕ×ℕ) := [(0,2),(0,3)]
def C2298 := absTableU 1 6 qs2298
def step2298 := priorityStep (94525593333333333333333461/99840000000000000000000000) (5675423733333333333333341/5990400000000000000000000) 99649248459000000 237340000000 685317251000000
theorem paid2298 : PrimeHeightJob row job step2298 := by
  have caps : p67.wheel.CapTable C2298 := DirectGrid.certified p67 1 8 6 (by decide) qs2298 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2298 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2300
def qs2300 : List (ℕ×ℕ) := [(0,2)]
def C2300 := absTableU 1 6 qs2300
def step2300 := priorityStep (5675423733333333333333341/5990400000000000000000000) (283965593333333333333333717/299520000000000000000000000) 49821208958000000 236853000000 684847913000000
theorem paid2300 : PrimeHeightJob row job step2300 := by
  have caps : p67.wheel.CapTable C2300 := DirectGrid.certified p67 1 7 6 (by decide) qs2300 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2300 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2302
def qs2302 : List (ℕ×ℕ) := [(0,2)]
def C2302 := absTableU 1 6 qs2302
def step2302 := priorityStep (283965593333333333333333717/299520000000000000000000000) (246666666666666666666667/260000000000000000000000) 26792104567000000 236367000000 684379217000000
theorem paid2302 : PrimeHeightJob row job step2302 := by
  have caps : p67.wheel.CapTable C2302 := DirectGrid.certified p67 1 7 6 (by decide) qs2302 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p67.wheel) caps row Aux195WheelTails.admiss Aux195WheelTails.degree 196 rfl .leaf job step2302 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux195LightWAt2180t2302Part7
end
end

-- SmoothPrices.MiddleAux.R195Light.Physical432
section
namespace ClosedCusp.Aux195LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 432 ≤ i) (upper : i < 450) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195At1728.paid pe
  · exact Aux195At1732.paid pe
  · exact Aux195At1736.paid pe
  · exact Aux195At1740.paid pe
  · exact Aux195At1744.paid pe
  · exact Aux195At1748.paid pe
  · exact Aux195At1752.paid pe
  · exact Aux195At1756.paid pe
  · exact Aux195Terminal1760.paid pe
  · exact Aux195Terminal1764.paid pe
  · exact Aux195Terminal1768.paid pe
  · exact Aux195Terminal1772.paid pe
  · exact Aux195Terminal1776.paid pe
  · exact Aux195Terminal1780.paid pe
  · exact Aux195Terminal1784.paid pe
  · exact Aux195Terminal1788.paid pe
  · exact Aux195Terminal1792.paid pe
  · exact Aux195Terminal1796.paid pe
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 450 ≤ i) (upper : i < 468) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195Terminal1800.paid pe
  · exact Aux195Terminal1804.paid pe
  · exact Aux195Terminal1808.paid pe
  · exact Aux195Terminal1812.paid pe
  · exact Aux195Terminal1816.paid pe
  · exact Aux195Terminal1820.paid pe
  · exact Aux195Terminal1824.paid pe
  · exact Aux195Terminal1828.paid pe
  · exact Aux195Terminal1832.paid pe
  · exact Aux195Terminal1836.paid pe
  · exact Aux195Terminal1840.paid pe
  · exact Aux195Terminal1844.paid pe
  · exact Aux195Terminal1848.paid pe
  · exact Aux195Terminal1852.paid pe
  · exact Aux195Terminal1856.paid pe
  · exact Aux195Terminal1860.paid pe
  · exact Aux195Terminal1864.paid pe
  · exact Aux195Terminal1868.paid pe
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 468 ≤ i) (upper : i < 486) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part0.paid1872
  · exact Aux195LightWAt1872t2178Part0.paid1874
  · exact Aux195LightWAt1872t2178Part0.paid1876
  · exact Aux195LightWAt1872t2178Part0.paid1878
  · exact Aux195LightWAt1872t2178Part0.paid1880
  · exact Aux195LightWAt1872t2178Part0.paid1882
  · exact Aux195LightWAt1872t2178Part0.paid1884
  · exact Aux195LightWAt1872t2178Part0.paid1886
  · exact Aux195LightWAt1872t2178Part1.paid1888
  · exact Aux195LightWAt1872t2178Part1.paid1890
  · exact Aux195LightWAt1872t2178Part1.paid1892
  · exact Aux195LightWAt1872t2178Part1.paid1894
  · exact Aux195LightWAt1872t2178Part1.paid1896
  · exact Aux195LightWAt1872t2178Part1.paid1898
  · exact Aux195LightWAt1872t2178Part1.paid1900
  · exact Aux195LightWAt1872t2178Part1.paid1902
  · exact Aux195LightWAt1872t2178Part2.paid1904
  · exact Aux195LightWAt1872t2178Part2.paid1906
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 486 ≤ i) (upper : i < 504) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part2.paid1908
  · exact Aux195LightWAt1872t2178Part2.paid1910
  · exact Aux195LightWAt1872t2178Part2.paid1912
  · exact Aux195LightWAt1872t2178Part2.paid1914
  · exact Aux195LightWAt1872t2178Part2.paid1916
  · exact Aux195LightWAt1872t2178Part2.paid1918
  · exact Aux195LightWAt1872t2178Part3.paid1920
  · exact Aux195LightWAt1872t2178Part3.paid1922
  · exact Aux195LightWAt1872t2178Part3.paid1924
  · exact Aux195LightWAt1872t2178Part3.paid1926
  · exact Aux195LightWAt1872t2178Part3.paid1928
  · exact Aux195LightWAt1872t2178Part3.paid1930
  · exact Aux195LightWAt1872t2178Part3.paid1932
  · exact Aux195LightWAt1872t2178Part3.paid1934
  · exact Aux195LightWAt1872t2178Part4.paid1936
  · exact Aux195LightWAt1872t2178Part4.paid1938
  · exact Aux195LightWAt1872t2178Part4.paid1940
  · exact Aux195LightWAt1872t2178Part4.paid1942
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 504 ≤ i) (upper : i < 522) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part4.paid1944
  · exact Aux195LightWAt1872t2178Part4.paid1946
  · exact Aux195LightWAt1872t2178Part4.paid1948
  · exact Aux195LightWAt1872t2178Part4.paid1950
  · exact Aux195LightWAt1872t2178Part5.paid1952
  · exact Aux195LightWAt1872t2178Part5.paid1954
  · exact Aux195LightWAt1872t2178Part5.paid1956
  · exact Aux195LightWAt1872t2178Part5.paid1958
  · exact Aux195LightWAt1872t2178Part5.paid1960
  · exact Aux195LightWAt1872t2178Part5.paid1962
  · exact Aux195LightWAt1872t2178Part5.paid1964
  · exact Aux195LightWAt1872t2178Part5.paid1966
  · exact Aux195LightWAt1872t2178Part6.paid1968
  · exact Aux195LightWAt1872t2178Part6.paid1970
  · exact Aux195LightWAt1872t2178Part6.paid1972
  · exact Aux195LightWAt1872t2178Part6.paid1974
  · exact Aux195LightWAt1872t2178Part6.paid1976
  · exact Aux195LightWAt1872t2178Part6.paid1978
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 522 ≤ i) (upper : i < 540) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part6.paid1980
  · exact Aux195LightWAt1872t2178Part6.paid1982
  · exact Aux195LightWAt1872t2178Part7.paid1984
  · exact Aux195LightWAt1872t2178Part7.paid1986
  · exact Aux195LightWAt1872t2178Part7.paid1988
  · exact Aux195LightWAt1872t2178Part7.paid1990
  · exact Aux195LightWAt1872t2178Part7.paid1992
  · exact Aux195LightWAt1872t2178Part7.paid1994
  · exact Aux195LightWAt1872t2178Part7.paid1996
  · exact Aux195LightWAt1872t2178Part7.paid1998
  · exact Aux195LightWAt1872t2178Part8.paid2000
  · exact Aux195LightWAt1872t2178Part8.paid2002
  · exact Aux195LightWAt1872t2178Part8.paid2004
  · exact Aux195LightWAt1872t2178Part8.paid2006
  · exact Aux195LightWAt1872t2178Part8.paid2008
  · exact Aux195LightWAt1872t2178Part8.paid2010
  · exact Aux195LightWAt1872t2178Part8.paid2012
  · exact Aux195LightWAt1872t2178Part8.paid2014
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 540 ≤ i) (upper : i < 558) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part9.paid2016
  · exact Aux195LightWAt1872t2178Part9.paid2018
  · exact Aux195LightWAt1872t2178Part9.paid2020
  · exact Aux195LightWAt1872t2178Part9.paid2022
  · exact Aux195LightWAt1872t2178Part9.paid2024
  · exact Aux195LightWAt1872t2178Part9.paid2026
  · exact Aux195LightWAt1872t2178Part9.paid2028
  · exact Aux195LightWAt1872t2178Part9.paid2030
  · exact Aux195LightWAt1872t2178Part10.paid2032
  · exact Aux195LightWAt1872t2178Part10.paid2034
  · exact Aux195LightWAt1872t2178Part10.paid2036
  · exact Aux195LightWAt1872t2178Part10.paid2038
  · exact Aux195LightWAt1872t2178Part10.paid2040
  · exact Aux195LightWAt1872t2178Part10.paid2042
  · exact Aux195LightWAt1872t2178Part10.paid2044
  · exact Aux195LightWAt1872t2178Part10.paid2046
  · exact Aux195LightWAt1872t2178Part11.paid2048
  · exact Aux195LightWAt1872t2178Part11.paid2050
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 558 ≤ i) (upper : i < 576) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part11.paid2052
  · exact Aux195LightWAt1872t2178Part11.paid2054
  · exact Aux195LightWAt1872t2178Part11.paid2056
  · exact Aux195LightWAt1872t2178Part11.paid2058
  · exact Aux195LightWAt1872t2178Part11.paid2060
  · exact Aux195LightWAt1872t2178Part11.paid2062
  · exact Aux195LightWAt1872t2178Part12.paid2064
  · exact Aux195LightWAt1872t2178Part12.paid2066
  · exact Aux195LightWAt1872t2178Part12.paid2068
  · exact Aux195LightWAt1872t2178Part12.paid2070
  · exact Aux195LightWAt1872t2178Part12.paid2072
  · exact Aux195LightWAt1872t2178Part12.paid2074
  · exact Aux195LightWAt1872t2178Part12.paid2076
  · exact Aux195LightWAt1872t2178Part12.paid2078
  · exact Aux195LightWAt1872t2178Part13.paid2080
  · exact Aux195LightWAt1872t2178Part13.paid2082
  · exact Aux195LightWAt1872t2178Part13.paid2084
  · exact Aux195LightWAt1872t2178Part13.paid2086
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 576 ≤ i) (upper : i < 594) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part13.paid2088
  · exact Aux195LightWAt1872t2178Part13.paid2090
  · exact Aux195LightWAt1872t2178Part13.paid2092
  · exact Aux195LightWAt1872t2178Part13.paid2094
  · exact Aux195LightWAt1872t2178Part14.paid2096
  · exact Aux195LightWAt1872t2178Part14.paid2098
  · exact Aux195LightWAt1872t2178Part14.paid2100
  · exact Aux195LightWAt1872t2178Part14.paid2102
  · exact Aux195LightWAt1872t2178Part14.paid2104
  · exact Aux195LightWAt1872t2178Part14.paid2106
  · exact Aux195LightWAt1872t2178Part14.paid2108
  · exact Aux195LightWAt1872t2178Part14.paid2110
  · exact Aux195LightWAt1872t2178Part15.paid2112
  · exact Aux195LightWAt1872t2178Part15.paid2114
  · exact Aux195LightWAt1872t2178Part15.paid2116
  · exact Aux195LightWAt1872t2178Part15.paid2118
  · exact Aux195LightWAt1872t2178Part15.paid2120
  · exact Aux195LightWAt1872t2178Part15.paid2122
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 594 ≤ i) (upper : i < 612) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part15.paid2124
  · exact Aux195LightWAt1872t2178Part15.paid2126
  · exact Aux195LightWAt1872t2178Part16.paid2128
  · exact Aux195LightWAt1872t2178Part16.paid2130
  · exact Aux195LightWAt1872t2178Part16.paid2132
  · exact Aux195LightWAt1872t2178Part16.paid2134
  · exact Aux195LightWAt1872t2178Part16.paid2136
  · exact Aux195LightWAt1872t2178Part16.paid2138
  · exact Aux195LightWAt1872t2178Part16.paid2140
  · exact Aux195LightWAt1872t2178Part16.paid2142
  · exact Aux195LightWAt1872t2178Part17.paid2144
  · exact Aux195LightWAt1872t2178Part17.paid2146
  · exact Aux195LightWAt1872t2178Part17.paid2148
  · exact Aux195LightWAt1872t2178Part17.paid2150
  · exact Aux195LightWAt1872t2178Part17.paid2152
  · exact Aux195LightWAt1872t2178Part17.paid2154
  · exact Aux195LightWAt1872t2178Part17.paid2156
  · exact Aux195LightWAt1872t2178Part17.paid2158
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 612 ≤ i) (upper : i < 630) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt1872t2178Part18.paid2160
  · exact Aux195LightWAt1872t2178Part18.paid2162
  · exact Aux195LightWAt1872t2178Part18.paid2164
  · exact Aux195LightWAt1872t2178Part18.paid2166
  · exact Aux195LightWAt1872t2178Part18.paid2168
  · exact Aux195LightWAt1872t2178Part18.paid2170
  · exact Aux195LightWAt1872t2178Part18.paid2172
  · exact Aux195LightWAt1872t2178Part18.paid2174
  · exact Aux195LightWAt1872t2178Part19.paid2176
  · exact Aux195LightWAt1872t2178Part19.paid2178
  · exact Aux195LightWAt2180t2302Part0.paid2180
  · exact Aux195LightWAt2180t2302Part0.paid2182
  · exact Aux195LightWAt2180t2302Part0.paid2184
  · exact Aux195LightWAt2180t2302Part0.paid2186
  · exact Aux195LightWAt2180t2302Part0.paid2188
  · exact Aux195LightWAt2180t2302Part0.paid2190
  · exact Aux195LightWAt2180t2302Part0.paid2192
  · exact Aux195LightWAt2180t2302Part0.paid2194
theorem block630 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 630 ≤ i) (upper : i < 648) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt2180t2302Part1.paid2196
  · exact Aux195LightWAt2180t2302Part1.paid2198
  · exact Aux195LightWAt2180t2302Part1.paid2200
  · exact Aux195LightWAt2180t2302Part1.paid2202
  · exact Aux195LightWAt2180t2302Part1.paid2204
  · exact Aux195LightWAt2180t2302Part1.paid2206
  · exact Aux195LightWAt2180t2302Part1.paid2208
  · exact Aux195LightWAt2180t2302Part1.paid2210
  · exact Aux195LightWAt2180t2302Part2.paid2212
  · exact Aux195LightWAt2180t2302Part2.paid2214
  · exact Aux195LightWAt2180t2302Part2.paid2216
  · exact Aux195LightWAt2180t2302Part2.paid2218
  · exact Aux195LightWAt2180t2302Part2.paid2220
  · exact Aux195LightWAt2180t2302Part2.paid2222
  · exact Aux195LightWAt2180t2302Part2.paid2224
  · exact Aux195LightWAt2180t2302Part2.paid2226
  · exact Aux195LightWAt2180t2302Part3.paid2228
  · exact Aux195LightWAt2180t2302Part3.paid2230
end ClosedCusp.Aux195LightFunding
end

-- SmoothPrices.MiddleAux.R195Light.Physical648
section
namespace ClosedCusp.Aux195LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem block648 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 648 ≤ i) (upper : i < 666) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt2180t2302Part3.paid2232
  · exact Aux195LightWAt2180t2302Part3.paid2234
  · exact Aux195LightWAt2180t2302Part3.paid2236
  · exact Aux195LightWAt2180t2302Part3.paid2238
  · exact Aux195LightWAt2180t2302Part3.paid2240
  · exact Aux195LightWAt2180t2302Part3.paid2242
  · exact Aux195LightWAt2180t2302Part4.paid2244
  · exact Aux195LightWAt2180t2302Part4.paid2246
  · exact Aux195LightWAt2180t2302Part4.paid2248
  · exact Aux195LightWAt2180t2302Part4.paid2250
  · exact Aux195LightWAt2180t2302Part4.paid2252
  · exact Aux195LightWAt2180t2302Part4.paid2254
  · exact Aux195LightWAt2180t2302Part4.paid2256
  · exact Aux195LightWAt2180t2302Part4.paid2258
  · exact Aux195LightWAt2180t2302Part5.paid2260
  · exact Aux195LightWAt2180t2302Part5.paid2262
  · exact Aux195LightWAt2180t2302Part5.paid2264
  · exact Aux195LightWAt2180t2302Part5.paid2266
theorem block666 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lower : 666 ≤ i) (upper : i < 684) :
    PrimeHeightJob Aux195Light.row Aux195Light.job (Aux195Light.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux195LightWAt2180t2302Part5.paid2268
  · exact Aux195LightWAt2180t2302Part5.paid2270
  · exact Aux195LightWAt2180t2302Part5.paid2272
  · exact Aux195LightWAt2180t2302Part5.paid2274
  · exact Aux195LightWAt2180t2302Part6.paid2276
  · exact Aux195LightWAt2180t2302Part6.paid2278
  · exact Aux195LightWAt2180t2302Part6.paid2280
  · exact Aux195LightWAt2180t2302Part6.paid2282
  · exact Aux195LightWAt2180t2302Part6.paid2284
  · exact Aux195LightWAt2180t2302Part6.paid2286
  · exact Aux195LightWAt2180t2302Part6.paid2288
  · exact Aux195LightWAt2180t2302Part6.paid2290
  · exact Aux195LightWAt2180t2302Part7.paid2292
  · exact Aux195LightWAt2180t2302Part7.paid2294
  · exact Aux195LightWAt2180t2302Part7.paid2296
  · exact Aux195LightWAt2180t2302Part7.paid2298
  · exact Aux195LightWAt2180t2302Part7.paid2300
  · exact Aux195LightWAt2180t2302Part7.paid2302
end ClosedCusp.Aux195LightFunding
end

-- SmoothPrices.MiddleAux.R195Light.Complete
section
namespace ClosedCusp.Aux195LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open Aux195Light
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have size : steps.length=684 := by decide +kernel
  have gate : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases h0 : i < 18
    · exact block0 pe i (by omega) h0
    by_cases h18 : i < 36
    · exact block18 pe i (by omega) h18
    by_cases h36 : i < 54
    · exact block36 pe i (by omega) h36
    by_cases h54 : i < 72
    · exact block54 pe i (by omega) h54
    by_cases h72 : i < 90
    · exact block72 pe i (by omega) h72
    by_cases h90 : i < 108
    · exact block90 pe i (by omega) h90
    by_cases h108 : i < 126
    · exact block108 pe i (by omega) h108
    by_cases h126 : i < 144
    · exact block126 pe i (by omega) h126
    by_cases h144 : i < 162
    · exact block144 pe i (by omega) h144
    by_cases h162 : i < 180
    · exact block162 pe i (by omega) h162
    by_cases h180 : i < 198
    · exact block180 pe i (by omega) h180
    by_cases h198 : i < 216
    · exact block198 pe i (by omega) h198
    by_cases h216 : i < 234
    · exact block216 pe i (by omega) h216
    by_cases h234 : i < 252
    · exact block234 pe i (by omega) h234
    by_cases h252 : i < 270
    · exact block252 pe i (by omega) h252
    by_cases h270 : i < 288
    · exact block270 pe i (by omega) h270
    by_cases h288 : i < 306
    · exact block288 pe i (by omega) h288
    by_cases h306 : i < 324
    · exact block306 pe i (by omega) h306
    by_cases h324 : i < 342
    · exact block324 pe i (by omega) h324
    by_cases h342 : i < 360
    · exact block342 pe i (by omega) h342
    by_cases h360 : i < 378
    · exact block360 pe i (by omega) h360
    by_cases h378 : i < 396
    · exact block378 pe i (by omega) h378
    by_cases h396 : i < 414
    · exact block396 pe i (by omega) h396
    by_cases h414 : i < 432
    · exact block414 pe i (by omega) h414
    by_cases h432 : i < 450
    · exact block432 pe i (by omega) h432
    by_cases h450 : i < 468
    · exact block450 pe i (by omega) h450
    by_cases h468 : i < 486
    · exact block468 pe i (by omega) h468
    by_cases h486 : i < 504
    · exact block486 pe i (by omega) h486
    by_cases h504 : i < 522
    · exact block504 pe i (by omega) h504
    by_cases h522 : i < 540
    · exact block522 pe i (by omega) h522
    by_cases h540 : i < 558
    · exact block540 pe i (by omega) h540
    by_cases h558 : i < 576
    · exact block558 pe i (by omega) h558
    by_cases h576 : i < 594
    · exact block576 pe i (by omega) h576
    by_cases h594 : i < 612
    · exact block594 pe i (by omega) h594
    by_cases h612 : i < 630
    · exact block612 pe i (by omega) h612
    by_cases h630 : i < 648
    · exact block630 pe i (by omega) h630
    by_cases h648 : i < 666
    · exact block648 pe i (by omega) h648
    exact block666 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using gate
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (Curve194Strong.credit pe) (by decide +kernel) Curve194Strong.degree (by decide +kernel) ?_ (Aux195Light.debit (paid pe)) n hn on
  intro t ht; change t ∈ some (198:ℚ) at ht
  have eq : 198=t := by simpa using ht
  rw [←eq] <;> decide +kernel
end ClosedCusp.Aux195LightFunding
end

namespace ClosedCusp.Aux195LightFunding
open LegendreP2.Skeleton
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 195 196 := by
  intro n hn lo hi
  apply good pe n hn
  exact ⟨lo, by intro x hx; cases hx; exact hi⟩
#print axioms interval
end ClosedCusp.Aux195LightFunding
