import S8.MiddleRows.R211.B00
import S8.MiddleRows.R211.B14
import S8.MiddleRows.R211.B15
import S8.MiddleRows.R211.B16
import S8.MiddleRows.R211.B17
import S8.MiddleRows.R211.B18
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R211.Wheel01
section
section
namespace ClosedCusp.Aux211LightWAt1908t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window211To212Span6Stop780 Aux211WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(30,16117),(33,16131),(44,16147),(40,16167),(60,16185),(74,16208),(59,16241),(78,16274),(79,16307),(86,16347),(91,16389),(107,16430),(120,16481),(131,16536),(140,16593),(0,16657)]
private def C2020p0 := absTableU 4 31891 C2020p0q
private theorem C2020p0Bound : p463.wheel.CapTable C2020p0 := QuotientTable.certify_fast p463 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book463 31891 C2020p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered463 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(159,16733),(175,16809),(188,16891),(205,16979),(211,17074),(247,17177),(256,17284),(277,17412),(313,17537),(344,17684),(277,17842),(245,17971),(0,18090)]
private def C2020p1 := absTableU 4 33225 C2020p1q
private theorem C2020p1Bound : p463.wheel.CapTable C2020p1 := QuotientTable.certify_fast p463 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book463 33225 C2020p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered463 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++C2020p1)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1285227111776000000 252990000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p463.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound C2020p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(31,15085),(40,15102),(35,15119),(55,15140),(75,15159),(74,15191),(70,15226),(88,15259),(74,15302),(93,15344),(95,15385),(110,15430),(116,15481),(130,15538),(135,15597),(0,15663)]
private def C2022p0 := absTableU 4 29707 C2022p0q
private theorem C2022p0Bound : p463.wheel.CapTable C2022p0 := QuotientTable.certify_fast p463 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book463 29707 C2022p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered463 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(167,15734),(164,15809),(184,15894),(186,15978),(207,16066),(218,16168),(254,16269),(261,16383),(306,16511),(309,16639),(283,16794),(0,16930)]
private def C2022p1 := absTableU 4 31089 C2022p1q
private theorem C2022p1Bound : p463.wheel.CapTable C2022p1 := QuotientTable.certify_fast p463 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book463 31089 C2022p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered463 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++C2022p1)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1282677751199000000 252415000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p463.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound C2022p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(91,14049),(97,14073),(116,14096),(127,14121),(143,14151),(155,14185),(158,14223),(158,14262),(143,14304),(193,14338),(176,14379),(239,14424),(216,14474),(268,14536),(279,14590),(0,14658)]
private def C2024p0 := absTableU 2 55351 C2024p0q
private theorem C2024p0Bound : p463.wheel.CapTable C2024p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 55351 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(314,14731),(339,14809),(373,14885),(428,14974),(411,15068),(455,15170),(515,15279),(512,15399),(559,15527),(485,15655),(0,15771)]
private def C2024p1 := absTableU 2 58230 C2024p1q
private theorem C2024p1Bound : p463.wheel.CapTable C2024p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 58230 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++C2024p1)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1273826226573000000 251843000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p463.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound C2024p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(119,13151),(124,13180),(107,13211),(132,13243),(131,13271),(169,13304),(173,13338),(170,13382),(218,13427),(264,13474),(264,13530),(268,13597),(284,13664),(303,13734),(273,13805),(0,13877)]
private def C2026p0 := absTableU 2 51580 C2026p0q
private theorem C2026p0Bound : p463.wheel.CapTable C2026p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 51580 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(358,13955),(410,14035),(401,14129),(430,14224),(450,14330),(494,14437),(448,14553),(389,14655),(0,14744)]
private def C2026p1 := absTableU 2 54919 C2026p1q
private theorem C2026p1Bound : p463.wheel.CapTable C2026p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 54919 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++C2026p1)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1271143813968000000 251272000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p463.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound C2026p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(74,12309),(81,12327),(109,12347),(88,12368),(98,12397),(98,12421),(108,12442),(133,12472),(125,12501),(149,12536),(152,12567),(207,12600),(209,12647),(230,12694),(293,12753),(0,12814)]
private def C2028p0 := absTableU 2 48001 C2028p0q
private theorem C2028p0Bound : p463.wheel.CapTable C2028p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 48001 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(311,12887),(326,12958),(392,13034),(400,13126),(444,13229),(406,13331),(489,13434),(504,13543),(538,13667),(0,13797)]
private def C2028p1 := absTableU 2 50461 C2028p1q
private theorem C2028p1Bound : p463.wheel.CapTable C2028p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 50461 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++C2028p1)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1268451051381000000 250703000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p463.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound C2028p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(68,11521),(105,11537),(99,11555),(118,11582),(106,11609),(133,11637),(151,11666),(158,11703),(203,11743),(216,11785),(199,11838),(206,11888),(227,11945),(244,11997),(261,12055),(0,12121)]
private def C2030p0 := absTableU 2 44696 C2030p0q
private theorem C2030p0Bound : p463.wheel.CapTable C2030p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 44696 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(310,12189),(337,12263),(372,12346),(386,12432),(454,12531),(458,12630),(536,12741),(164,12863),(0,12900)]
private def C2030p1 := absTableU 2 47507 C2030p1q
private theorem C2030p1Bound : p463.wheel.CapTable C2030p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 47507 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++C2030p1)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1265609090241000000 250136000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p463.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound C2030p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(68,10779),(76,10799),(100,10817),(91,10839),(105,10862),(99,10890),(111,10918),(130,10943),(144,10973),(141,11006),(163,11043),(191,11079),(211,11124),(231,11173),(240,11229),(0,11288)]
private def C2032p0 := absTableU 2 41640 C2032p0q
private theorem C2032p0Bound : p463.wheel.CapTable C2032p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 41640 C2032p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(256,11351),(279,11412),(317,11480),(334,11552),(360,11633),(382,11720),(390,11813),(410,11905),(307,12011),(0,12081)]
private def C2032p1 := absTableU 2 43999 C2032p1q
private theorem C2032p1Bound : p463.wheel.CapTable C2032p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 43999 C2032p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := (C2032p0++C2032p1)
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1262295844985000000 249570000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p463.wheel.CapTable C2032 := (PhysicalCap.append C2032p0Bound C2032p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(63,10084),(85,10094),(54,10114),(101,10131),(97,10147),(110,10178),(118,10202),(84,10232),(145,10252),(126,10285),(130,10322),(154,10355),(171,10388),(185,10429),(204,10474),(0,10523)]
private def C2034p0 := absTableU 2 38746 C2034p0q
private theorem C2034p0Bound : p463.wheel.CapTable C2034p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 38746 C2034p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(245,10578),(237,10636),(258,10700),(304,10762),(290,10829),(338,10909),(353,10984),(403,11072),(403,11165),(142,11268),(0,11301)]
private def C2034p1 := absTableU 2 40812 C2034p1q
private theorem C2034p1Bound : p463.wheel.CapTable C2034p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 40812 C2034p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := (C2034p0++C2034p1)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1258748087061000000 249006000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p463.wheel.CapTable C2034 := (PhysicalCap.append C2034p0Bound C2034p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2034 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux211LightWAt1908t2302Part7
end
section
namespace ClosedCusp.Aux211LightWAt1908t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window211To212Span6Stop780 Aux211WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2036
private def C2036p0q : List (ℕ×ℕ) := [(57,9440),(69,9452),(59,9468),(62,9482),(76,9501),(63,9518),(78,9538),(81,9555),(95,9578),(126,9598),(129,9626),(138,9659),(164,9693),(162,9729),(179,9769),(0,9814)]
private def C2036p0 := absTableU 2 36092 C2036p0q
private theorem C2036p0Bound : p463.wheel.CapTable C2036p0 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 36092 C2036p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
private def C2036p1q : List (ℕ×ℕ) := [(198,9861),(227,9915),(220,9967),(251,10026),(315,10085),(313,10150),(338,10230),(330,10314),(327,10396),(393,10472),(0,10567)]
private def C2036p1 := absTableU 2 37848 C2036p1q
private theorem C2036p1Bound : p463.wheel.CapTable C2036p1 := QuotientTable.certify_fast p463 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book463 37848 C2036p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered463 (by decide +kernel)
def C2036 : List (ℕ×ℕ) := (C2036p0++C2036p1)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1256015189962000000 248444000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p463.wheel.CapTable C2036 := (PhysicalCap.append C2036p0Bound C2036p1Bound)
  exact RowWheel.cap_paid (domain:=p463.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
private def C2038p0q : List (ℕ×ℕ) := [(65,8841),(65,8855),(116,8872),(87,8893),(95,8919),(68,8947),(107,8970),(118,8988),(123,9019),(133,9050),(132,9083),(154,9117),(179,9153),(182,9194),(195,9239),(0,9288)]
private def C2038p0 := absTableU 2 33621 C2038p0q
private theorem C2038p0Bound : p113.wheel.CapTable C2038p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33621 C2038p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2038p1q : List (ℕ×ℕ) := [(219,9340),(250,9402),(241,9460),(286,9518),(308,9590),(356,9665),(351,9746),(243,9834),(0,9893)]
private def C2038p1 := absTableU 2 35693 C2038p1q
private theorem C2038p1Bound : p113.wheel.CapTable C2038p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35693 C2038p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2038 : List (ℕ×ℕ) := (C2038p0++C2038p1)
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1253691354040000000 247883000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p113.wheel.CapTable C2038 := (PhysicalCap.append C2038p0Bound C2038p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
private def C2040p0q : List (ℕ×ℕ) := [(84,8273),(89,8297),(112,8321),(88,8345),(102,8369),(116,8393),(123,8427),(151,8458),(156,8491),(151,8531),(145,8572),(189,8611),(216,8651),(229,8702),(246,8759),(0,8819)]
private def C2040p0 := absTableU 2 31350 C2040p0q
private theorem C2040p0Bound : p113.wheel.CapTable C2040p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31350 C2040p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2040p1q : List (ℕ×ℕ) := [(245,8885),(264,8952),(310,9016),(326,9087),(364,9169),(0,9256)]
private def C2040p1 := absTableU 2 33820 C2040p1q
private theorem C2040p1Bound : p113.wheel.CapTable C2040p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33820 C2040p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2040 : List (ℕ×ℕ) := (C2040p0++C2040p1)
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1250310992852000000 247324000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p113.wheel.CapTable C2040 := (PhysicalCap.append C2040p0Bound C2040p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
private def C2042p0q : List (ℕ×ℕ) := [(43,7738),(80,7754),(53,7769),(38,7789),(51,7797),(77,7807),(94,7829),(95,7849),(92,7873),(104,7897),(143,7924),(140,7953),(153,7991),(177,8029),(168,8070),(0,8117)]
private def C2042p0 := absTableU 2 29173 C2042p0q
private theorem C2042p0Bound : p113.wheel.CapTable C2042p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29173 C2042p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2042p1q : List (ℕ×ℕ) := [(252,8160),(233,8212),(247,8277),(266,8340),(284,8407),(275,8477),(239,8551),(207,8613),(0,8659)]
private def C2042p1 := absTableU 2 30883 C2042p1q
private theorem C2042p1Bound : p113.wheel.CapTable C2042p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30883 C2042p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2042 : List (ℕ×ℕ) := (C2042p0++C2042p1)
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1246232041632000000 246767000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p113.wheel.CapTable C2042 := (PhysicalCap.append C2042p0Bound C2042p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl .leaf job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(57,7249),(32,7260),(9,7270),(53,7276),(18,7283),(6,7287),(37,7291),(23,7300),(12,7304),(16,7307),(13,7311),(9,7317),(22,7320),(6,7326),(25,7329),(7,7332),(11,7335),(19,7339),(3,7346),(14,7348),(1,7353),(2,7354),(7,7355),(4,7357),(39,7360),(6,7364),(0,7365),(19,7366),(6,7367),(22,7370),(6,7374),(18,7375),(5,7379),(7,7381),(13,7384),(12,7388),(1,7392),(9,7393),(9,7394),(21,7400),(0,7403),(10,7404),(0,7407),(12,7408),(37,7409),(1,7416),(1,7418),(9,7419),(3,7423),(1,7425),(16,7426),(1,7430),(20,7431),(4,7434),(1,7436),(34,7437),(1,7440),(8,7441),(18,7443),(4,7446),(4,7447),(12,7449),(9,7452),(17,7454),(18,7458),(11,7464),(3,7467),(17,7468),(12,7471),(2,7475),(2,7477),(4,7478),(2,7480),(0,7481),(35,7483),(7,7488),(8,7490),(15,7493),(2,7496),(19,7497),(5,7499),(2,7500),(3,7501),(13,7502),(2,7509),(2,7510),(14,7511),(20,7517),(6,7519),(7,7522),(3,7523),(1,7524),(5,7525),(6,7527),(1,7529),(3,7530),(9,7531),(6,7534),(29,7535),(5,7543),(0,7544),(8,7545),(10,7546),(3,7548),(2,7549),(5,7550),(13,7551),(5,7554),(22,7556),(3,7561),(2,7562),(4,7563),(4,7565),(6,7567),(6,7569),(2,7570),(7,7571),(12,7573),(5,7577),(8,7578),(3,7580),(1,7582),(7,7584),(6,7585),(3,7588),(23,7590),(2,7594),(1,7595),(0,7596),(1,7597),(3,7598),(2,7600),(4,7602),(11,7603),(2,7605),(12,7606),(9,7608),(7,7609),(19,7612),(11,7617),(11,7618),(5,7619),(3,7622),(10,7623),(1,7627),(10,7628),(2,7631),(2,7632),(9,7633),(1,7637),(2,7639),(1,7640),(3,7641),(10,7643),(20,7645),(17,7648),(12,7652),(1,7654),(6,7655),(3,7658),(1,7659),(2,7660),(3,7661),(30,7662),(18,7664),(1,7667),(2,7669),(11,7670),(6,7673),(19,7675),(11,7680),(12,7684),(1,7687),(0,7688),(13,7689),(2,7693),(22,7694),(12,7698),(2,7700),(8,7701),(17,7705),(13,7708),(30,7713),(13,7721),(7,7722),(14,7723),(1,7727),(8,7728),(2,7730),(2,7731),(35,7733),(2,7737),(10,7738),(6,7743),(2,7745),(5,7746),(9,7748),(13,7751),(0,7756),(7,7757),(68,7760),(2,7769),(6,7771),(5,7773),(1,7778),(0,7779),(4,7780),(3,7781),(16,7783),(46,7786),(0,7797),(12,7798),(23,7800),(13,7804),(0,7807),(7,7808),(12,7811),(0,7816),(10,7818),(7,7823),(11,7824),(9,7825),(1,7827),(63,7828),(4,7840),(7,7841),(25,7842),(6,7849),(25,7851),(10,7855),(15,7857),(18,7863),(10,7868),(11,7871),(24,7875),(26,7880),(10,7886),(4,7889),(0,7891),(41,7892),(22,7903),(11,7908),(1,7912),(31,7912),(37,7921),(21,7928),(14,7933),(14,7935),(59,7938),(1,7950),(2,7952),(23,7954),(33,7961),(36,7968),(21,7979),(16,7985),(45,7991),(9,8000),(11,8005),(11,8010),(71,8014),(82,8030),(12,8049),(5,8054),(89,8056),(96,8071),(0,8100)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(57,7249),(32,7260),(9,7270),(53,7276),(18,7283),(6,7287),(37,7291),(23,7300),(12,7304),(16,7307),(13,7311),(9,7317),(22,7320),(6,7326),(25,7329),(7,7332)]
private def wheel2044At0Caps := absTableU 2 27153 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27153 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(11,7335),(19,7339),(3,7346),(14,7348),(1,7353),(2,7354),(7,7355),(4,7357),(39,7360),(6,7364),(0,7365),(19,7366),(6,7367),(22,7370),(6,7374),(18,7375)]
private def wheel2044At16Caps := absTableU 2 27514 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27514 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(5,7379),(7,7381),(13,7384),(12,7388),(1,7392),(9,7393),(9,7394),(21,7400),(0,7403),(10,7404),(0,7407),(12,7408),(37,7409),(1,7416),(1,7418),(9,7419)]
private def wheel2044At32Caps := absTableU 2 27707 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27707 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(3,7423),(1,7425),(16,7426),(1,7430),(20,7431),(4,7434),(1,7436),(34,7437),(1,7440),(8,7441),(18,7443),(4,7446),(4,7447),(12,7449),(9,7452),(17,7454)]
private def wheel2044At48Caps := absTableU 2 27870 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27870 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(18,7458),(11,7464),(3,7467),(17,7468),(12,7471),(2,7475),(2,7477),(4,7478),(2,7480),(0,7481),(35,7483),(7,7488),(8,7490),(15,7493),(2,7496),(19,7497)]
private def wheel2044At64Caps := absTableU 2 28039 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28039 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(5,7499),(2,7500),(3,7501),(13,7502),(2,7509),(2,7510),(14,7511),(20,7517),(6,7519),(7,7522),(3,7523),(1,7524),(5,7525),(6,7527),(1,7529),(3,7530)]
private def wheel2044At80Caps := absTableU 2 28212 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28212 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(9,7531),(6,7534),(29,7535),(5,7543),(0,7544),(8,7545),(10,7546),(3,7548),(2,7549),(5,7550),(13,7551),(5,7554),(22,7556),(3,7561),(2,7562),(4,7563)]
private def wheel2044At96Caps := absTableU 2 28321 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28321 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(4,7565),(6,7567),(6,7569),(2,7570),(7,7571),(12,7573),(5,7577),(8,7578),(3,7580),(1,7582),(7,7584),(6,7585),(3,7588),(23,7590),(2,7594),(1,7595)]
private def wheel2044At112Caps := absTableU 2 28463 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28463 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(0,7596),(1,7597),(3,7598),(2,7600),(4,7602),(11,7603),(2,7605),(12,7606),(9,7608),(7,7609),(19,7612),(11,7617),(11,7618),(5,7619),(3,7622),(10,7623)]
private def wheel2044At128Caps := absTableU 2 28575 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28575 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(1,7627),(10,7628),(2,7631),(2,7632),(9,7633),(1,7637),(2,7639),(1,7640),(3,7641),(10,7643),(20,7645),(17,7648),(12,7652),(1,7654),(6,7655),(3,7658)]
private def wheel2044At144Caps := absTableU 2 28701 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28701 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(1,7659),(2,7660),(3,7661),(30,7662),(18,7664),(1,7667),(2,7669),(11,7670),(6,7673),(19,7675),(11,7680),(12,7684),(1,7687),(0,7688),(13,7689),(2,7693)]
private def wheel2044At160Caps := absTableU 2 28817 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28817 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(22,7694),(12,7698),(2,7700),(8,7701),(17,7705),(13,7708),(30,7713),(13,7721),(7,7722),(14,7723),(1,7727),(8,7728),(2,7730),(2,7731),(35,7733),(2,7737)]
private def wheel2044At176Caps := absTableU 2 28965 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28965 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(10,7738),(6,7743),(2,7745),(5,7746),(9,7748),(13,7751),(0,7756),(7,7757),(68,7760),(2,7769),(6,7771),(5,7773),(1,7778),(0,7779),(4,7780),(3,7781)]
private def wheel2044At192Caps := absTableU 2 29169 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29169 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(16,7783),(46,7786),(0,7797),(12,7798),(23,7800),(13,7804),(0,7807),(7,7808),(12,7811),(0,7816),(10,7818),(7,7823),(11,7824),(9,7825),(1,7827),(63,7828)]
private def wheel2044At208Caps := absTableU 2 29326 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29326 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(4,7840),(7,7841),(25,7842),(6,7849),(25,7851),(10,7855),(15,7857),(18,7863),(10,7868),(11,7871),(24,7875),(26,7880),(10,7886),(4,7889),(0,7891),(41,7892)]
private def wheel2044At224Caps := absTableU 2 29572 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29572 wheel2044At224Qs (by decide +kernel)
private def wheel2044At240Qs : List (ℕ×ℕ) := [(22,7903),(11,7908),(1,7912),(31,7912),(37,7921),(21,7928),(14,7933),(14,7935),(59,7938),(1,7950),(2,7952),(23,7954),(33,7961),(36,7968),(21,7979),(16,7985)]
private def wheel2044At240Caps := absTableU 2 29824 wheel2044At240Qs
private theorem wheel2044At240 : p109.wheel.CapTable wheel2044At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29824 wheel2044At240Qs (by decide +kernel)
private def wheel2044At256Qs : List (ℕ×ℕ) := [(45,7991),(9,8000),(11,8005),(11,8010),(71,8014),(82,8030),(12,8049),(5,8054),(89,8056),(96,8071),(0,8100)]
private def wheel2044At256Caps := absTableU 2 30182 wheel2044At256Qs
private theorem wheel2044At256 : p109.wheel.CapTable wheel2044At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30182 wheel2044At256Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps,wheel2044At224Caps,wheel2044At240Caps,wheel2044At256Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2044At256 item hit
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1238180319797000000 246212000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(55,6791),(1,6809),(48,6810),(5,6822),(18,6824),(19,6830),(9,6835),(1,6839),(22,6840),(7,6847),(7,6849),(6,6852),(22,6855),(7,6857),(11,6859),(47,6862),(1,6867),(6,6868),(35,6869),(23,6877),(1,6882),(10,6883),(17,6885),(4,6888),(29,6890),(2,6900),(17,6902),(3,6906),(20,6907),(2,6916),(20,6918),(11,6920),(35,6921),(4,6927),(14,6928),(2,6931),(9,6932),(5,6936),(4,6938),(14,6939),(12,6943),(26,6946),(11,6951),(6,6954),(0,6958),(8,6959),(9,6960),(1,6963),(18,6964),(17,6966),(11,6972),(38,6974),(14,6979),(1,6982),(5,6983),(6,6985),(1,6988),(13,6989),(4,6992),(1,6993),(56,6994),(3,7004),(7,7005),(10,7009),(7,7011),(6,7015),(7,7019),(4,7020),(15,7021),(8,7025),(8,7027),(1,7028),(2,7030),(32,7031),(8,7040),(3,7041),(1,7044),(2,7045),(9,7046),(10,7048),(8,7050),(5,7053),(8,7055),(3,7056),(4,7058),(9,7059),(11,7063),(15,7065),(1,7070),(1,7071),(10,7072),(6,7074),(0,7076),(1,7077),(14,7078),(32,7081),(14,7085),(6,7088),(2,7090),(13,7091),(26,7096),(0,7098),(10,7099),(5,7103),(15,7105),(1,7109),(5,7110),(15,7112),(7,7116),(8,7117),(18,7120),(14,7124),(1,7126),(5,7127),(2,7129),(3,7131),(3,7133),(36,7135),(6,7141),(0,7143),(4,7144),(5,7146),(4,7149),(1,7151),(16,7152),(2,7155),(2,7156),(11,7158),(1,7160),(5,7161),(6,7164),(10,7165),(0,7168),(20,7169),(14,7174),(7,7178),(8,7179),(5,7181),(0,7183),(16,7184),(11,7189),(2,7190),(23,7191),(9,7197),(29,7201),(2,7203),(5,7205),(4,7207),(8,7209),(6,7215),(23,7216),(10,7218),(20,7222),(9,7229),(4,7232),(6,7233),(3,7234),(11,7237),(27,7241),(27,7248),(14,7252),(16,7254),(0,7256),(11,7257),(8,7260),(8,7262),(17,7265),(1,7271),(4,7272),(23,7276),(4,7277),(20,7279),(22,7282),(6,7287),(28,7291),(0,7296),(1,7297),(2,7298),(2,7300),(36,7300),(22,7307),(2,7313),(7,7314),(7,7318),(3,7322),(10,7324),(6,7324),(39,7326),(12,7334),(2,7339),(7,7340),(3,7342),(8,7344),(5,7348),(25,7349),(40,7359),(4,7364),(33,7365),(18,7372),(18,7374),(6,7376),(1,7379),(5,7380),(2,7382),(4,7382),(17,7385),(60,7390),(57,7406),(1,7419),(7,7420),(18,7423),(0,7429),(24,7429),(7,7433),(53,7437),(67,7445),(10,7461),(8,7463),(4,7465),(37,7467),(7,7477),(36,7480),(87,7488),(0,7510),(12,7510),(74,7515),(88,7533),(38,7553),(49,7563),(0,7578)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(55,6791),(1,6809),(48,6810),(5,6822),(18,6824),(19,6830),(9,6835),(1,6839),(22,6840),(7,6847),(7,6849),(6,6852),(22,6855),(7,6857),(11,6859),(47,6862)]
private def wheel2046At0Caps := absTableU 2 25313 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25313 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(1,6867),(6,6868),(35,6869),(23,6877),(1,6882),(10,6883),(17,6885),(4,6888),(29,6890),(2,6900),(17,6902),(3,6906),(20,6907),(2,6916),(20,6918),(11,6920)]
private def wheel2046At16Caps := absTableU 2 25614 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25614 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(35,6921),(4,6927),(14,6928),(2,6931),(9,6932),(5,6936),(4,6938),(14,6939),(12,6943),(26,6946),(11,6951),(6,6954),(0,6958),(8,6959),(9,6960),(1,6963)]
private def wheel2046At32Caps := absTableU 2 25831 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25831 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(18,6964),(17,6966),(11,6972),(38,6974),(14,6979),(1,6982),(5,6983),(6,6985),(1,6988),(13,6989),(4,6992),(1,6993),(56,6994),(3,7004),(7,7005),(10,7009)]
private def wheel2046At48Caps := absTableU 2 26007 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26007 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(7,7011),(6,7015),(7,7019),(4,7020),(15,7021),(8,7025),(8,7027),(1,7028),(2,7030),(32,7031),(8,7040),(3,7041),(1,7044),(2,7045),(9,7046),(10,7048)]
private def wheel2046At64Caps := absTableU 2 26228 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26228 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(8,7050),(5,7053),(8,7055),(3,7056),(4,7058),(9,7059),(11,7063),(15,7065),(1,7070),(1,7071),(10,7072),(6,7074),(0,7076),(1,7077),(14,7078),(32,7081)]
private def wheel2046At80Caps := absTableU 2 26367 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26367 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(14,7085),(6,7088),(2,7090),(13,7091),(26,7096),(0,7098),(10,7099),(5,7103),(15,7105),(1,7109),(5,7110),(15,7112),(7,7116),(8,7117),(18,7120),(14,7124)]
private def wheel2046At96Caps := absTableU 2 26511 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26511 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(1,7126),(5,7127),(2,7129),(3,7131),(3,7133),(36,7135),(6,7141),(0,7143),(4,7144),(5,7146),(4,7149),(1,7151),(16,7152),(2,7155),(2,7156),(11,7158)]
private def wheel2046At112Caps := absTableU 2 26686 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26686 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(1,7160),(5,7161),(6,7164),(10,7165),(0,7168),(20,7169),(14,7174),(7,7178),(8,7179),(5,7181),(0,7183),(16,7184),(11,7189),(2,7190),(23,7191),(9,7197)]
private def wheel2046At128Caps := absTableU 2 26803 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26803 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(29,7201),(2,7203),(5,7205),(4,7207),(8,7209),(6,7215),(23,7216),(10,7218),(20,7222),(9,7229),(4,7232),(6,7233),(3,7234),(11,7237),(27,7241),(27,7248)]
private def wheel2046At144Caps := absTableU 2 26956 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26956 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(14,7252),(16,7254),(0,7256),(11,7257),(8,7260),(8,7262),(17,7265),(1,7271),(4,7272),(23,7276),(4,7277),(20,7279),(22,7282),(6,7287),(28,7291),(0,7296)]
private def wheel2046At160Caps := absTableU 2 27166 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27166 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(1,7297),(2,7298),(2,7300),(36,7300),(22,7307),(2,7313),(7,7314),(7,7318),(3,7322),(10,7324),(6,7324),(39,7326),(12,7334),(2,7339),(7,7340),(3,7342)]
private def wheel2046At176Caps := absTableU 2 27364 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27364 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(8,7344),(5,7348),(25,7349),(40,7359),(4,7364),(33,7365),(18,7372),(18,7374),(6,7376),(1,7379),(5,7380),(2,7382),(4,7382),(17,7385),(60,7390),(57,7406)]
private def wheel2046At192Caps := absTableU 2 27541 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27541 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(1,7419),(7,7420),(18,7423),(0,7429),(24,7429),(7,7433),(53,7437),(67,7445),(10,7461),(8,7463),(4,7465),(37,7467),(7,7477),(36,7480),(87,7488),(0,7510)]
private def wheel2046At208Caps := absTableU 2 27860 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27860 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(12,7510),(74,7515),(88,7533),(38,7553),(49,7563),(0,7578)]
private def wheel2046At224Caps := absTableU 2 28242 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28242 wheel2046At224Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2046At0 item hit
  · exact wheel2046At16 item hit
  · exact wheel2046At32 item hit
  · exact wheel2046At48 item hit
  · exact wheel2046At64 item hit
  · exact wheel2046At80 item hit
  · exact wheel2046At96 item hit
  · exact wheel2046At112 item hit
  · exact wheel2046At128 item hit
  · exact wheel2046At144 item hit
  · exact wheel2046At160 item hit
  · exact wheel2046At176 item hit
  · exact wheel2046At192 item hit
  · exact wheel2046At208 item hit
  · exact wheel2046At224 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1235955407107000000 245658000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(49,6353),(20,6371),(54,6374),(13,6386),(3,6389),(49,6393),(0,6406),(2,6407),(21,6408),(39,6413),(9,6421),(5,6423),(25,6425),(20,6433),(24,6438),(3,6441),(7,6443),(40,6445),(6,6455),(7,6456),(8,6459),(0,6460),(10,6461),(9,6465),(23,6469),(2,6477),(3,6478),(27,6479),(13,6481),(12,6484),(6,6488),(1,6490),(2,6492),(15,6493),(1,6495),(14,6497),(15,6503),(7,6506),(6,6508),(10,6511),(2,6513),(14,6515),(4,6519),(3,6520),(10,6521),(0,6522),(6,6523),(8,6525),(14,6529),(9,6533),(2,6535),(7,6536),(1,6537),(21,6538),(1,6541),(3,6542),(6,6544),(1,6546),(5,6547),(4,6549),(0,6551),(11,6552),(25,6553),(0,6558),(7,6559),(9,6561),(8,6563),(11,6564),(1,6565),(2,6566),(9,6567),(4,6569),(5,6570),(4,6572),(19,6573),(13,6578),(0,6581),(2,6582),(1,6583),(6,6584),(4,6587),(9,6588),(1,6591),(11,6592),(2,6594),(0,6595),(10,6596),(0,6598),(13,6599),(8,6603),(2,6606),(0,6607),(7,6608),(4,6611),(1,6613),(25,6614),(2,6616),(3,6617),(19,6618),(2,6622),(3,6623),(2,6624),(5,6625),(3,6626),(1,6627),(5,6628),(2,6629),(13,6631),(8,6635),(3,6638),(4,6639),(4,6640),(0,6641),(0,6642),(11,6643),(1,6644),(11,6645),(11,6647),(5,6649),(3,6651),(7,6652),(8,6654),(0,6656),(1,6657),(1,6658),(25,6659),(8,6664),(4,6665),(6,6666),(1,6668),(7,6669),(14,6672),(12,6674),(29,6678),(11,6681),(0,6683),(14,6684),(8,6687),(1,6691),(0,6692),(19,6693),(12,6699),(9,6701),(3,6703),(5,6704),(16,6707),(24,6711),(0,6715),(1,6717),(5,6718),(5,6720),(0,6724),(33,6725),(10,6729),(3,6733),(18,6735),(7,6737),(6,6740),(8,6741),(11,6744),(12,6748),(10,6753),(3,6756),(4,6758),(11,6761),(8,6764),(10,6768),(1,6771),(23,6772),(7,6776),(0,6778),(1,6779),(6,6780),(17,6782),(1,6785),(5,6786),(20,6788),(5,6792),(7,6794),(6,6797),(0,6798),(7,6799),(11,6802),(4,6806),(6,6807),(2,6808),(2,6810),(10,6811),(10,6814),(0,6816),(1,6817),(7,6818),(2,6819),(6,6819),(10,6821),(9,6825),(11,6828),(4,6831),(2,6832),(8,6834),(2,6836),(6,6837),(8,6840),(3,6841),(2,6843),(4,6844),(1,6846),(7,6847),(2,6849),(4,6850),(22,6852),(17,6856),(6,6860),(1,6861),(25,6862),(31,6865),(11,6870),(5,6873),(2,6874),(5,6875),(26,6875),(4,6881),(14,6882),(12,6886),(13,6887),(15,6892),(6,6895),(0,6899),(29,6900),(2,6909),(2,6910),(5,6912),(14,6915),(60,6920),(4,6927),(0,6928),(12,6929),(3,6931),(23,6932),(50,6940),(1,6950),(17,6952),(45,6958),(2,6968),(8,6969),(0,6971),(3,6972),(6,6973),(0,6973),(73,6974),(5,6990),(74,6990),(16,7006),(0,7011),(2,7012),(60,7013),(1,7031),(79,7031),(17,7053),(52,7057),(10,7073),(82,7076),(0,7094)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(49,6353),(20,6371),(54,6374),(13,6386),(3,6389),(49,6393),(0,6406),(2,6407),(21,6408),(39,6413),(9,6421),(5,6423),(25,6425),(20,6433),(24,6438),(3,6441)]
private def wheel2048At0Caps := absTableU 2 23590 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23590 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(7,6443),(40,6445),(6,6455),(7,6456),(8,6459),(0,6460),(10,6461),(9,6465),(23,6469),(2,6477),(3,6478),(27,6479),(13,6481),(12,6484),(6,6488),(1,6490)]
private def wheel2048At16Caps := absTableU 2 23942 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23942 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(2,6492),(15,6493),(1,6495),(14,6497),(15,6503),(7,6506),(6,6508),(10,6511),(2,6513),(14,6515),(4,6519),(3,6520),(10,6521),(0,6522),(6,6523),(8,6525)]
private def wheel2048At32Caps := absTableU 2 24132 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24132 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(14,6529),(9,6533),(2,6535),(7,6536),(1,6537),(21,6538),(1,6541),(3,6542),(6,6544),(1,6546),(5,6547),(4,6549),(0,6551),(11,6552),(25,6553),(0,6558)]
private def wheel2048At48Caps := absTableU 2 24265 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24265 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(7,6559),(9,6561),(8,6563),(11,6564),(1,6565),(2,6566),(9,6567),(4,6569),(5,6570),(4,6572),(19,6573),(13,6578),(0,6581),(2,6582),(1,6583),(6,6584)]
private def wheel2048At64Caps := absTableU 2 24391 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24391 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(4,6587),(9,6588),(1,6591),(11,6592),(2,6594),(0,6595),(10,6596),(0,6598),(13,6599),(8,6603),(2,6606),(0,6607),(7,6608),(4,6611),(1,6613),(25,6614)]
private def wheel2048At80Caps := absTableU 2 24508 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24508 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(2,6616),(3,6617),(19,6618),(2,6622),(3,6623),(2,6624),(5,6625),(3,6626),(1,6627),(5,6628),(2,6629),(13,6631),(8,6635),(3,6638),(4,6639),(4,6640)]
private def wheel2048At96Caps := absTableU 2 24621 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24621 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(0,6641),(0,6642),(11,6643),(1,6644),(11,6645),(11,6647),(5,6649),(3,6651),(7,6652),(8,6654),(0,6656),(1,6657),(1,6658),(25,6659),(8,6664),(4,6665)]
private def wheel2048At112Caps := absTableU 2 24716 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24716 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(6,6666),(1,6668),(7,6669),(14,6672),(12,6674),(29,6678),(11,6681),(0,6683),(14,6684),(8,6687),(1,6691),(0,6692),(19,6693),(12,6699),(9,6701),(3,6703)]
private def wheel2048At128Caps := absTableU 2 24828 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24828 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(5,6704),(16,6707),(24,6711),(0,6715),(1,6717),(5,6718),(5,6720),(0,6724),(33,6725),(10,6729),(3,6733),(18,6735),(7,6737),(6,6740),(8,6741),(11,6744)]
private def wheel2048At144Caps := absTableU 2 24990 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24990 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(12,6748),(10,6753),(3,6756),(4,6758),(11,6761),(8,6764),(10,6768),(1,6771),(23,6772),(7,6776),(0,6778),(1,6779),(6,6780),(17,6782),(1,6785),(5,6786)]
private def wheel2048At160Caps := absTableU 2 25158 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25158 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(20,6788),(5,6792),(7,6794),(6,6797),(0,6798),(7,6799),(11,6802),(4,6806),(6,6807),(2,6808),(2,6810),(10,6811),(10,6814),(0,6816),(1,6817),(7,6818)]
private def wheel2048At176Caps := absTableU 2 25293 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25293 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(2,6819),(6,6819),(10,6821),(9,6825),(11,6828),(4,6831),(2,6832),(8,6834),(2,6836),(6,6837),(8,6840),(3,6841),(2,6843),(4,6844),(1,6846),(7,6847)]
private def wheel2048At192Caps := absTableU 2 25407 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25407 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(2,6849),(4,6850),(22,6852),(17,6856),(6,6860),(1,6861),(25,6862),(31,6865),(11,6870),(5,6873),(2,6874),(5,6875),(26,6875),(4,6881),(14,6882),(12,6886)]
private def wheel2048At208Caps := absTableU 2 25508 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25508 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(13,6887),(15,6892),(6,6895),(0,6899),(29,6900),(2,6909),(2,6910),(5,6912),(14,6915),(60,6920),(4,6927),(0,6928),(12,6929),(3,6931),(23,6932),(50,6940)]
private def wheel2048At224Caps := absTableU 2 25711 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25711 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(1,6950),(17,6952),(45,6958),(2,6968),(8,6969),(0,6971),(3,6972),(6,6973),(0,6973),(73,6974),(5,6990),(74,6990),(16,7006),(0,7011),(2,7012),(60,7013)]
private def wheel2048At240Caps := absTableU 2 25965 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25965 wheel2048At240Qs (by decide +kernel)
private def wheel2048At256Qs : List (ℕ×ℕ) := [(1,7031),(79,7031),(17,7053),(52,7057),(10,7073),(82,7076),(0,7094)]
private def wheel2048At256Caps := absTableU 2 26293 wheel2048At256Qs
private theorem wheel2048At256 : p109.wheel.CapTable wheel2048At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26293 wheel2048At256Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps,wheel2048At224Caps,wheel2048At240Caps,wheel2048At256Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2048At0 item hit
  · exact wheel2048At16 item hit
  · exact wheel2048At32 item hit
  · exact wheel2048At48 item hit
  · exact wheel2048At64 item hit
  · exact wheel2048At80 item hit
  · exact wheel2048At96 item hit
  · exact wheel2048At112 item hit
  · exact wheel2048At128 item hit
  · exact wheel2048At144 item hit
  · exact wheel2048At160 item hit
  · exact wheel2048At176 item hit
  · exact wheel2048At192 item hit
  · exact wheel2048At208 item hit
  · exact wheel2048At224 item hit
  · exact wheel2048At240 item hit
  · exact wheel2048At256 item hit
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1231948777264000000 245106000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(56,5948),(12,5964),(41,5969),(6,5981),(44,5982),(32,5988),(6,5995),(2,5998),(42,5999),(1,6013),(23,6014),(13,6018),(27,6023),(7,6030),(17,6031),(14,6036),(3,6038),(16,6040),(2,6046),(51,6048),(3,6061),(1,6062),(2,6064),(34,6065),(30,6070),(3,6077),(7,6079),(2,6081),(6,6082),(6,6085),(9,6088),(7,6094),(14,6096),(0,6097),(1,6098),(41,6099),(0,6104),(8,6105),(23,6108),(8,6115),(14,6116),(2,6121),(1,6123),(17,6124),(0,6127),(0,6128),(9,6129),(0,6131),(25,6132),(0,6135),(4,6136),(4,6137),(4,6139),(1,6140),(0,6141),(11,6142),(4,6145),(1,6147),(1,6149),(16,6150),(8,6151),(1,6153),(7,6154),(2,6155),(5,6156),(2,6161),(9,6163),(3,6165),(14,6167),(8,6168),(6,6170),(4,6171),(6,6173),(1,6176),(2,6177),(2,6178),(27,6179),(1,6182),(0,6183),(1,6184),(5,6185),(3,6186),(4,6187),(5,6188),(0,6190),(1,6191),(5,6193),(9,6194),(20,6197),(5,6200),(4,6201),(11,6203),(0,6207),(6,6209),(0,6210),(26,6211),(2,6214),(6,6215),(4,6217),(2,6218),(3,6219),(3,6220),(18,6222),(6,6227),(4,6229),(6,6230),(4,6231),(18,6233),(3,6236),(1,6239),(2,6240),(1,6241),(14,6242),(2,6246),(1,6247),(12,6248),(1,6252),(19,6253),(1,6254),(7,6256),(10,6258),(1,6260),(2,6261),(38,6262),(0,6266),(13,6267),(12,6270),(4,6273),(1,6275),(3,6276),(0,6277),(1,6278),(18,6279),(6,6283),(28,6284),(2,6290),(2,6291),(2,6292),(13,6294),(3,6298),(15,6300),(34,6304),(1,6313),(5,6314),(0,6316),(32,6317),(19,6319),(15,6323),(11,6329),(2,6331),(4,6332),(0,6333),(5,6334),(22,6335),(47,6342),(3,6353),(5,6353),(8,6355),(4,6357),(5,6359),(2,6363),(9,6364),(3,6368),(6,6370),(18,6371),(1,6374),(12,6374),(26,6377),(3,6382),(2,6384),(12,6385),(8,6387),(2,6389),(14,6392),(30,6397),(4,6404),(17,6406),(0,6411),(2,6412),(6,6413),(3,6414),(21,6416),(10,6417),(9,6421),(5,6423),(13,6425),(9,6427),(20,6432),(38,6437),(3,6445),(6,6446),(9,6447),(10,6449),(3,6451),(1,6453),(12,6454),(14,6458),(11,6461),(2,6466),(6,6466),(64,6470),(6,6482),(19,6484),(1,6490),(20,6492),(4,6497),(6,6499),(12,6502),(16,6506),(52,6510),(4,6522),(11,6524),(5,6529),(8,6532),(47,6533),(62,6543),(11,6559),(28,6562),(12,6566),(33,6569),(72,6578),(2,6598),(23,6600),(51,6607),(75,6620),(0,6640)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(56,5948),(12,5964),(41,5969),(6,5981),(44,5982),(32,5988),(6,5995),(2,5998),(42,5999),(1,6013),(23,6014),(13,6018),(27,6023),(7,6030),(17,6031),(14,6036)]
private def wheel2050At0Caps := absTableU 2 21973 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21973 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(3,6038),(16,6040),(2,6046),(51,6048),(3,6061),(1,6062),(2,6064),(34,6065),(30,6070),(3,6077),(7,6079),(2,6081),(6,6082),(6,6085),(9,6088),(7,6094)]
private def wheel2050At16Caps := absTableU 2 22332 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22332 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(14,6096),(0,6097),(1,6098),(41,6099),(0,6104),(8,6105),(23,6108),(8,6115),(14,6116),(2,6121),(1,6123),(17,6124),(0,6127),(0,6128),(9,6129),(0,6131)]
private def wheel2050At32Caps := absTableU 2 22530 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22530 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(25,6132),(0,6135),(4,6136),(4,6137),(4,6139),(1,6140),(0,6141),(11,6142),(4,6145),(1,6147),(1,6149),(16,6150),(8,6151),(1,6153),(7,6154),(2,6155)]
private def wheel2050At48Caps := absTableU 2 22684 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22684 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(5,6156),(2,6161),(9,6163),(3,6165),(14,6167),(8,6168),(6,6170),(4,6171),(6,6173),(1,6176),(2,6177),(2,6178),(27,6179),(1,6182),(0,6183),(1,6184)]
private def wheel2050At64Caps := absTableU 2 22789 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22789 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(5,6185),(3,6186),(4,6187),(5,6188),(0,6190),(1,6191),(5,6193),(9,6194),(20,6197),(5,6200),(4,6201),(11,6203),(0,6207),(6,6209),(0,6210),(26,6211)]
private def wheel2050At80Caps := absTableU 2 22896 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22896 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(2,6214),(6,6215),(4,6217),(2,6218),(3,6219),(3,6220),(18,6222),(6,6227),(4,6229),(6,6230),(4,6231),(18,6233),(3,6236),(1,6239),(2,6240),(1,6241)]
private def wheel2050At96Caps := absTableU 2 23016 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23016 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(14,6242),(2,6246),(1,6247),(12,6248),(1,6252),(19,6253),(1,6254),(7,6256),(10,6258),(1,6260),(2,6261),(38,6262),(0,6266),(13,6267),(12,6270),(4,6273)]
private def wheel2050At112Caps := absTableU 2 23115 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23115 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(1,6275),(3,6276),(0,6277),(1,6278),(18,6279),(6,6283),(28,6284),(2,6290),(2,6291),(2,6292),(13,6294),(3,6298),(15,6300),(34,6304),(1,6313),(5,6314)]
private def wheel2050At128Caps := absTableU 2 23268 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23268 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(0,6316),(32,6317),(19,6319),(15,6323),(11,6329),(2,6331),(4,6332),(0,6333),(5,6334),(22,6335),(47,6342),(3,6353),(5,6353),(8,6355),(4,6357),(5,6359)]
private def wheel2050At144Caps := absTableU 2 23418 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23418 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(2,6363),(9,6364),(3,6368),(6,6370),(18,6371),(1,6374),(12,6374),(26,6377),(3,6382),(2,6384),(12,6385),(8,6387),(2,6389),(14,6392),(30,6397),(4,6404)]
private def wheel2050At160Caps := absTableU 2 23616 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23616 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(17,6406),(0,6411),(2,6412),(6,6413),(3,6414),(21,6416),(10,6417),(9,6421),(5,6423),(13,6425),(9,6427),(20,6432),(38,6437),(3,6445),(6,6446),(9,6447)]
private def wheel2050At176Caps := absTableU 2 23784 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23784 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(10,6449),(3,6451),(1,6453),(12,6454),(14,6458),(11,6461),(2,6466),(6,6466),(64,6470),(6,6482),(19,6484),(1,6490),(20,6492),(4,6497),(6,6499),(12,6502)]
private def wheel2050At192Caps := absTableU 2 23971 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23971 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(16,6506),(52,6510),(4,6522),(11,6524),(5,6529),(8,6532),(47,6533),(62,6543),(11,6559),(28,6562),(12,6566),(33,6569),(72,6578),(2,6598),(23,6600),(51,6607)]
private def wheel2050At208Caps := absTableU 2 24178 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24178 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(75,6620),(0,6640)]
private def wheel2050At224Caps := absTableU 2 24631 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24631 wheel2050At224Qs (by decide +kernel)
def C2050 : List (ℕ×ℕ) := [wheel2050At0Caps,wheel2050At16Caps,wheel2050At32Caps,wheel2050At48Caps,wheel2050At64Caps,wheel2050At80Caps,wheel2050At96Caps,wheel2050At112Caps,wheel2050At128Caps,wheel2050At144Caps,wheel2050At160Caps,wheel2050At176Caps,wheel2050At192Caps,wheel2050At208Caps,wheel2050At224Caps].flatten
private theorem caps2050 : p109.wheel.CapTable C2050 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2050At0 item hit
  · exact wheel2050At16 item hit
  · exact wheel2050At32 item hit
  · exact wheel2050At48 item hit
  · exact wheel2050At64 item hit
  · exact wheel2050At80 item hit
  · exact wheel2050At96 item hit
  · exact wheel2050At112 item hit
  · exact wheel2050At128 item hit
  · exact wheel2050At144 item hit
  · exact wheel2050At160 item hit
  · exact wheel2050At176 item hit
  · exact wheel2050At192 item hit
  · exact wheel2050At208 item hit
  · exact wheel2050At224 item hit
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1228818628334000000 244555000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux211LightWAt1908t2302Part8
end
section
namespace ClosedCusp.Aux211LightWAt1908t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window211To212Span6Stop780 Aux211WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(43,5565),(29,5572),(15,5580),(13,5584),(26,5590),(12,5596),(10,5599),(11,5604),(15,5608),(28,5611),(0,5616),(5,5617),(24,5618),(4,5624),(1,5627),(14,5628),(8,5630),(9,5633),(19,5637),(0,5639),(4,5640),(2,5642),(5,5644),(17,5645),(3,5648),(18,5649),(1,5652),(14,5653),(1,5656),(1,5657),(24,5658),(6,5665),(4,5666),(4,5667),(19,5669),(9,5672),(4,5674),(1,5675),(3,5676),(14,5678),(29,5681),(5,5684),(7,5686),(3,5687),(1,5689),(8,5690),(7,5694),(2,5696),(0,5698),(7,5699),(10,5702),(6,5705),(7,5708),(3,5710),(4,5711),(2,5712),(22,5713),(8,5717),(3,5719),(4,5720),(0,5721),(20,5722),(1,5728),(26,5729),(2,5730),(1,5731),(10,5733),(1,5735),(18,5737),(1,5745),(7,5746),(3,5747),(5,5749),(14,5750),(3,5752),(1,5754),(5,5756),(0,5757),(2,5758),(19,5759),(0,5761),(10,5762),(0,5763),(7,5764),(12,5765),(10,5768),(0,5770),(2,5771),(4,5772),(8,5773),(11,5775),(12,5776),(1,5778),(7,5779),(0,5782),(12,5783),(2,5784),(9,5785),(1,5786),(13,5788),(3,5793),(4,5795),(0,5796),(15,5797),(2,5800),(3,5801),(20,5802),(2,5806),(9,5807),(2,5808),(3,5809),(1,5810),(0,5811),(10,5812),(11,5814),(1,5817),(11,5818),(6,5820),(2,5821),(8,5823),(10,5825),(4,5829),(3,5830),(10,5831),(10,5835),(1,5837),(23,5838),(3,5843),(3,5845),(6,5847),(0,5848),(2,5849),(7,5850),(6,5852),(11,5855),(13,5859),(0,5861),(26,5862),(4,5864),(2,5866),(1,5867),(0,5868),(5,5869),(14,5871),(2,5873),(2,5876),(3,5877),(1,5879),(8,5880),(5,5884),(2,5886),(33,5887),(10,5890),(0,5893),(6,5894),(6,5895),(7,5896),(1,5898),(6,5899),(1,5901),(1,5903),(24,5904),(6,5909),(1,5912),(1,5913),(18,5914),(6,5915),(0,5918),(0,5919),(1,5920),(5,5921),(13,5925),(10,5928),(1,5931),(5,5932),(14,5933),(20,5936),(4,5938),(22,5939),(5,5942),(3,5943),(0,5944),(5,5944),(0,5947),(9,5948),(18,5950),(2,5957),(2,5958),(16,5959),(6,5962),(5,5965),(14,5967),(17,5971),(9,5976),(1,5979),(1,5980),(6,5981),(7,5982),(21,5984),(7,5986),(6,5987),(3,5988),(16,5989),(9,5991),(7,5994),(3,5997),(2,5999),(19,6000),(9,6004),(6,6007),(15,6011),(8,6015),(6,6015),(30,6020),(15,6028),(2,6031),(2,6033),(8,6034),(23,6035),(5,6041),(0,6043),(10,6044),(16,6048),(9,6051),(28,6053),(1,6062),(2,6064),(24,6065),(12,6069),(0,6071),(31,6072),(16,6080),(5,6085),(1,6088),(7,6089),(5,6093),(48,6095),(4,6101),(60,6104),(5,6119),(1,6121),(0,6123),(1,6123),(12,6124),(40,6126),(12,6134),(65,6139),(3,6155),(45,6158),(23,6170),(59,6178),(10,6193),(41,6197),(27,6205),(0,6214)]
private def wheel2052At0Qs : List (ℕ×ℕ) := [(43,5565),(29,5572),(15,5580),(13,5584),(26,5590),(12,5596),(10,5599),(11,5604),(15,5608),(28,5611),(0,5616),(5,5617),(24,5618),(4,5624),(1,5627),(14,5628)]
private def wheel2052At0Caps := absTableU 2 20416 wheel2052At0Qs
private theorem wheel2052At0 : p109.wheel.CapTable wheel2052At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20416 wheel2052At0Qs (by decide +kernel)
private def wheel2052At16Qs : List (ℕ×ℕ) := [(8,5630),(9,5633),(19,5637),(0,5639),(4,5640),(2,5642),(5,5644),(17,5645),(3,5648),(18,5649),(1,5652),(14,5653),(1,5656),(1,5657),(24,5658),(6,5665)]
private def wheel2052At16Caps := absTableU 2 20682 wheel2052At16Qs
private theorem wheel2052At16 : p109.wheel.CapTable wheel2052At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20682 wheel2052At16Qs (by decide +kernel)
private def wheel2052At32Qs : List (ℕ×ℕ) := [(4,5666),(4,5667),(19,5669),(9,5672),(4,5674),(1,5675),(3,5676),(14,5678),(29,5681),(5,5684),(7,5686),(3,5687),(1,5689),(8,5690),(7,5694),(2,5696)]
private def wheel2052At32Caps := absTableU 2 20830 wheel2052At32Qs
private theorem wheel2052At32 : p109.wheel.CapTable wheel2052At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20830 wheel2052At32Qs (by decide +kernel)
private def wheel2052At48Qs : List (ℕ×ℕ) := [(0,5698),(7,5699),(10,5702),(6,5705),(7,5708),(3,5710),(4,5711),(2,5712),(22,5713),(8,5717),(3,5719),(4,5720),(0,5721),(20,5722),(1,5728),(26,5729)]
private def wheel2052At48Caps := absTableU 2 20966 wheel2052At48Qs
private theorem wheel2052At48 : p109.wheel.CapTable wheel2052At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20966 wheel2052At48Qs (by decide +kernel)
private def wheel2052At64Qs : List (ℕ×ℕ) := [(2,5730),(1,5731),(10,5733),(1,5735),(18,5737),(1,5745),(7,5746),(3,5747),(5,5749),(14,5750),(3,5752),(1,5754),(5,5756),(0,5757),(2,5758),(19,5759)]
private def wheel2052At64Caps := absTableU 2 21105 wheel2052At64Qs
private theorem wheel2052At64 : p109.wheel.CapTable wheel2052At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21105 wheel2052At64Qs (by decide +kernel)
private def wheel2052At80Qs : List (ℕ×ℕ) := [(0,5761),(10,5762),(0,5763),(7,5764),(12,5765),(10,5768),(0,5770),(2,5771),(4,5772),(8,5773),(11,5775),(12,5776),(1,5778),(7,5779),(0,5782),(12,5783)]
private def wheel2052At80Caps := absTableU 2 21213 wheel2052At80Qs
private theorem wheel2052At80 : p109.wheel.CapTable wheel2052At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21213 wheel2052At80Qs (by decide +kernel)
private def wheel2052At96Qs : List (ℕ×ℕ) := [(2,5784),(9,5785),(1,5786),(13,5788),(3,5793),(4,5795),(0,5796),(15,5797),(2,5800),(3,5801),(20,5802),(2,5806),(9,5807),(2,5808),(3,5809),(1,5810)]
private def wheel2052At96Caps := absTableU 2 21325 wheel2052At96Qs
private theorem wheel2052At96 : p109.wheel.CapTable wheel2052At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21325 wheel2052At96Qs (by decide +kernel)
private def wheel2052At112Qs : List (ℕ×ℕ) := [(0,5811),(10,5812),(11,5814),(1,5817),(11,5818),(6,5820),(2,5821),(8,5823),(10,5825),(4,5829),(3,5830),(10,5831),(10,5835),(1,5837),(23,5838),(3,5843)]
private def wheel2052At112Caps := absTableU 2 21430 wheel2052At112Qs
private theorem wheel2052At112 : p109.wheel.CapTable wheel2052At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21430 wheel2052At112Qs (by decide +kernel)
private def wheel2052At128Qs : List (ℕ×ℕ) := [(3,5845),(6,5847),(0,5848),(2,5849),(7,5850),(6,5852),(11,5855),(13,5859),(0,5861),(26,5862),(4,5864),(2,5866),(1,5867),(0,5868),(5,5869),(14,5871)]
private def wheel2052At128Caps := absTableU 2 21559 wheel2052At128Qs
private theorem wheel2052At128 : p109.wheel.CapTable wheel2052At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21559 wheel2052At128Qs (by decide +kernel)
private def wheel2052At144Qs : List (ℕ×ℕ) := [(2,5873),(2,5876),(3,5877),(1,5879),(8,5880),(5,5884),(2,5886),(33,5887),(10,5890),(0,5893),(6,5894),(6,5895),(7,5896),(1,5898),(6,5899),(1,5901)]
private def wheel2052At144Caps := absTableU 2 21675 wheel2052At144Qs
private theorem wheel2052At144 : p109.wheel.CapTable wheel2052At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21675 wheel2052At144Qs (by decide +kernel)
private def wheel2052At160Qs : List (ℕ×ℕ) := [(1,5903),(24,5904),(6,5909),(1,5912),(1,5913),(18,5914),(6,5915),(0,5918),(0,5919),(1,5920),(5,5921),(13,5925),(10,5928),(1,5931),(5,5932),(14,5933)]
private def wheel2052At160Caps := absTableU 2 21784 wheel2052At160Qs
private theorem wheel2052At160 : p109.wheel.CapTable wheel2052At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21784 wheel2052At160Qs (by decide +kernel)
private def wheel2052At176Qs : List (ℕ×ℕ) := [(20,5936),(4,5938),(22,5939),(5,5942),(3,5943),(0,5944),(5,5944),(0,5947),(9,5948),(18,5950),(2,5957),(2,5958),(16,5959),(6,5962),(5,5965),(14,5967)]
private def wheel2052At176Caps := absTableU 2 21906 wheel2052At176Qs
private theorem wheel2052At176 : p109.wheel.CapTable wheel2052At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21906 wheel2052At176Qs (by decide +kernel)
private def wheel2052At192Qs : List (ℕ×ℕ) := [(17,5971),(9,5976),(1,5979),(1,5980),(6,5981),(7,5982),(21,5984),(7,5986),(6,5987),(3,5988),(16,5989),(9,5991),(7,5994),(3,5997),(2,5999),(19,6000)]
private def wheel2052At192Caps := absTableU 2 22053 wheel2052At192Qs
private theorem wheel2052At192 : p109.wheel.CapTable wheel2052At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22053 wheel2052At192Qs (by decide +kernel)
private def wheel2052At208Qs : List (ℕ×ℕ) := [(9,6004),(6,6007),(15,6011),(8,6015),(6,6015),(30,6020),(15,6028),(2,6031),(2,6033),(8,6034),(23,6035),(5,6041),(0,6043),(10,6044),(16,6048),(9,6051)]
private def wheel2052At208Caps := absTableU 2 22203 wheel2052At208Qs
private theorem wheel2052At208 : p109.wheel.CapTable wheel2052At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22203 wheel2052At208Qs (by decide +kernel)
private def wheel2052At224Qs : List (ℕ×ℕ) := [(28,6053),(1,6062),(2,6064),(24,6065),(12,6069),(0,6071),(31,6072),(16,6080),(5,6085),(1,6088),(7,6089),(5,6093),(48,6095),(4,6101),(60,6104),(5,6119)]
private def wheel2052At224Caps := absTableU 2 22383 wheel2052At224Qs
private theorem wheel2052At224 : p109.wheel.CapTable wheel2052At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22383 wheel2052At224Qs (by decide +kernel)
private def wheel2052At240Qs : List (ℕ×ℕ) := [(1,6121),(0,6123),(1,6123),(12,6124),(40,6126),(12,6134),(65,6139),(3,6155),(45,6158),(23,6170),(59,6178),(10,6193),(41,6197),(27,6205),(0,6214)]
private def wheel2052At240Caps := absTableU 2 22648 wheel2052At240Qs
private theorem wheel2052At240 : p109.wheel.CapTable wheel2052At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22648 wheel2052At240Qs (by decide +kernel)
def C2052 : List (ℕ×ℕ) := [wheel2052At0Caps,wheel2052At16Caps,wheel2052At32Caps,wheel2052At48Caps,wheel2052At64Caps,wheel2052At80Caps,wheel2052At96Caps,wheel2052At112Caps,wheel2052At128Caps,wheel2052At144Caps,wheel2052At160Caps,wheel2052At176Caps,wheel2052At192Caps,wheel2052At208Caps,wheel2052At224Caps,wheel2052At240Caps].flatten
private theorem caps2052 : p109.wheel.CapTable C2052 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2052At0 item hit
  · exact wheel2052At16 item hit
  · exact wheel2052At32 item hit
  · exact wheel2052At48 item hit
  · exact wheel2052At64 item hit
  · exact wheel2052At80 item hit
  · exact wheel2052At96 item hit
  · exact wheel2052At112 item hit
  · exact wheel2052At128 item hit
  · exact wheel2052At144 item hit
  · exact wheel2052At160 item hit
  · exact wheel2052At176 item hit
  · exact wheel2052At192 item hit
  · exact wheel2052At208 item hit
  · exact wheel2052At224 item hit
  · exact wheel2052At240 item hit
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1224908478377000000 244006000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p109.wheel.CapTable C2052 := caps2052
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(46,5212),(12,5226),(57,5227),(5,5239),(56,5241),(10,5255),(6,5257),(38,5259),(7,5270),(23,5272),(18,5276),(2,5280),(4,5281),(8,5283),(3,5286),(25,5289),(8,5297),(9,5299),(13,5300),(7,5304),(27,5307),(1,5312),(4,5313),(20,5316),(22,5321),(6,5325),(0,5326),(4,5328),(4,5330),(15,5332),(11,5336),(2,5339),(1,5341),(8,5342),(2,5343),(16,5344),(1,5347),(8,5348),(2,5351),(4,5352),(6,5355),(2,5357),(1,5358),(6,5359),(20,5362),(1,5365),(14,5366),(5,5369),(13,5370),(1,5372),(1,5373),(3,5374),(1,5375),(1,5376),(1,5377),(1,5378),(17,5379),(14,5382),(2,5385),(10,5386),(4,5390),(1,5391),(4,5392),(6,5395),(15,5397),(1,5401),(3,5402),(4,5404),(6,5406),(1,5408),(3,5409),(19,5410),(1,5412),(2,5413),(6,5414),(2,5415),(0,5416),(1,5417),(9,5418),(1,5419),(0,5420),(1,5421),(4,5423),(4,5424),(2,5425),(5,5427),(17,5428),(1,5429),(0,5430),(11,5431),(4,5432),(0,5433),(3,5434),(2,5435),(3,5436),(3,5438),(17,5439),(19,5441),(6,5443),(1,5445),(4,5446),(3,5448),(11,5449),(5,5451),(3,5454),(1,5456),(2,5457),(11,5459),(3,5460),(1,5461),(11,5463),(0,5466),(1,5467),(6,5468),(5,5473),(4,5474),(0,5475),(16,5477),(18,5480),(7,5481),(2,5482),(0,5483),(2,5484),(2,5485),(1,5486),(5,5487),(0,5489),(16,5490),(5,5491),(2,5493),(27,5494),(11,5500),(2,5502),(10,5503),(2,5507),(6,5508),(13,5512),(1,5514),(2,5516),(1,5517),(20,5518),(4,5521),(2,5522),(8,5524),(0,5527),(13,5528),(5,5530),(15,5531),(4,5533),(3,5536),(7,5537),(0,5539),(4,5540),(3,5541),(4,5542),(5,5544),(19,5546),(10,5550),(1,5552),(8,5553),(0,5556),(6,5557),(14,5560),(7,5563),(2,5566),(1,5568),(16,5569),(15,5570),(5,5573),(22,5573),(1,5578),(2,5579),(2,5580),(4,5582),(8,5583),(7,5584),(1,5587),(1,5588),(5,5589),(6,5593),(14,5594),(5,5596),(10,5599),(3,5601),(13,5602),(2,5607),(0,5609),(18,5611),(6,5614),(17,5616),(0,5618),(7,5619),(5,5621),(34,5622),(3,5631),(3,5632),(8,5634),(5,5637),(4,5639),(14,5640),(0,5641),(13,5642),(26,5647),(5,5652),(9,5654),(3,5655),(7,5656),(19,5657),(2,5662),(0,5664),(4,5665),(2,5667),(9,5668),(23,5670),(30,5674),(7,5683),(29,5684),(5,5688),(17,5690),(2,5695),(6,5697),(2,5700),(29,5700),(30,5712),(18,5721),(10,5722),(13,5725),(3,5729),(16,5730),(31,5734),(31,5739),(0,5752),(23,5752),(31,5757),(7,5764),(28,5768),(35,5774),(16,5782),(8,5783),(38,5787),(64,5799),(0,5815)]
def C2054 := absTableU 2 19041 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1222199995930000000 243459000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19041 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(36,4879),(10,4890),(24,4893),(13,4900),(21,4901),(16,4906),(6,4909),(20,4912),(2,4917),(20,4919),(5,4924),(4,4925),(2,4928),(11,4929),(30,4933),(5,4937),(0,4939),(25,4940),(8,4946),(26,4950),(2,4953),(16,4955),(15,4956),(2,4960),(36,4962),(6,4970),(0,4972),(5,4973),(4,4975),(9,4977),(1,4979),(32,4980),(9,4986),(2,4989),(16,4991),(7,4994),(7,4995),(4,4999),(33,5002),(4,5006),(5,5007),(4,5011),(4,5013),(4,5014),(18,5016),(4,5020),(14,5021),(2,5025),(0,5026),(5,5027),(11,5028),(8,5029),(10,5032),(3,5035),(1,5037),(6,5038),(5,5039),(1,5040),(2,5043),(3,5044),(2,5046),(1,5047),(11,5050),(3,5052),(11,5054),(1,5057),(12,5058),(1,5059),(19,5060),(2,5063),(6,5064),(0,5066),(0,5067),(12,5068),(0,5069),(2,5070),(8,5072),(2,5075),(1,5076),(5,5077),(0,5078),(2,5079),(1,5080),(9,5082),(1,5084),(22,5085),(6,5086),(0,5088),(2,5089),(3,5090),(6,5091),(3,5092),(6,5094),(9,5096),(4,5098),(7,5099),(1,5100),(8,5101),(14,5103),(6,5106),(1,5108),(3,5109),(4,5110),(4,5112),(27,5113),(2,5115),(5,5116),(3,5119),(3,5120),(4,5122),(10,5124),(0,5126),(11,5127),(1,5129),(11,5130),(9,5136),(1,5139),(20,5140),(2,5143),(6,5144),(7,5146),(0,5147),(4,5148),(3,5149),(1,5151),(3,5152),(7,5155),(8,5156),(3,5157),(17,5159),(1,5161),(14,5162),(3,5164),(27,5165),(1,5173),(4,5174),(0,5175),(4,5176),(6,5178),(4,5181),(12,5182),(1,5183),(11,5184),(11,5187),(5,5190),(6,5192),(5,5195),(16,5197),(2,5200),(12,5201),(1,5202),(3,5203),(4,5206),(4,5207),(18,5209),(2,5213),(0,5214),(19,5215),(6,5219),(5,5221),(6,5223),(12,5226),(4,5227),(24,5230),(9,5233),(17,5235),(2,5239),(1,5240),(3,5241),(4,5243),(6,5244),(14,5246),(26,5251),(0,5255),(9,5256),(9,5257),(16,5261),(0,5265),(1,5266),(15,5267),(0,5270),(6,5271),(10,5272),(17,5273),(9,5277),(12,5279),(11,5285),(3,5289),(2,5290),(9,5291),(29,5293),(17,5301),(1,5306),(2,5307),(35,5308),(9,5318),(3,5318),(4,5319),(27,5322),(11,5326),(23,5333),(4,5338),(0,5340),(28,5341),(3,5347),(11,5348),(42,5352),(38,5365),(7,5372),(5,5375),(6,5378),(13,5380),(13,5383),(31,5385),(34,5397),(24,5408),(12,5412),(46,5415),(38,5429),(20,5436),(0,5440)]
def C2056 := absTableU 2 17721 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1218753486484000000 242914000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17721 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(46,4564),(3,4577),(34,4579),(11,4589),(2,4591),(30,4593),(5,4600),(19,4602),(3,4605),(16,4607),(1,4613),(33,4614),(5,4622),(2,4624),(3,4625),(35,4626),(1,4635),(11,4636),(2,4637),(0,4639),(20,4640),(5,4646),(11,4649),(1,4651),(11,4652),(0,4655),(3,4656),(4,4657),(2,4658),(16,4659),(2,4664),(17,4665),(4,4666),(16,4669),(10,4671),(1,4673),(7,4674),(1,4676),(15,4677),(5,4682),(1,4685),(3,4686),(6,4687),(4,4688),(2,4689),(4,4691),(4,4693),(1,4694),(1,4695),(3,4696),(20,4698),(1,4701),(3,4702),(25,4703),(0,4706),(9,4707),(7,4709),(1,4710),(6,4711),(10,4712),(9,4714),(1,4715),(0,4716),(10,4717),(0,4719),(10,4720),(2,4722),(5,4723),(2,4724),(0,4727),(8,4728),(1,4729),(1,4730),(1,4731),(22,4732),(1,4736),(2,4737),(1,4738),(1,4739),(2,4740),(2,4741),(6,4743),(19,4744),(2,4745),(2,4747),(9,4748),(4,4752),(2,4753),(3,4754),(1,4757),(1,4758),(9,4759),(2,4761),(24,4762),(1,4766),(2,4767),(1,4768),(1,4769),(13,4770),(0,4771),(5,4772),(2,4774),(2,4775),(7,4776),(0,4778),(1,4779),(0,4780),(16,4781),(2,4783),(1,4785),(27,4786),(6,4790),(1,4793),(3,4794),(1,4795),(14,4796),(0,4798),(3,4799),(6,4801),(5,4802),(2,4804),(10,4805),(1,4808),(1,4810),(7,4811),(3,4813),(6,4814),(6,4815),(6,4816),(2,4817),(7,4819),(14,4821),(6,4825),(4,4827),(10,4828),(5,4829),(5,4830),(1,4832),(0,4833),(17,4834),(1,4837),(13,4838),(4,4841),(10,4842),(0,4848),(1,4850),(9,4851),(7,4853),(6,4857),(11,4859),(1,4862),(2,4863),(3,4864),(11,4865),(1,4868),(17,4870),(0,4873),(1,4874),(2,4875),(14,4877),(2,4878),(2,4879),(8,4880),(4,4883),(1,4885),(8,4885),(5,4887),(2,4889),(2,4890),(7,4891),(2,4893),(5,4894),(3,4895),(4,4896),(4,4897),(1,4900),(20,4900),(5,4903),(8,4904),(13,4906),(0,4907),(1,4909),(5,4909),(0,4911),(0,4912),(11,4913),(7,4916),(4,4917),(18,4920),(7,4924),(2,4926),(2,4928),(1,4929),(4,4930),(1,4931),(30,4932),(5,4937),(3,4938),(9,4940),(15,4943),(1,4946),(8,4947),(6,4951),(48,4952),(5,4959),(0,4961),(12,4961),(6,4967),(25,4968),(6,4973),(0,4976),(6,4976),(15,4978),(24,4982),(5,4986),(6,4988),(16,4991),(26,4994),(3,5003),(16,5004),(6,5005),(20,5006),(9,5014),(11,5017),(21,5019),(20,5025),(13,5029),(27,5034),(12,5043),(54,5051),(8,5063),(33,5063),(12,5073),(55,5078),(0,5091)]
def C2058 := absTableU 2 16522 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1214364396907000000 242370000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16522 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(49,4273),(2,4285),(29,4287),(11,4296),(13,4300),(18,4302),(29,4308),(18,4313),(2,4318),(1,4319),(32,4320),(1,4330),(4,4331),(1,4332),(2,4334),(0,4335),(19,4337),(9,4341),(2,4342),(19,4344),(9,4346),(4,4348),(3,4350),(4,4351),(3,4352),(2,4354),(27,4355),(1,4362),(1,4363),(2,4364),(0,4365),(14,4366),(4,4369),(5,4371),(3,4374),(14,4376),(2,4377),(13,4378),(0,4381),(5,4382),(8,4383),(1,4385),(11,4386),(1,4389),(1,4390),(8,4391),(13,4393),(0,4397),(4,4398),(1,4399),(1,4400),(2,4401),(13,4402),(7,4404),(9,4406),(0,4409),(8,4410),(2,4411),(4,4412),(6,4413),(1,4416),(3,4417),(1,4418),(8,4419),(2,4420),(0,4421),(6,4422),(2,4423),(4,4424),(1,4426),(2,4427),(5,4428),(10,4429),(1,4430),(14,4431),(5,4433),(2,4434),(1,4435),(13,4436),(4,4437),(1,4438),(3,4439),(1,4441),(1,4443),(2,4444),(7,4445),(8,4448),(10,4449),(3,4450),(7,4451),(2,4452),(5,4453),(17,4455),(9,4458),(2,4459),(4,4461),(2,4462),(5,4463),(0,4465),(2,4466),(1,4467),(5,4468),(5,4469),(1,4472),(1,4473),(5,4474),(7,4476),(0,4478),(1,4479),(1,4480),(1,4481),(19,4482),(2,4483),(4,4484),(3,4485),(2,4486),(0,4488),(13,4489),(2,4491),(3,4492),(4,4494),(5,4495),(4,4496),(3,4497),(2,4500),(6,4501),(3,4506),(27,4507),(8,4508),(3,4510),(4,4512),(4,4514),(1,4515),(1,4516),(6,4517),(1,4518),(11,4519),(25,4521),(9,4524),(6,4527),(5,4529),(3,4532),(0,4533),(0,4534),(7,4535),(0,4536),(11,4537),(11,4540),(4,4542),(4,4543),(9,4544),(0,4547),(1,4548),(20,4549),(2,4551),(11,4552),(0,4555),(10,4556),(1,4560),(6,4561),(3,4562),(2,4564),(1,4564),(2,4566),(6,4567),(13,4568),(17,4570),(0,4575),(0,4576),(4,4577),(9,4579),(1,4581),(2,4582),(4,4583),(2,4585),(21,4587),(1,4591),(14,4591),(17,4597),(0,4599),(1,4600),(11,4601),(2,4603),(8,4604),(0,4605),(2,4606),(7,4607),(6,4610),(17,4612),(0,4620),(24,4620),(6,4624),(14,4626),(2,4628),(2,4630),(1,4631),(12,4632),(13,4635),(3,4637),(13,4640),(6,4643),(0,4646),(28,4648),(11,4654),(0,4658),(2,4659),(4,4660),(36,4663),(5,4669),(1,4670),(8,4670),(23,4671),(5,4678),(8,4680),(4,4682),(13,4684),(12,4688),(18,4693),(12,4700),(24,4700),(8,4705),(3,4706),(47,4708),(2,4717),(47,4718),(2,4732),(51,4733),(50,4745),(0,4761)]
def C2060 := absTableU 2 15388 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1210850742585000000 241827000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15388 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(31,4002),(14,4012),(16,4018),(7,4023),(26,4026),(7,4031),(12,4034),(31,4037),(11,4044),(18,4046),(14,4050),(5,4055),(1,4056),(9,4057),(8,4062),(14,4064),(16,4066),(2,4068),(8,4070),(22,4072),(9,4076),(0,4077),(10,4078),(5,4081),(5,4084),(7,4086),(1,4088),(0,4089),(31,4090),(4,4094),(2,4096),(2,4097),(8,4098),(9,4102),(4,4105),(2,4106),(2,4109),(6,4111),(11,4113),(4,4114),(0,4116),(10,4117),(8,4120),(12,4121),(7,4125),(0,4126),(5,4127),(3,4128),(1,4130),(1,4131),(23,4132),(5,4139),(2,4140),(4,4141),(1,4142),(4,4143),(10,4144),(1,4148),(4,4149),(0,4150),(8,4151),(10,4153),(1,4154),(1,4155),(2,4156),(1,4157),(0,4158),(1,4159),(23,4160),(0,4163),(1,4164),(1,4165),(3,4166),(8,4167),(2,4168),(5,4169),(2,4170),(0,4171),(14,4172),(1,4173),(3,4174),(13,4176),(0,4178),(1,4179),(3,4180),(4,4182),(0,4183),(1,4184),(6,4185),(7,4187),(6,4188),(7,4189),(16,4193),(1,4195),(2,4196),(1,4197),(0,4198),(2,4199),(6,4200),(1,4202),(15,4203),(3,4206),(0,4207),(0,4208),(1,4209),(1,4211),(0,4212),(16,4213),(5,4216),(0,4217),(1,4218),(1,4219),(11,4220),(3,4221),(3,4223),(2,4224),(6,4225),(6,4226),(7,4228),(2,4229),(7,4230),(4,4233),(1,4235),(16,4236),(2,4237),(1,4238),(0,4239),(5,4240),(11,4241),(1,4242),(6,4243),(1,4245),(9,4246),(4,4249),(2,4251),(14,4252),(2,4255),(9,4256),(5,4257),(13,4259),(8,4261),(0,4262),(1,4263),(6,4264),(4,4266),(0,4268),(19,4269),(1,4271),(0,4272),(11,4272),(6,4274),(20,4276),(4,4283),(6,4284),(4,4284),(20,4287),(3,4292),(1,4294),(2,4295),(3,4296),(1,4298),(5,4298),(8,4300),(12,4301),(7,4305),(7,4307),(26,4310),(1,4314),(2,4315),(13,4316),(6,4319),(4,4322),(3,4323),(5,4325),(1,4327),(5,4328),(12,4329),(2,4332),(6,4335),(27,4338),(10,4343),(24,4345),(3,4350),(4,4351),(0,4352),(2,4353),(5,4354),(2,4357),(46,4358),(2,4370),(29,4371),(4,4379),(6,4380),(1,4381),(45,4383),(39,4395),(6,4405),(0,4407),(46,4408),(43,4420),(2,4431),(11,4432),(35,4433),(46,4441),(0,4452)]
def C2062 := absTableU 2 14341 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1207666775966000000 241287000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14341 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(40,3746),(5,3755),(39,3756),(1,3766),(37,3767),(4,3776),(4,3777),(0,3779),(17,3780),(1,3786),(12,3787),(3,3790),(3,3792),(5,3794),(19,3796),(12,3801),(1,3803),(1,3804),(2,3805),(1,3806),(2,3807),(12,3808),(7,3810),(0,3812),(4,3813),(0,3814),(4,3815),(5,3816),(0,3817),(2,3819),(1,3820),(12,3821),(6,3823),(6,3824),(2,3826),(15,3827),(1,3830),(9,3831),(8,3832),(0,3834),(0,3835),(8,3836),(8,3837),(0,3839),(2,3840),(7,3842),(2,3843),(2,3844),(1,3845),(14,3846),(4,3848),(1,3850),(5,3851),(6,3853),(5,3855),(1,3856),(2,3857),(20,3858),(2,3861),(0,3862),(2,3863),(8,3864),(14,3866),(1,3869),(8,3870),(2,3871),(0,3872),(6,3873),(4,3875),(23,3876),(1,3878),(6,3880),(2,3882),(1,3883),(2,3884),(3,3885),(7,3886),(1,3887),(2,3888),(3,3889),(3,3891),(10,3892),(15,3893),(4,3896),(1,3897),(6,3898),(2,3900),(2,3901),(2,3903),(1,3904),(7,3905),(1,3906),(0,3907),(1,3908),(17,3909),(6,3912),(1,3914),(3,3915),(1,3916),(9,3917),(1,3918),(20,3919),(2,3923),(4,3924),(4,3925),(1,3927),(2,3928),(6,3929),(8,3931),(1,3933),(11,3934),(0,3938),(5,3939),(20,3942),(1,3944),(2,3945),(5,3946),(5,3948),(4,3950),(4,3951),(23,3954),(1,3957),(12,3958),(4,3961),(0,3962),(14,3963),(4,3965),(0,3967),(7,3968),(7,3970),(1,3972),(8,3973),(11,3975),(1,3977),(0,3978),(2,3979),(14,3980),(3,3983),(15,3985),(6,3988),(4,3989),(2,3992),(2,3993),(2,3994),(8,3995),(0,3997),(7,3998),(3,3999),(16,3999),(9,4004),(1,4006),(2,4007),(6,4009),(1,4010),(0,4010),(13,4011),(2,4017),(11,4018),(9,4021),(16,4025),(0,4028),(7,4029),(3,4030),(7,4031),(4,4034),(11,4036),(9,4039),(12,4041),(4,4043),(1,4044),(2,4045),(6,4045),(20,4046),(11,4051),(0,4055),(5,4055),(1,4056),(9,4057),(19,4062),(3,4065),(16,4066),(12,4068),(12,4073),(34,4075),(5,4083),(1,4085),(3,4086),(6,4087),(31,4090),(43,4094),(15,4112),(2,4114),(1,4115),(2,4116),(18,4118),(19,4122),(23,4126),(23,4134),(12,4141),(6,4146),(34,4148),(8,4156),(40,4161),(2,4168),(0,4169)]
def C2064 := absTableU 2 13333 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1203901572008000000 240747000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13333 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(34,3507),(1,3516),(27,3517),(4,3525),(20,3527),(1,3533),(7,3534),(12,3536),(7,3540),(8,3542),(14,3544),(0,3545),(4,3546),(12,3547),(8,3550),(5,3553),(6,3555),(4,3558),(4,3559),(2,3561),(8,3562),(6,3564),(7,3567),(14,3570),(2,3571),(8,3572),(0,3573),(4,3574),(6,3575),(4,3578),(1,3580),(1,3581),(20,3582),(5,3584),(4,3585),(8,3587),(2,3589),(8,3590),(3,3592),(3,3593),(6,3595),(11,3596),(0,3597),(1,3598),(0,3599),(6,3600),(2,3601),(6,3602),(5,3605),(9,3607),(1,3609),(2,3610),(11,3612),(3,3614),(8,3615),(3,3616),(9,3618),(1,3620),(3,3621),(3,3623),(21,3624),(2,3628),(9,3629),(0,3631),(6,3632),(2,3633),(4,3634),(1,3635),(11,3636),(6,3637),(7,3639),(0,3643),(11,3644),(1,3646),(3,3647),(4,3648),(3,3649),(1,3651),(4,3652),(2,3653),(9,3654),(9,3655),(1,3656),(3,3657),(4,3659),(2,3660),(11,3661),(0,3662),(14,3663),(4,3665),(0,3667),(10,3668),(0,3669),(7,3670),(2,3672),(5,3673),(2,3675),(2,3676),(5,3677),(8,3678),(12,3681),(3,3683),(1,3684),(7,3685),(2,3688),(3,3690),(16,3693),(3,3696),(5,3698),(7,3700),(3,3701),(13,3702),(0,3706),(13,3707),(1,3709),(10,3710),(1,3712),(4,3713),(6,3714),(3,3716),(10,3718),(4,3721),(1,3723),(0,3724),(4,3725),(10,3727),(2,3728),(0,3729),(2,3730),(1,3731),(23,3732),(3,3736),(1,3738),(4,3739),(9,3740),(9,3742),(1,3746),(0,3747),(3,3748),(4,3749),(7,3749),(15,3751),(4,3753),(4,3755),(13,3756),(11,3761),(2,3762),(2,3763),(6,3764),(0,3765),(0,3766),(5,3766),(9,3769),(6,3771),(14,3774),(8,3776),(8,3778),(0,3782),(8,3783),(2,3785),(5,3786),(1,3788),(10,3789),(3,3792),(5,3794),(14,3796),(3,3800),(3,3801),(18,3802),(2,3807),(4,3808),(7,3809),(0,3810),(7,3811),(5,3813),(4,3815),(9,3816),(9,3820),(11,3823),(9,3824),(15,3827),(1,3830),(14,3831),(3,3833),(19,3834),(0,3839),(13,3840),(26,3844),(12,3851),(14,3855),(11,3859),(11,3861),(14,3864),(12,3867),(24,3871),(15,3877),(34,3878),(4,3887),(40,3889),(0,3898)]
def C2066 := absTableU 2 12421 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1200186445172000000 240210000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12421 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux211WheelTails.admiss Aux211WheelTails.degree 212 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux211LightWAt1908t2302Part9
end
end

-- SmoothPrices.MiddleAux.R211.Physical360
section
namespace ClosedCusp.Aux211Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211Receipt1700.paid pe
  · exact Aux211Receipt1704.paid pe
  · exact Aux211Receipt1708.paid pe
  · exact Aux211Receipt1712.paid pe
  · exact Aux211Receipt1716.paid pe
  · exact Aux211Receipt1720.paid pe
  · exact Aux211Receipt1724.paid pe
  · exact Aux211Receipt1728.paid pe
  · exact Aux211Receipt1732.paid pe
  · exact Aux211Receipt1736.paid pe
  · exact Aux211Receipt1740.paid pe
  · exact Aux211Receipt1744.paid pe
  · exact Aux211Receipt1748.paid pe
  · exact Aux211Receipt1752.paid pe
  · exact Aux211Receipt1756.paid pe
  · exact Aux211Receipt1760.paid pe
  · exact Aux211Receipt1764.paid pe
  · exact Aux211Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211Receipt1772.paid pe
  · exact Aux211Receipt1776.paid pe
  · exact Aux211Receipt1780.paid pe
  · exact Aux211Receipt1784.paid pe
  · exact Aux211Receipt1788.paid pe
  · exact Aux211Receipt1792.paid pe
  · exact Aux211Receipt1796.paid pe
  · exact Aux211Receipt1800.paid pe
  · exact Aux211PureFixed1804.paid pe
  · exact Aux211PureFixed1808.paid pe
  · exact Aux211PureFixed1812.paid pe
  · exact Aux211PureFixed1816.paid pe
  · exact Aux211PureFixed1820.paid pe
  · exact Aux211PureFixed1824.paid pe
  · exact Aux211PureFixed1828.paid pe
  · exact Aux211PureFixed1832.paid pe
  · exact Aux211PureFixed1836.paid pe
  · exact Aux211PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211PureFixed1844.paid pe
  · exact Aux211PureFixed1848.paid pe
  · exact Aux211PureFixed1852.paid pe
  · exact Aux211PureFixed1856.paid pe
  · exact Aux211PureFixed1860.paid pe
  · exact Aux211PureFixed1864.paid pe
  · exact Aux211PureFixed1868.paid pe
  · exact Aux211PureFixed1872.paid pe
  · exact Aux211PureFixed1876.paid pe
  · exact Aux211PureFixed1880.paid pe
  · exact Aux211PureFixed1884.paid pe
  · exact Aux211PureFixed1888.paid pe
  · exact Aux211PureFixed1892.paid pe
  · exact Aux211PureFixed1896.paid pe
  · exact Aux211PureFixed1900.paid pe
  · exact Aux211PureFixed1904.paid pe
  · exact Aux211LightWAt1908t2302Part0.paid1908
  · exact Aux211LightWAt1908t2302Part0.paid1910
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part0.paid1912
  · exact Aux211LightWAt1908t2302Part0.paid1914
  · exact Aux211LightWAt1908t2302Part0.paid1916
  · exact Aux211LightWAt1908t2302Part0.paid1918
  · exact Aux211LightWAt1908t2302Part0.paid1920
  · exact Aux211LightWAt1908t2302Part0.paid1922
  · exact Aux211LightWAt1908t2302Part1.paid1924
  · exact Aux211LightWAt1908t2302Part1.paid1926
  · exact Aux211LightWAt1908t2302Part1.paid1928
  · exact Aux211LightWAt1908t2302Part1.paid1930
  · exact Aux211LightWAt1908t2302Part1.paid1932
  · exact Aux211LightWAt1908t2302Part1.paid1934
  · exact Aux211LightWAt1908t2302Part1.paid1936
  · exact Aux211LightWAt1908t2302Part1.paid1938
  · exact Aux211LightWAt1908t2302Part2.paid1940
  · exact Aux211LightWAt1908t2302Part2.paid1942
  · exact Aux211LightWAt1908t2302Part2.paid1944
  · exact Aux211LightWAt1908t2302Part2.paid1946
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part2.paid1948
  · exact Aux211LightWAt1908t2302Part2.paid1950
  · exact Aux211LightWAt1908t2302Part2.paid1952
  · exact Aux211LightWAt1908t2302Part2.paid1954
  · exact Aux211LightWAt1908t2302Part3.paid1956
  · exact Aux211LightWAt1908t2302Part3.paid1958
  · exact Aux211LightWAt1908t2302Part3.paid1960
  · exact Aux211LightWAt1908t2302Part3.paid1962
  · exact Aux211LightWAt1908t2302Part3.paid1964
  · exact Aux211LightWAt1908t2302Part3.paid1966
  · exact Aux211LightWAt1908t2302Part3.paid1968
  · exact Aux211LightWAt1908t2302Part3.paid1970
  · exact Aux211LightWAt1908t2302Part4.paid1972
  · exact Aux211LightWAt1908t2302Part4.paid1974
  · exact Aux211LightWAt1908t2302Part4.paid1976
  · exact Aux211LightWAt1908t2302Part4.paid1978
  · exact Aux211LightWAt1908t2302Part4.paid1980
  · exact Aux211LightWAt1908t2302Part4.paid1982
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part4.paid1984
  · exact Aux211LightWAt1908t2302Part4.paid1986
  · exact Aux211LightWAt1908t2302Part5.paid1988
  · exact Aux211LightWAt1908t2302Part5.paid1990
  · exact Aux211LightWAt1908t2302Part5.paid1992
  · exact Aux211LightWAt1908t2302Part5.paid1994
  · exact Aux211LightWAt1908t2302Part5.paid1996
  · exact Aux211LightWAt1908t2302Part5.paid1998
  · exact Aux211LightWAt1908t2302Part5.paid2000
  · exact Aux211LightWAt1908t2302Part5.paid2002
  · exact Aux211LightWAt1908t2302Part6.paid2004
  · exact Aux211LightWAt1908t2302Part6.paid2006
  · exact Aux211LightWAt1908t2302Part6.paid2008
  · exact Aux211LightWAt1908t2302Part6.paid2010
  · exact Aux211LightWAt1908t2302Part6.paid2012
  · exact Aux211LightWAt1908t2302Part6.paid2014
  · exact Aux211LightWAt1908t2302Part6.paid2016
  · exact Aux211LightWAt1908t2302Part6.paid2018
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part7.paid2020
  · exact Aux211LightWAt1908t2302Part7.paid2022
  · exact Aux211LightWAt1908t2302Part7.paid2024
  · exact Aux211LightWAt1908t2302Part7.paid2026
  · exact Aux211LightWAt1908t2302Part7.paid2028
  · exact Aux211LightWAt1908t2302Part7.paid2030
  · exact Aux211LightWAt1908t2302Part7.paid2032
  · exact Aux211LightWAt1908t2302Part7.paid2034
  · exact Aux211LightWAt1908t2302Part8.paid2036
  · exact Aux211LightWAt1908t2302Part8.paid2038
  · exact Aux211LightWAt1908t2302Part8.paid2040
  · exact Aux211LightWAt1908t2302Part8.paid2042
  · exact Aux211LightWAt1908t2302Part8.paid2044
  · exact Aux211LightWAt1908t2302Part8.paid2046
  · exact Aux211LightWAt1908t2302Part8.paid2048
  · exact Aux211LightWAt1908t2302Part8.paid2050
  · exact Aux211LightWAt1908t2302Part9.paid2052
  · exact Aux211LightWAt1908t2302Part9.paid2054
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part9.paid2056
  · exact Aux211LightWAt1908t2302Part9.paid2058
  · exact Aux211LightWAt1908t2302Part9.paid2060
  · exact Aux211LightWAt1908t2302Part9.paid2062
  · exact Aux211LightWAt1908t2302Part9.paid2064
  · exact Aux211LightWAt1908t2302Part9.paid2066
  · exact Aux211LightWAt1908t2302Part10.paid2068
  · exact Aux211LightWAt1908t2302Part10.paid2070
  · exact Aux211LightWAt1908t2302Part10.paid2072
  · exact Aux211LightWAt1908t2302Part10.paid2074
  · exact Aux211LightWAt1908t2302Part10.paid2076
  · exact Aux211LightWAt1908t2302Part10.paid2078
  · exact Aux211LightWAt1908t2302Part10.paid2080
  · exact Aux211LightWAt1908t2302Part10.paid2082
  · exact Aux211LightWAt1908t2302Part11.paid2084
  · exact Aux211LightWAt1908t2302Part11.paid2086
  · exact Aux211LightWAt1908t2302Part11.paid2088
  · exact Aux211LightWAt1908t2302Part11.paid2090
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part11.paid2092
  · exact Aux211LightWAt1908t2302Part11.paid2094
  · exact Aux211LightWAt1908t2302Part11.paid2096
  · exact Aux211LightWAt1908t2302Part11.paid2098
  · exact Aux211LightWAt1908t2302Part12.paid2100
  · exact Aux211LightWAt1908t2302Part12.paid2102
  · exact Aux211LightWAt1908t2302Part12.paid2104
  · exact Aux211LightWAt1908t2302Part12.paid2106
  · exact Aux211LightWAt1908t2302Part12.paid2108
  · exact Aux211LightWAt1908t2302Part12.paid2110
  · exact Aux211LightWAt1908t2302Part12.paid2112
  · exact Aux211LightWAt1908t2302Part12.paid2114
  · exact Aux211LightWAt1908t2302Part13.paid2116
  · exact Aux211LightWAt1908t2302Part13.paid2118
  · exact Aux211LightWAt1908t2302Part13.paid2120
  · exact Aux211LightWAt1908t2302Part13.paid2122
  · exact Aux211LightWAt1908t2302Part13.paid2124
  · exact Aux211LightWAt1908t2302Part13.paid2126
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part13.paid2128
  · exact Aux211LightWAt1908t2302Part13.paid2130
  · exact Aux211LightWAt1908t2302Part14.paid2132
  · exact Aux211LightWAt1908t2302Part14.paid2134
  · exact Aux211LightWAt1908t2302Part14.paid2136
  · exact Aux211LightWAt1908t2302Part14.paid2138
  · exact Aux211LightWAt1908t2302Part14.paid2140
  · exact Aux211LightWAt1908t2302Part14.paid2142
  · exact Aux211LightWAt1908t2302Part14.paid2144
  · exact Aux211LightWAt1908t2302Part14.paid2146
  · exact Aux211LightWAt1908t2302Part15.paid2148
  · exact Aux211LightWAt1908t2302Part15.paid2150
  · exact Aux211LightWAt1908t2302Part15.paid2152
  · exact Aux211LightWAt1908t2302Part15.paid2154
  · exact Aux211LightWAt1908t2302Part15.paid2156
  · exact Aux211LightWAt1908t2302Part15.paid2158
  · exact Aux211LightWAt1908t2302Part15.paid2160
  · exact Aux211LightWAt1908t2302Part15.paid2162
end ClosedCusp.Aux211Funding
end

-- SmoothPrices.MiddleAux.R211.Physical540
section
namespace ClosedCusp.Aux211Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part16.paid2164
  · exact Aux211LightWAt1908t2302Part16.paid2166
  · exact Aux211LightWAt1908t2302Part16.paid2168
  · exact Aux211LightWAt1908t2302Part16.paid2170
  · exact Aux211LightWAt1908t2302Part16.paid2172
  · exact Aux211LightWAt1908t2302Part16.paid2174
  · exact Aux211LightWAt1908t2302Part16.paid2176
  · exact Aux211LightWAt1908t2302Part16.paid2178
  · exact Aux211LightWAt1908t2302Part17.paid2180
  · exact Aux211LightWAt1908t2302Part17.paid2182
  · exact Aux211LightWAt1908t2302Part17.paid2184
  · exact Aux211LightWAt1908t2302Part17.paid2186
  · exact Aux211LightWAt1908t2302Part17.paid2188
  · exact Aux211LightWAt1908t2302Part17.paid2190
  · exact Aux211LightWAt1908t2302Part17.paid2192
  · exact Aux211LightWAt1908t2302Part17.paid2194
  · exact Aux211LightWAt1908t2302Part18.paid2196
  · exact Aux211LightWAt1908t2302Part18.paid2198
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part18.paid2200
  · exact Aux211LightWAt1908t2302Part18.paid2202
  · exact Aux211LightWAt1908t2302Part18.paid2204
  · exact Aux211LightWAt1908t2302Part18.paid2206
  · exact Aux211LightWAt1908t2302Part18.paid2208
  · exact Aux211LightWAt1908t2302Part18.paid2210
  · exact Aux211LightWAt1908t2302Part19.paid2212
  · exact Aux211LightWAt1908t2302Part19.paid2214
  · exact Aux211LightWAt1908t2302Part19.paid2216
  · exact Aux211LightWAt1908t2302Part19.paid2218
  · exact Aux211LightWAt1908t2302Part19.paid2220
  · exact Aux211LightWAt1908t2302Part19.paid2222
  · exact Aux211LightWAt1908t2302Part19.paid2224
  · exact Aux211LightWAt1908t2302Part19.paid2226
  · exact Aux211LightWAt1908t2302Part20.paid2228
  · exact Aux211LightWAt1908t2302Part20.paid2230
  · exact Aux211LightWAt1908t2302Part20.paid2232
  · exact Aux211LightWAt1908t2302Part20.paid2234
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part20.paid2236
  · exact Aux211LightWAt1908t2302Part20.paid2238
  · exact Aux211LightWAt1908t2302Part20.paid2240
  · exact Aux211LightWAt1908t2302Part20.paid2242
  · exact Aux211LightWAt1908t2302Part21.paid2244
  · exact Aux211LightWAt1908t2302Part21.paid2246
  · exact Aux211LightWAt1908t2302Part21.paid2248
  · exact Aux211LightWAt1908t2302Part21.paid2250
  · exact Aux211LightWAt1908t2302Part21.paid2252
  · exact Aux211LightWAt1908t2302Part21.paid2254
  · exact Aux211LightWAt1908t2302Part21.paid2256
  · exact Aux211LightWAt1908t2302Part21.paid2258
  · exact Aux211LightWAt1908t2302Part22.paid2260
  · exact Aux211LightWAt1908t2302Part22.paid2262
  · exact Aux211LightWAt1908t2302Part22.paid2264
  · exact Aux211LightWAt1908t2302Part22.paid2266
  · exact Aux211LightWAt1908t2302Part22.paid2268
  · exact Aux211LightWAt1908t2302Part22.paid2270
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 610) :
    PrimeHeightJob Aux211.row Aux211.job (Aux211.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux211LightWAt1908t2302Part22.paid2272
  · exact Aux211LightWAt1908t2302Part22.paid2274
  · exact Aux211LightWAt1908t2302Part23.paid2276
  · exact Aux211LightWAt1908t2302Part23.paid2278
  · exact Aux211LightWAt1908t2302Part23.paid2280
  · exact Aux211LightWAt1908t2302Part23.paid2282
  · exact Aux211LightWAt1908t2302Part23.paid2284
  · exact Aux211LightWAt1908t2302Part23.paid2286
  · exact Aux211LightWAt1908t2302Part23.paid2288
  · exact Aux211LightWAt1908t2302Part23.paid2290
  · exact Aux211LightWAt1908t2302Part24.paid2292
  · exact Aux211LightWAt1908t2302Part24.paid2294
  · exact Aux211LightWAt1908t2302Part24.paid2296
  · exact Aux211LightWAt1908t2302Part24.paid2298
  · exact Aux211LightWAt1908t2302Part24.paid2300
  · exact Aux211LightWAt1908t2302Part24.paid2302
end ClosedCusp.Aux211Funding
end

-- SmoothPrices.MiddleAux.R211.Complete
section
namespace ClosedCusp.Aux211Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux211
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=610 := by decide +kernel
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
    exact block594 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row CutRow26At7Over125Curve13Over10.gain :=
  Aux211.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow26At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow26At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (212:ℚ) at ht
  have e : 212=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux211Funding
namespace ClosedCusp.Aux211Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 211 212 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux211Funding
end
