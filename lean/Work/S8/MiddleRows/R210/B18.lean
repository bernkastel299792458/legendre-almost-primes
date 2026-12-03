import S8.MiddleRows.R210.B00
import S8.MiddleRows.R210.B13
import S8.MiddleRows.R210.B14
import S8.MiddleRows.R210.B15
import S8.MiddleRows.R210.B16
import S8.MiddleRows.R210.B17
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R210.Wheel01
section
section
namespace ClosedCusp.Aux210LightWAt1908t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window210To211Span6Stop780 Aux210WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(94,15357),(114,15403),(137,15455),(134,15519),(137,15586),(154,15651),(188,15725),(188,15811),(205,15907),(205,16000),(250,16103),(267,16212),(284,16339),(322,16474),(351,16615),(0,16786)]
private def C2020p0 := absTableU 4 30295 C2020p0q
private theorem C2020p0Bound : p449.wheel.CapTable C2020p0 := QuotientTable.certify_fast p449 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book449 30295 C2020p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered449 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(384,16964),(115,17144),(0,17199)]
private def C2020p1 := absTableU 4 33713 C2020p1q
private theorem C2020p1Bound : p449.wheel.CapTable C2020p1 := QuotientTable.certify_fast p449 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book449 33713 C2020p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered449 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++C2020p1)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1286496449963000000 256621000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p449.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound C2020p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(182,14303),(213,14349),(231,14395),(249,14448),(250,14507),(305,14568),(318,14635),(336,14714),(379,14796),(385,14881),(450,14974),(484,15073),(495,15190),(496,15314),(571,15426),(0,15567)]
private def C2022p0 := absTableU 2 56401 C2022p0q
private theorem C2022p0Bound : p449.wheel.CapTable C2022p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 56401 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(710,15710),(632,15870),(0,16036)]
private def C2022p1 := absTableU 2 62380 C2022p1q
private theorem C2022p1Bound : p449.wheel.CapTable C2022p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 62380 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++C2022p1)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1277353340854000000 256038000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p449.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound C2022p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(167,13376),(148,13416),(312,13457),(237,13513),(308,13581),(299,13649),(349,13726),(354,13809),(377,13900),(433,13990),(487,14087),(516,14197),(492,14323),(572,14440),(646,14576),(0,14724)]
private def C2024p0 := absTableU 2 52506 C2024p0q
private theorem C2024p0Bound : p449.wheel.CapTable C2024p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 52506 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(432,14892),(0,14991)]
private def C2024p1 := absTableU 2 58911 C2024p1q
private theorem C2024p1Bound : p449.wheel.CapTable C2024p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 58911 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++C2024p1)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1275324623058000000 255458000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p449.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound C2024p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(125,12534),(170,12558),(199,12595),(192,12641),(220,12685),(264,12741),(305,12796),(326,12868),(356,12945),(361,13030),(389,13120),(392,13213),(432,13311),(526,13413),(481,13528),(0,13648)]
private def C2026p0 := absTableU 2 48919 C2026p0q
private theorem C2026p0Bound : p449.wheel.CapTable C2026p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 48919 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(536,13787),(499,13919),(0,14034)]
private def C2026p1 := absTableU 2 54228 C2026p1q
private theorem C2026p1Bound : p449.wheel.CapTable C2026p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 54228 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++C2026p1)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1271409148225000000 254879000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p449.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound C2026p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(164,11737),(207,11774),(193,11824),(229,11868),(235,11927),(245,11985),(238,12042),(285,12105),(328,12170),(338,12247),(348,12330),(394,12416),(418,12509),(487,12606),(513,12714),(0,12839)]
private def C2028p0 := absTableU 2 45618 C2028p0q
private theorem C2028p0Bound : p449.wheel.CapTable C2028p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 45618 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(509,12962),(170,13081),(0,13125)]
private def C2028p1 := absTableU 2 50785 C2028p1q
private theorem C2028p1Bound : p449.wheel.CapTable C2028p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 50785 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++C2028p1)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1269056167622000000 254302000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p449.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound C2028p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(176,10992),(166,11038),(207,11077),(224,11128),(230,11181),(232,11238),(269,11292),(290,11360),(320,11431),(350,11505),(398,11590),(411,11682),(451,11779),(465,11888),(500,12008),(0,12127)]
private def C2030p0 := absTableU 2 42526 C2030p0q
private theorem C2030p0Bound : p449.wheel.CapTable C2030p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 42526 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(157,12254),(0,12292)]
private def C2030p1 := absTableU 2 47770 C2030p1q
private theorem C2030p1Bound : p449.wheel.CapTable C2030p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 47770 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++C2030p1)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1266393115747000000 253726000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p449.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound C2030p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(155,10285),(122,10329),(170,10360),(209,10401),(237,10446),(235,10502),(246,10564),(259,10623),(272,10689),(333,10757),(316,10829),(363,10915),(382,10998),(421,11093),(438,11191),(0,11298)]
private def C2032p0 := absTableU 2 39612 C2032p0q
private theorem C2032p0Bound : p449.wheel.CapTable C2032p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 39612 C2032p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(437,11399),(0,11505)]
private def C2032p1 := absTableU 2 44196 C2032p1q
private theorem C2032p1Bound : p449.wheel.CapTable C2032p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 44196 C2032p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := (C2032p0++C2032p1)
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1262928673809000000 253152000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p449.wheel.CapTable C2032 := (PhysicalCap.append C2032p0Bound C2032p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(144,9632),(144,9665),(166,9701),(211,9737),(229,9785),(209,9841),(238,9900),(252,9955),(270,10020),(326,10085),(346,10154),(348,10239),(380,10330),(428,10418),(445,10519),(0,10634)]
private def C2034p0 := absTableU 2 36876 C2034p0q
private theorem C2034p0Bound : p449.wheel.CapTable C2034p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 36876 C2034p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(135,10731),(0,10766)]
private def C2034p1 := absTableU 2 41430 C2034p1q
private theorem C2034p1Bound : p449.wheel.CapTable C2034p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 41430 C2034p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := (C2034p0++C2034p1)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1260153061507000000 252580000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p449.wheel.CapTable C2034 := (PhysicalCap.append C2034p0Bound C2034p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2034 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux210LightWAt1908t2302Part7
end
section
namespace ClosedCusp.Aux210LightWAt1908t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window210To211Span6Stop780 Aux210WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2036
private def C2036p0q : List (ℕ×ℕ) := [(130,9021),(145,9052),(160,9085),(172,9126),(177,9169),(210,9214),(235,9260),(233,9315),(262,9375),(296,9441),(309,9509),(350,9588),(370,9669),(423,9754),(389,9860),(0,9958)]
private def C2036p0 := absTableU 2 34360 C2036p0q
private theorem C2036p0Bound : p449.wheel.CapTable C2036p0 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 34360 C2036p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
private def C2036p1q : List (ℕ×ℕ) := [(37,10065),(0,10076)]
private def C2036p1 := absTableU 2 38671 C2036p1q
private theorem C2036p1Bound : p449.wheel.CapTable C2036p1 := QuotientTable.certify_fast p449 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book449 38671 C2036p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered449 (by decide +kernel)
def C2036 : List (ℕ×ℕ) := (C2036p0++C2036p1)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1257287147122000000 252010000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p449.wheel.CapTable C2036 := (PhysicalCap.append C2036p0Bound C2036p1Bound)
  exact RowWheel.cap_paid (domain:=p449.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
private def C2038p0q : List (ℕ×ℕ) := [(133,8441),(121,8471),(146,8500),(171,8539),(163,8577),(193,8623),(213,8667),(250,8718),(222,8775),(260,8841),(233,8896),(276,8966),(291,9031),(324,9101),(347,9180),(0,9261)]
private def C2038p0 := absTableU 2 32000 C2038p0q
private theorem C2038p0Bound : p113.wheel.CapTable C2038p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32000 C2038p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2038p1q : List (ℕ×ℕ) := [(302,9356),(0,9434)]
private def C2038p1 := absTableU 2 35745 C2038p1q
private theorem C2038p1Bound : p113.wheel.CapTable C2038p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35745 C2038p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2038 : List (ℕ×ℕ) := (C2038p0++C2038p1)
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1253748055257000000 251441000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p113.wheel.CapTable C2038 := (PhysicalCap.append C2038p0Bound C2038p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
private def C2040p0q : List (ℕ×ℕ) := [(111,7887),(102,7917),(137,7937),(128,7973),(161,8009),(180,8047),(172,8087),(222,8138),(232,8182),(242,8244),(256,8306),(260,8369),(289,8438),(326,8508),(355,8585),(0,8672)]
private def C2040p0 := absTableU 2 29773 C2040p0q
private theorem C2040p0Bound : p113.wheel.CapTable C2040p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29773 C2040p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2040p1q : List (ℕ×ℕ) := [(213,8767),(0,8822)]
private def C2040p1 := absTableU 2 33356 C2040p1q
private theorem C2040p1Bound : p113.wheel.CapTable C2040p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33356 C2040p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2040 : List (ℕ×ℕ) := (C2040p0++C2040p1)
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1250197910645000000 250875000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p113.wheel.CapTable C2040 := (PhysicalCap.append C2040p0Bound C2040p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl .leaf job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(72,7391),(12,7409),(51,7412),(6,7428),(24,7429),(63,7433),(18,7445),(22,7449),(55,7454),(14,7469),(0,7471),(13,7472),(68,7476),(12,7495),(2,7496),(17,7497),(10,7498),(38,7501),(4,7517),(15,7518),(2,7519),(11,7521),(5,7523),(35,7525),(2,7535),(8,7536),(3,7538),(47,7540),(5,7550),(16,7551),(2,7555),(4,7556),(17,7557),(3,7561),(18,7562),(26,7568),(13,7574),(5,7579),(1,7580),(1,7581),(1,7582),(14,7584),(30,7588),(2,7595),(1,7597),(4,7598),(6,7601),(0,7603),(10,7604),(3,7605),(23,7607),(5,7610),(8,7612),(1,7613),(2,7614),(29,7615),(9,7619),(1,7623),(8,7624),(12,7627),(2,7631),(2,7632),(1,7633),(7,7634),(1,7637),(4,7639),(0,7641),(13,7642),(12,7645),(7,7647),(4,7648),(9,7649),(5,7651),(14,7653),(12,7656),(3,7661),(30,7662),(10,7664),(6,7665),(0,7666),(1,7667),(6,7669),(7,7671),(27,7673),(7,7681),(10,7683),(6,7685),(0,7688),(2,7689),(8,7690),(1,7692),(3,7693),(29,7695),(7,7699),(2,7701),(3,7702),(1,7704),(3,7705),(4,7706),(15,7707),(6,7710),(11,7713),(5,7715),(3,7717),(5,7719),(16,7720),(7,7722),(1,7723),(9,7724),(16,7726),(2,7731),(3,7733),(28,7735),(5,7736),(5,7738),(6,7740),(11,7744),(1,7747),(14,7748),(1,7752),(6,7754),(0,7756),(3,7757),(11,7758),(10,7761),(22,7763),(10,7765),(1,7766),(14,7768),(5,7770),(16,7772),(3,7781),(5,7783),(10,7784),(6,7786),(1,7788),(6,7789),(14,7791),(33,7795),(4,7801),(6,7802),(13,7803),(7,7805),(0,7807),(4,7808),(0,7809),(14,7810),(2,7816),(37,7819),(2,7826),(6,7828),(5,7829),(1,7830),(33,7831),(30,7836),(1,7843),(5,7844),(14,7848),(4,7849),(9,7850),(8,7852),(19,7854),(2,7857),(27,7859),(1,7866),(11,7867),(7,7870),(21,7873),(7,7879),(3,7880),(39,7882),(7,7892),(2,7894),(11,7896),(0,7898),(1,7899),(14,7900),(32,7902),(4,7910),(13,7912),(1,7916),(9,7917),(10,7920),(2,7923),(8,7924),(32,7926),(23,7932),(8,7934),(6,7937),(13,7938),(4,7940),(5,7942),(1,7944),(34,7945),(2,7952),(19,7954),(9,7959),(13,7964),(22,7966),(5,7972),(16,7974),(2,7976),(6,7978),(16,7980),(14,7985),(7,7990),(31,7993),(7,7999),(16,8000),(9,8007),(28,8012),(3,8017),(6,8018),(12,8019),(12,8022),(2,8025),(56,8026),(12,8040),(4,8042),(33,8043),(32,8055),(4,8058),(5,8060),(14,8061),(2,8063),(18,8064),(43,8067),(15,8081),(58,8085),(1,8104),(9,8105),(26,8108),(8,8116),(17,8119),(5,8121),(63,8123),(25,8140),(0,8148),(70,8149),(15,8159),(82,8163),(48,8182),(7,8189),(40,8191),(33,8200),(64,8210),(99,8227),(0,8253)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(72,7391),(12,7409),(51,7412),(6,7428),(24,7429),(63,7433),(18,7445),(22,7449),(55,7454),(14,7469),(0,7471),(13,7472),(68,7476),(12,7495),(2,7496),(17,7497)]
private def wheel2042At0Caps := absTableU 2 27745 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27745 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(10,7498),(38,7501),(4,7517),(15,7518),(2,7519),(11,7521),(5,7523),(35,7525),(2,7535),(8,7536),(3,7538),(47,7540),(5,7550),(16,7551),(2,7555),(4,7556)]
private def wheel2042At16Caps := absTableU 2 28210 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28210 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(17,7557),(3,7561),(18,7562),(26,7568),(13,7574),(5,7579),(1,7580),(1,7581),(1,7582),(14,7584),(30,7588),(2,7595),(1,7597),(4,7598),(6,7601),(0,7603)]
private def wheel2042At32Caps := absTableU 2 28433 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28433 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(10,7604),(3,7605),(23,7607),(5,7610),(8,7612),(1,7613),(2,7614),(29,7615),(9,7619),(1,7623),(8,7624),(12,7627),(2,7631),(2,7632),(1,7633),(7,7634)]
private def wheel2042At48Caps := absTableU 2 28591 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28591 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(1,7637),(4,7639),(0,7641),(13,7642),(12,7645),(7,7647),(4,7648),(9,7649),(5,7651),(14,7653),(12,7656),(3,7661),(30,7662),(10,7664),(6,7665),(0,7666)]
private def wheel2042At64Caps := absTableU 2 28730 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28730 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(1,7667),(6,7669),(7,7671),(27,7673),(7,7681),(10,7683),(6,7685),(0,7688),(2,7689),(8,7690),(1,7692),(3,7693),(29,7695),(7,7699),(2,7701),(3,7702)]
private def wheel2042At80Caps := absTableU 2 28876 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28876 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(1,7704),(3,7705),(4,7706),(15,7707),(6,7710),(11,7713),(5,7715),(3,7717),(5,7719),(16,7720),(7,7722),(1,7723),(9,7724),(16,7726),(2,7731),(3,7733)]
private def wheel2042At96Caps := absTableU 2 29011 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29011 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(28,7735),(5,7736),(5,7738),(6,7740),(11,7744),(1,7747),(14,7748),(1,7752),(6,7754),(0,7756),(3,7757),(11,7758),(10,7761),(22,7763),(10,7765),(1,7766)]
private def wheel2042At112Caps := absTableU 2 29134 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29134 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(14,7768),(5,7770),(16,7772),(3,7781),(5,7783),(10,7784),(6,7786),(1,7788),(6,7789),(14,7791),(33,7795),(4,7801),(6,7802),(13,7803),(7,7805),(0,7807)]
private def wheel2042At128Caps := absTableU 2 29284 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29284 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(4,7808),(0,7809),(14,7810),(2,7816),(37,7819),(2,7826),(6,7828),(5,7829),(1,7830),(33,7831),(30,7836),(1,7843),(5,7844),(14,7848),(4,7849),(9,7850)]
private def wheel2042At144Caps := absTableU 2 29443 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29443 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(8,7852),(19,7854),(2,7857),(27,7859),(1,7866),(11,7867),(7,7870),(21,7873),(7,7879),(3,7880),(39,7882),(7,7892),(2,7894),(11,7896),(0,7898),(1,7899)]
private def wheel2042At160Caps := absTableU 2 29626 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29626 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(14,7900),(32,7902),(4,7910),(13,7912),(1,7916),(9,7917),(10,7920),(2,7923),(8,7924),(32,7926),(23,7932),(8,7934),(6,7937),(13,7938),(4,7940),(5,7942)]
private def wheel2042At176Caps := absTableU 2 29808 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29808 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(1,7944),(34,7945),(2,7952),(19,7954),(9,7959),(13,7964),(22,7966),(5,7972),(16,7974),(2,7976),(6,7978),(16,7980),(14,7985),(7,7990),(31,7993),(7,7999)]
private def wheel2042At192Caps := absTableU 2 30008 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30008 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(16,8000),(9,8007),(28,8012),(3,8017),(6,8018),(12,8019),(12,8022),(2,8025),(56,8026),(12,8040),(4,8042),(33,8043),(32,8055),(4,8058),(5,8060),(14,8061)]
private def wheel2042At208Caps := absTableU 2 30228 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30228 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(2,8063),(18,8064),(43,8067),(15,8081),(58,8085),(1,8104),(9,8105),(26,8108),(8,8116),(17,8119),(5,8121),(63,8123),(25,8140),(0,8148),(70,8149),(15,8159)]
private def wheel2042At224Caps := absTableU 2 30492 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30492 wheel2042At224Qs (by decide +kernel)
private def wheel2042At240Qs : List (ℕ×ℕ) := [(82,8163),(48,8182),(7,8189),(40,8191),(33,8200),(64,8210),(99,8227),(0,8253)]
private def wheel2042At240Caps := absTableU 2 30883 wheel2042At240Qs
private theorem wheel2042At240 : p109.wheel.CapTable wheel2042At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30883 wheel2042At240Qs (by decide +kernel)
def C2042 : List (ℕ×ℕ) := [wheel2042At0Caps,wheel2042At16Caps,wheel2042At32Caps,wheel2042At48Caps,wheel2042At64Caps,wheel2042At80Caps,wheel2042At96Caps,wheel2042At112Caps,wheel2042At128Caps,wheel2042At144Caps,wheel2042At160Caps,wheel2042At176Caps,wheel2042At192Caps,wheel2042At208Caps,wheel2042At224Caps,wheel2042At240Caps].flatten
private theorem caps2042 : p109.wheel.CapTable C2042 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1240091619170000000 250309000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(74,6924),(5,6941),(68,6944),(4,6961),(3,6962),(89,6964),(14,6980),(0,6983),(80,6984),(10,7003),(5,7004),(17,7006),(33,7012),(11,7023),(22,7026),(14,7033),(26,7037),(0,7042),(14,7044),(34,7048),(3,7056),(8,7058),(5,7061),(9,7063),(12,7064),(19,7069),(9,7074),(14,7078),(5,7081),(9,7082),(38,7084),(2,7090),(1,7091),(1,7093),(36,7094),(5,7098),(6,7102),(24,7104),(16,7111),(10,7115),(8,7117),(3,7120),(14,7122),(6,7124),(12,7125),(9,7128),(1,7133),(31,7134),(2,7139),(3,7140),(6,7141),(0,7143),(4,7144),(32,7146),(1,7156),(12,7157),(2,7160),(2,7162),(1,7163),(6,7164),(4,7165),(27,7167),(4,7174),(8,7176),(8,7177),(11,7179),(3,7182),(10,7184),(1,7185),(15,7186),(9,7190),(13,7193),(2,7196),(3,7197),(1,7198),(3,7199),(1,7201),(27,7202),(1,7203),(0,7204),(8,7205),(1,7208),(0,7209),(1,7211),(5,7212),(6,7215),(23,7216),(4,7218),(5,7220),(5,7222),(8,7224),(5,7226),(3,7229),(1,7230),(15,7231),(1,7234),(1,7235),(4,7237),(3,7239),(5,7240),(6,7242),(3,7243),(4,7244),(8,7247),(14,7248),(11,7249),(0,7251),(14,7252),(17,7254),(20,7257),(4,7262),(0,7263),(2,7264),(10,7265),(2,7268),(0,7269),(7,7270),(29,7274),(2,7278),(5,7279),(1,7280),(10,7281),(3,7282),(21,7283),(2,7288),(23,7290),(14,7295),(14,7300),(10,7302),(12,7305),(14,7308),(8,7311),(0,7314),(13,7316),(15,7320),(4,7324),(8,7325),(33,7329),(22,7335),(3,7342),(2,7344),(4,7345),(8,7347),(2,7350),(2,7351),(5,7352),(6,7355),(52,7356),(0,7365),(30,7366),(10,7372),(14,7373),(29,7375),(1,7382),(12,7383),(7,7387),(8,7390),(9,7393),(5,7394),(1,7398),(23,7399),(0,7403),(24,7404),(35,7409),(5,7416),(6,7419),(2,7422),(5,7423),(16,7426),(11,7430),(14,7432),(2,7435),(9,7437),(8,7439),(26,7440),(5,7443),(19,7444),(12,7448),(22,7451),(13,7457),(12,7461),(15,7464),(2,7468),(30,7469),(2,7477),(7,7478),(26,7481),(9,7486),(7,7488),(43,7490),(30,7498),(5,7509),(9,7511),(28,7515),(13,7521),(1,7524),(9,7524),(17,7528),(2,7532),(55,7534),(40,7547),(22,7556),(22,7561),(0,7568),(1,7569),(25,7570),(0,7575),(16,7576),(45,7580),(34,7594),(42,7605),(11,7613),(32,7618),(20,7623),(5,7630),(30,7632),(39,7645),(24,7651),(25,7658),(53,7664),(36,7673),(79,7684),(11,7703),(91,7707),(0,7728)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(74,6924),(5,6941),(68,6944),(4,6961),(3,6962),(89,6964),(14,6980),(0,6983),(80,6984),(10,7003),(5,7004),(17,7006),(33,7012),(11,7023),(22,7026),(14,7033)]
private def wheel2044At0Caps := absTableU 2 25848 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25848 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(26,7037),(0,7042),(14,7044),(34,7048),(3,7056),(8,7058),(5,7061),(9,7063),(12,7064),(19,7069),(9,7074),(14,7078),(5,7081),(9,7082),(38,7084),(2,7090)]
private def wheel2044At16Caps := absTableU 2 26313 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26313 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(1,7091),(1,7093),(36,7094),(5,7098),(6,7102),(24,7104),(16,7111),(10,7115),(8,7117),(3,7120),(14,7122),(6,7124),(12,7125),(9,7128),(1,7133),(31,7134)]
private def wheel2044At32Caps := absTableU 2 26536 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26536 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(2,7139),(3,7140),(6,7141),(0,7143),(4,7144),(32,7146),(1,7156),(12,7157),(2,7160),(2,7162),(1,7163),(6,7164),(4,7165),(27,7167),(4,7174),(8,7176)]
private def wheel2044At48Caps := absTableU 2 26735 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26735 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(8,7177),(11,7179),(3,7182),(10,7184),(1,7185),(15,7186),(9,7190),(13,7193),(2,7196),(3,7197),(1,7198),(3,7199),(1,7201),(27,7202),(1,7203),(0,7204)]
private def wheel2044At64Caps := absTableU 2 26865 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26865 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(8,7205),(1,7208),(0,7209),(1,7211),(5,7212),(6,7215),(23,7216),(4,7218),(5,7220),(5,7222),(8,7224),(5,7226),(3,7229),(1,7230),(15,7231),(1,7234)]
private def wheel2044At80Caps := absTableU 2 26989 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26989 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(1,7235),(4,7237),(3,7239),(5,7240),(6,7242),(3,7243),(4,7244),(8,7247),(14,7248),(11,7249),(0,7251),(14,7252),(17,7254),(20,7257),(4,7262),(0,7263)]
private def wheel2044At96Caps := absTableU 2 27096 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27096 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(2,7264),(10,7265),(2,7268),(0,7269),(7,7270),(29,7274),(2,7278),(5,7279),(1,7280),(10,7281),(3,7282),(21,7283),(2,7288),(23,7290),(14,7295),(14,7300)]
private def wheel2044At112Caps := absTableU 2 27226 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27226 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(10,7302),(12,7305),(14,7308),(8,7311),(0,7314),(13,7316),(15,7320),(4,7324),(8,7325),(33,7329),(22,7335),(3,7342),(2,7344),(4,7345),(8,7347),(2,7350)]
private def wheel2044At128Caps := absTableU 2 27387 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27387 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(2,7351),(5,7352),(6,7355),(52,7356),(0,7365),(30,7366),(10,7372),(14,7373),(29,7375),(1,7382),(12,7383),(7,7387),(8,7390),(9,7393),(5,7394),(1,7398)]
private def wheel2044At144Caps := absTableU 2 27561 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27561 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(23,7399),(0,7403),(24,7404),(35,7409),(5,7416),(6,7419),(2,7422),(5,7423),(16,7426),(11,7430),(14,7432),(2,7435),(9,7437),(8,7439),(26,7440),(5,7443)]
private def wheel2044At160Caps := absTableU 2 27768 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27768 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(19,7444),(12,7448),(22,7451),(13,7457),(12,7461),(15,7464),(2,7468),(30,7469),(2,7477),(7,7478),(26,7481),(9,7486),(7,7488),(43,7490),(30,7498),(5,7509)]
private def wheel2044At176Caps := absTableU 2 27975 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27975 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(9,7511),(28,7515),(13,7521),(1,7524),(9,7524),(17,7528),(2,7532),(55,7534),(40,7547),(22,7556),(22,7561),(0,7568),(1,7569),(25,7570),(0,7575),(16,7576)]
private def wheel2044At192Caps := absTableU 2 28245 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28245 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(45,7580),(34,7594),(42,7605),(11,7613),(32,7618),(20,7623),(5,7630),(30,7632),(39,7645),(24,7651),(25,7658),(53,7664),(36,7673),(79,7684),(11,7703),(91,7707)]
private def wheel2044At208Caps := absTableU 2 28521 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28521 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(0,7728)]
private def wheel2044At224Caps := absTableU 2 29114 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29114 wheel2044At224Qs (by decide +kernel)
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
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1237667512551000000 249746000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(57,6484),(24,6503),(43,6509),(10,6521),(21,6522),(34,6531),(25,6539),(20,6544),(23,6552),(10,6555),(2,6557),(41,6558),(33,6566),(1,6574),(1,6575),(13,6576),(52,6579),(2,6594),(0,6595),(10,6596),(0,6598),(20,6599),(1,6605),(16,6606),(1,6613),(1,6614),(45,6615),(4,6620),(15,6622),(3,6626),(9,6627),(9,6630),(2,6632),(38,6634),(1,6644),(11,6645),(0,6647),(10,6648),(5,6649),(3,6651),(19,6652),(23,6658),(12,6662),(7,6665),(3,6667),(1,6668),(1,6669),(20,6670),(9,6674),(45,6676),(13,6684),(0,6685),(2,6687),(7,6689),(18,6692),(14,6697),(13,6701),(2,6704),(2,6705),(9,6707),(3,6709),(6,6710),(3,6712),(25,6714),(5,6720),(19,6724),(9,6726),(7,6728),(4,6730),(6,6732),(1,6735),(16,6736),(3,6737),(10,6739),(2,6741),(9,6742),(12,6745),(14,6749),(7,6755),(1,6758),(2,6760),(11,6761),(0,6764),(1,6765),(9,6767),(6,6769),(1,6771),(10,6772),(11,6773),(0,6775),(10,6776),(2,6780),(3,6781),(19,6782),(3,6786),(1,6787),(19,6788),(0,6791),(0,6792),(4,6793),(5,6794),(8,6796),(3,6798),(4,6800),(3,6802),(5,6803),(13,6805),(0,6808),(4,6809),(3,6811),(6,6813),(10,6814),(0,6816),(12,6817),(0,6819),(8,6820),(4,6822),(0,6823),(1,6824),(2,6825),(3,6826),(7,6827),(14,6829),(8,6834),(2,6836),(2,6837),(1,6838),(1,6839),(17,6840),(2,6845),(4,6846),(11,6848),(2,6851),(2,6853),(1,6854),(15,6855),(8,6856),(8,6858),(6,6860),(1,6861),(23,6862),(22,6864),(2,6866),(6,6868),(0,6869),(0,6870),(16,6871),(8,6874),(11,6875),(10,6878),(17,6879),(5,6884),(18,6886),(1,6889),(3,6890),(10,6891),(11,6893),(0,6897),(5,6898),(13,6903),(11,6905),(3,6909),(4,6911),(9,6913),(20,6918),(11,6920),(16,6921),(6,6924),(10,6925),(12,6927),(19,6930),(0,6935),(5,6936),(22,6938),(17,6944),(5,6948),(12,6949),(11,6951),(5,6954),(0,6957),(0,6958),(18,6959),(5,6963),(16,6965),(0,6967),(26,6968),(38,6974),(15,6979),(0,6983),(0,6983),(4,6984),(17,6985),(16,6990),(37,6996),(1,7001),(0,7002),(28,7003),(32,7010),(1,7021),(16,7022),(16,7026),(3,7030),(1,7032),(29,7033),(8,7040),(5,7041),(14,7045),(0,7049),(40,7049),(3,7059),(35,7061),(19,7071),(23,7076),(31,7082),(6,7086),(12,7088),(10,7091),(27,7095),(4,7097),(26,7100),(7,7107),(36,7111),(37,7120),(10,7128),(48,7133),(9,7144),(13,7148),(1,7153),(81,7153),(63,7177),(20,7191),(84,7196),(81,7217),(2,7241),(0,7242)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(57,6484),(24,6503),(43,6509),(10,6521),(21,6522),(34,6531),(25,6539),(20,6544),(23,6552),(10,6555),(2,6557),(41,6558),(33,6566),(1,6574),(1,6575),(13,6576)]
private def wheel2046At0Caps := absTableU 2 24110 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24110 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(52,6579),(2,6594),(0,6595),(10,6596),(0,6598),(20,6599),(1,6605),(16,6606),(1,6613),(1,6614),(45,6615),(4,6620),(15,6622),(3,6626),(9,6627),(9,6630)]
private def wheel2046At16Caps := absTableU 2 24484 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24484 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(2,6632),(38,6634),(1,6644),(11,6645),(0,6647),(10,6648),(5,6649),(3,6651),(19,6652),(23,6658),(12,6662),(7,6665),(3,6667),(1,6668),(1,6669),(20,6670)]
private def wheel2046At32Caps := absTableU 2 24688 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24688 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(9,6674),(45,6676),(13,6684),(0,6685),(2,6687),(7,6689),(18,6692),(14,6697),(13,6701),(2,6704),(2,6705),(9,6707),(3,6709),(6,6710),(3,6712),(25,6714)]
private def wheel2046At48Caps := absTableU 2 24860 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24860 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(5,6720),(19,6724),(9,6726),(7,6728),(4,6730),(6,6732),(1,6735),(16,6736),(3,6737),(10,6739),(2,6741),(9,6742),(12,6745),(14,6749),(7,6755),(1,6758)]
private def wheel2046At64Caps := absTableU 2 25047 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25047 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(2,6760),(11,6761),(0,6764),(1,6765),(9,6767),(6,6769),(1,6771),(10,6772),(11,6773),(0,6775),(10,6776),(2,6780),(3,6781),(19,6782),(3,6786),(1,6787)]
private def wheel2046At80Caps := absTableU 2 25188 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25188 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(19,6788),(0,6791),(0,6792),(4,6793),(5,6794),(8,6796),(3,6798),(4,6800),(3,6802),(5,6803),(13,6805),(0,6808),(4,6809),(3,6811),(6,6813),(10,6814)]
private def wheel2046At96Caps := absTableU 2 25293 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25293 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(0,6816),(12,6817),(0,6819),(8,6820),(4,6822),(0,6823),(1,6824),(2,6825),(3,6826),(7,6827),(14,6829),(8,6834),(2,6836),(2,6837),(1,6838),(1,6839)]
private def wheel2046At112Caps := absTableU 2 25396 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25396 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(17,6840),(2,6845),(4,6846),(11,6848),(2,6851),(2,6853),(1,6854),(15,6855),(8,6856),(8,6858),(6,6860),(1,6861),(23,6862),(22,6864),(2,6866),(6,6868)]
private def wheel2046At128Caps := absTableU 2 25477 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25477 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(0,6869),(0,6870),(16,6871),(8,6874),(11,6875),(10,6878),(17,6879),(5,6884),(18,6886),(1,6889),(3,6890),(10,6891),(11,6893),(0,6897),(5,6898),(13,6903)]
private def wheel2046At144Caps := absTableU 2 25623 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25623 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(11,6905),(3,6909),(4,6911),(9,6913),(20,6918),(11,6920),(16,6921),(6,6924),(10,6925),(12,6927),(19,6930),(0,6935),(5,6936),(22,6938),(17,6944),(5,6948)]
private def wheel2046At160Caps := absTableU 2 25767 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25767 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(12,6949),(11,6951),(5,6954),(0,6957),(0,6958),(18,6959),(5,6963),(16,6965),(0,6967),(26,6968),(38,6974),(15,6979),(0,6983),(0,6983),(4,6984),(17,6985)]
private def wheel2046At176Caps := absTableU 2 25953 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25953 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(16,6990),(37,6996),(1,7001),(0,7002),(28,7003),(32,7010),(1,7021),(16,7022),(16,7026),(3,7030),(1,7032),(29,7033),(8,7040),(5,7041),(14,7045),(0,7049)]
private def wheel2046At192Caps := absTableU 2 26136 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26136 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(40,7049),(3,7059),(35,7061),(19,7071),(23,7076),(31,7082),(6,7086),(12,7088),(10,7091),(27,7095),(4,7097),(26,7100),(7,7107),(36,7111),(37,7120),(10,7128)]
private def wheel2046At208Caps := absTableU 2 26359 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26359 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(48,7133),(9,7144),(13,7148),(1,7153),(81,7153),(63,7177),(20,7191),(84,7196),(81,7217),(2,7241),(0,7242)]
private def wheel2046At224Caps := absTableU 2 26701 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26701 wheel2046At224Qs (by decide +kernel)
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
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1234576679294000000 249184000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(63,6066),(4,6081),(45,6083),(19,6098),(42,6100),(4,6110),(3,6112),(19,6114),(33,6117),(10,6128),(0,6131),(25,6132),(20,6135),(3,6143),(5,6144),(6,6145),(22,6149),(18,6152),(0,6158),(2,6159),(3,6160),(7,6163),(5,6164),(18,6167),(14,6169),(1,6172),(2,6173),(1,6174),(9,6175),(30,6179),(7,6184),(3,6186),(8,6187),(2,6189),(11,6191),(24,6196),(1,6199),(5,6200),(4,6201),(11,6203),(0,6207),(14,6209),(19,6212),(2,6214),(11,6215),(2,6218),(5,6219),(3,6221),(6,6223),(6,6224),(2,6226),(11,6227),(30,6230),(2,6236),(0,6238),(1,6239),(10,6240),(8,6244),(2,6246),(1,6247),(10,6248),(1,6250),(21,6252),(1,6254),(0,6256),(17,6257),(1,6260),(2,6261),(11,6262),(0,6263),(1,6264),(24,6265),(1,6267),(21,6268),(2,6272),(1,6273),(2,6274),(1,6275),(4,6276),(1,6278),(12,6279),(22,6281),(4,6285),(11,6286),(1,6288),(2,6290),(2,6291),(7,6292),(2,6295),(5,6296),(9,6298),(2,6301),(4,6302),(4,6303),(1,6305),(7,6306),(9,6309),(2,6310),(10,6311),(5,6314),(0,6316),(26,6317),(7,6318),(2,6320),(14,6321),(2,6323),(2,6325),(2,6326),(0,6327),(5,6328),(19,6329),(0,6333),(5,6334),(7,6335),(11,6337),(3,6340),(13,6343),(5,6345),(2,6347),(0,6348),(4,6349),(21,6351),(5,6353),(10,6355),(3,6358),(1,6360),(1,6361),(0,6362),(2,6363),(8,6364),(11,6367),(15,6371),(4,6373),(9,6374),(4,6376),(5,6378),(18,6380),(1,6382),(1,6383),(2,6384),(12,6385),(2,6387),(5,6388),(2,6389),(0,6392),(26,6393),(7,6398),(2,6399),(5,6400),(0,6403),(5,6404),(11,6407),(5,6410),(11,6412),(23,6415),(7,6417),(2,6420),(9,6421),(15,6423),(3,6426),(0,6427),(2,6428),(1,6429),(26,6431),(28,6438),(7,6443),(7,6445),(2,6446),(9,6447),(13,6449),(12,6452),(16,6456),(9,6460),(1,6464),(17,6465),(2,6472),(11,6474),(3,6476),(3,6478),(27,6479),(13,6481),(7,6484),(6,6487),(4,6489),(5,6490),(14,6494),(0,6495),(3,6496),(14,6498),(12,6504),(4,6506),(9,6507),(23,6511),(4,6518),(8,6519),(8,6521),(1,6522),(6,6522),(5,6524),(3,6527),(5,6529),(21,6532),(9,6536),(1,6538),(16,6539),(4,6541),(10,6542),(7,6546),(5,6549),(38,6552),(6,6559),(19,6561),(18,6564),(12,6568),(0,6570),(4,6571),(17,6572),(6,6577),(13,6578),(54,6581),(2,6598),(5,6599),(7,6601),(5,6603),(2,6604),(11,6606),(4,6611),(33,6613),(18,6618),(21,6621),(9,6627),(14,6630),(8,6635),(1,6638),(25,6639),(14,6644),(35,6648),(4,6656),(23,6658),(0,6662),(25,6663),(20,6669),(7,6674),(36,6675),(32,6681),(0,6690),(24,6690),(33,6698),(17,6707),(76,6712),(0,6730),(33,6731),(43,6739),(54,6752),(23,6772),(0,6776)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(63,6066),(4,6081),(45,6083),(19,6098),(42,6100),(4,6110),(3,6112),(19,6114),(33,6117),(10,6128),(0,6131),(25,6132),(20,6135),(3,6143),(5,6144),(6,6145)]
private def wheel2048At0Caps := absTableU 2 22431 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22431 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(22,6149),(18,6152),(0,6158),(2,6159),(3,6160),(7,6163),(5,6164),(18,6167),(14,6169),(1,6172),(2,6173),(1,6174),(9,6175),(30,6179),(7,6184),(3,6186)]
private def wheel2048At16Caps := absTableU 2 22748 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22748 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(8,6187),(2,6189),(11,6191),(24,6196),(1,6199),(5,6200),(4,6201),(11,6203),(0,6207),(14,6209),(19,6212),(2,6214),(11,6215),(2,6218),(5,6219),(3,6221)]
private def wheel2048At32Caps := absTableU 2 22906 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22906 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(6,6223),(6,6224),(2,6226),(11,6227),(30,6230),(2,6236),(0,6238),(1,6239),(10,6240),(8,6244),(2,6246),(1,6247),(10,6248),(1,6250),(21,6252),(1,6254)]
private def wheel2048At48Caps := absTableU 2 23044 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23044 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(0,6256),(17,6257),(1,6260),(2,6261),(11,6262),(0,6263),(1,6264),(24,6265),(1,6267),(21,6268),(2,6272),(1,6273),(2,6274),(1,6275),(4,6276),(1,6278)]
private def wheel2048At64Caps := absTableU 2 23172 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23172 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(12,6279),(22,6281),(4,6285),(11,6286),(1,6288),(2,6290),(2,6291),(7,6292),(2,6295),(5,6296),(9,6298),(2,6301),(4,6302),(4,6303),(1,6305),(7,6306)]
private def wheel2048At80Caps := absTableU 2 23277 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23277 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(9,6309),(2,6310),(10,6311),(5,6314),(0,6316),(26,6317),(7,6318),(2,6320),(14,6321),(2,6323),(2,6325),(2,6326),(0,6327),(5,6328),(19,6329),(0,6333)]
private def wheel2048At96Caps := absTableU 2 23388 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23388 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(5,6334),(7,6335),(11,6337),(3,6340),(13,6343),(5,6345),(2,6347),(0,6348),(4,6349),(21,6351),(5,6353),(10,6355),(3,6358),(1,6360),(1,6361),(0,6362)]
private def wheel2048At112Caps := absTableU 2 23509 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23509 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(2,6363),(8,6364),(11,6367),(15,6371),(4,6373),(9,6374),(4,6376),(5,6378),(18,6380),(1,6382),(1,6383),(2,6384),(12,6385),(2,6387),(5,6388),(2,6389)]
private def wheel2048At128Caps := absTableU 2 23616 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23616 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(0,6392),(26,6393),(7,6398),(2,6399),(5,6400),(0,6403),(5,6404),(11,6407),(5,6410),(11,6412),(23,6415),(7,6417),(2,6420),(9,6421),(15,6423),(3,6426)]
private def wheel2048At144Caps := absTableU 2 23733 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23733 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(0,6427),(2,6428),(1,6429),(26,6431),(28,6438),(7,6443),(7,6445),(2,6446),(9,6447),(13,6449),(12,6452),(16,6456),(9,6460),(1,6464),(17,6465),(2,6472)]
private def wheel2048At160Caps := absTableU 2 23880 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23880 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(11,6474),(3,6476),(3,6478),(27,6479),(13,6481),(7,6484),(6,6487),(4,6489),(5,6490),(14,6494),(0,6495),(3,6496),(14,6498),(12,6504),(4,6506),(9,6507)]
private def wheel2048At176Caps := absTableU 2 24048 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24048 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(23,6511),(4,6518),(8,6519),(8,6521),(1,6522),(6,6522),(5,6524),(3,6527),(5,6529),(21,6532),(9,6536),(1,6538),(16,6539),(4,6541),(10,6542),(7,6546)]
private def wheel2048At192Caps := absTableU 2 24199 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24199 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(5,6549),(38,6552),(6,6559),(19,6561),(18,6564),(12,6568),(0,6570),(4,6571),(17,6572),(6,6577),(13,6578),(54,6581),(2,6598),(5,6599),(7,6601),(5,6603)]
private def wheel2048At208Caps := absTableU 2 24346 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24346 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(2,6604),(11,6606),(4,6611),(33,6613),(18,6618),(21,6621),(9,6627),(14,6630),(8,6635),(1,6638),(25,6639),(14,6644),(35,6648),(4,6656),(23,6658),(0,6662)]
private def wheel2048At224Caps := absTableU 2 24573 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24573 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(25,6663),(20,6669),(7,6674),(36,6675),(32,6681),(0,6690),(24,6690),(33,6698),(17,6707),(76,6712),(0,6730),(33,6731),(43,6739),(54,6752),(23,6772),(0,6776)]
private def wheel2048At240Caps := absTableU 2 24811 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24811 wheel2048At240Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps,wheel2048At224Caps,wheel2048At240Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1230227353065000000 248624000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(58,5681),(7,5694),(37,5696),(3,5710),(4,5711),(44,5712),(2,5722),(17,5723),(34,5728),(9,5734),(4,5735),(1,5738),(7,5739),(25,5743),(14,5750),(0,5752),(2,5753),(8,5754),(20,5758),(13,5760),(0,5763),(10,5764),(20,5766),(3,5770),(10,5772),(14,5774),(11,5776),(8,5777),(1,5781),(16,5782),(17,5785),(4,5791),(12,5792),(5,5797),(16,5798),(5,5802),(14,5803),(2,5806),(9,5807),(22,5808),(9,5815),(20,5817),(1,5821),(0,5822),(13,5823),(36,5826),(7,5837),(12,5839),(1,5841),(2,5842),(14,5843),(5,5848),(8,5851),(3,5853),(5,5855),(16,5857),(3,5860),(1,5862),(24,5863),(1,5864),(2,5865),(5,5866),(5,5869),(14,5871),(5,5873),(3,5877),(1,5879),(0,5880),(2,5881),(4,5882),(5,5884),(2,5886),(32,5887),(0,5889),(1,5890),(8,5891),(7,5893),(6,5895),(15,5896),(0,5900),(9,5901),(5,5905),(14,5906),(1,5910),(4,5911),(20,5913),(7,5915),(3,5919),(1,5922),(2,5923),(5,5925),(9,5927),(1,5929),(6,5930),(7,5931),(9,5933),(1,5934),(16,5935),(13,5937),(3,5940),(16,5941),(5,5942),(4,5943),(2,5944),(0,5945),(4,5946),(15,5949),(2,5954),(10,5956),(12,5958),(6,5960),(4,5962),(1,5964),(3,5965),(1,5966),(0,5967),(3,5968),(7,5969),(1,5970),(17,5971),(9,5976),(3,5979),(6,5981),(2,5982),(26,5983),(7,5986),(10,5987),(16,5989),(6,5991),(2,5993),(7,5994),(6,5997),(5,6000),(8,6002),(4,6003),(6,6004),(9,6006),(24,6011),(3,6015),(4,6018),(9,6021),(1,6024),(16,6025),(1,6028),(13,6029),(2,6031),(11,6033),(3,6035),(17,6037),(7,6040),(3,6043),(4,6045),(0,6046),(3,6047),(21,6049),(15,6052),(4,6055),(6,6057),(4,6061),(0,6063),(31,6064),(5,6070),(3,6070),(23,6072),(4,6076),(1,6078),(0,6079),(6,6080),(4,6081),(0,6083),(3,6084),(3,6085),(3,6087),(2,6089),(10,6090),(17,6095),(33,6097),(6,6103),(13,6104),(16,6108),(0,6113),(5,6114),(17,6115),(5,6119),(7,6121),(9,6125),(5,6126),(37,6128),(0,6135),(14,6136),(8,6140),(10,6144),(1,6147),(1,6149),(25,6150),(1,6153),(16,6154),(1,6161),(8,6163),(1,6164),(37,6165),(6,6172),(6,6175),(6,6178),(0,6180),(1,6180),(22,6181),(0,6183),(23,6184),(19,6191),(8,6198),(27,6198),(4,6206),(17,6207),(10,6213),(30,6214),(1,6221),(15,6222),(22,6226),(19,6232),(8,6235),(4,6240),(29,6242),(6,6249),(17,6254),(1,6254),(51,6256),(17,6266),(25,6269),(27,6275),(29,6283),(5,6287),(35,6290),(13,6302),(58,6307),(40,6318),(30,6328),(0,6335)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(58,5681),(7,5694),(37,5696),(3,5710),(4,5711),(44,5712),(2,5722),(17,5723),(34,5728),(9,5734),(4,5735),(1,5738),(7,5739),(25,5743),(14,5750),(0,5752)]
private def wheel2050At0Caps := absTableU 2 20896 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20896 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(2,5753),(8,5754),(20,5758),(13,5760),(0,5763),(10,5764),(20,5766),(3,5770),(10,5772),(14,5774),(11,5776),(8,5777),(1,5781),(16,5782),(17,5785),(4,5791)]
private def wheel2050At16Caps := absTableU 2 21178 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21178 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(12,5792),(5,5797),(16,5798),(5,5802),(14,5803),(2,5806),(9,5807),(22,5808),(9,5815),(20,5817),(1,5821),(0,5822),(13,5823),(36,5826),(7,5837),(12,5839)]
private def wheel2050At32Caps := absTableU 2 21351 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21351 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(1,5841),(2,5842),(14,5843),(5,5848),(8,5851),(3,5853),(5,5855),(16,5857),(3,5860),(1,5862),(24,5863),(1,5864),(2,5865),(5,5866),(5,5869),(14,5871)]
private def wheel2050At48Caps := absTableU 2 21550 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21550 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(5,5873),(3,5877),(1,5879),(0,5880),(2,5881),(4,5882),(5,5884),(2,5886),(32,5887),(0,5889),(1,5890),(8,5891),(7,5893),(6,5895),(15,5896),(0,5900)]
private def wheel2050At64Caps := absTableU 2 21675 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21675 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(9,5901),(5,5905),(14,5906),(1,5910),(4,5911),(20,5913),(7,5915),(3,5919),(1,5922),(2,5923),(5,5925),(9,5927),(1,5929),(6,5930),(7,5931),(9,5933)]
private def wheel2050At80Caps := absTableU 2 21782 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21782 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(1,5934),(16,5935),(13,5937),(3,5940),(16,5941),(5,5942),(4,5943),(2,5944),(0,5945),(4,5946),(15,5949),(2,5954),(10,5956),(12,5958),(6,5960),(4,5962)]
private def wheel2050At96Caps := absTableU 2 21901 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21901 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(1,5964),(3,5965),(1,5966),(0,5967),(3,5968),(7,5969),(1,5970),(17,5971),(9,5976),(3,5979),(6,5981),(2,5982),(26,5983),(7,5986),(10,5987),(16,5989)]
private def wheel2050At112Caps := absTableU 2 22030 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22030 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(6,5991),(2,5993),(7,5994),(6,5997),(5,6000),(8,6002),(4,6003),(6,6004),(9,6006),(24,6011),(3,6015),(4,6018),(9,6021),(1,6024),(16,6025),(1,6028)]
private def wheel2050At128Caps := absTableU 2 22158 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22158 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(13,6029),(2,6031),(11,6033),(3,6035),(17,6037),(7,6040),(3,6043),(4,6045),(0,6046),(3,6047),(21,6049),(15,6052),(4,6055),(6,6057),(4,6061),(0,6063)]
private def wheel2050At144Caps := absTableU 2 22285 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22285 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(31,6064),(5,6070),(3,6070),(23,6072),(4,6076),(1,6078),(0,6079),(6,6080),(4,6081),(0,6083),(3,6084),(3,6085),(3,6087),(2,6089),(10,6090),(17,6095)]
private def wheel2050At160Caps := absTableU 2 22414 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22414 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(33,6097),(6,6103),(13,6104),(16,6108),(0,6113),(5,6114),(17,6115),(5,6119),(7,6121),(9,6125),(5,6126),(37,6128),(0,6135),(14,6136),(8,6140),(10,6144)]
private def wheel2050At176Caps := absTableU 2 22545 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22545 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(1,6147),(1,6149),(25,6150),(1,6153),(16,6154),(1,6161),(8,6163),(1,6164),(37,6165),(6,6172),(6,6175),(6,6178),(0,6180),(1,6180),(22,6181),(0,6183)]
private def wheel2050At192Caps := absTableU 2 22746 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22746 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(23,6184),(19,6191),(8,6198),(27,6198),(4,6206),(17,6207),(10,6213),(30,6214),(1,6221),(15,6222),(22,6226),(19,6232),(8,6235),(4,6240),(29,6242),(6,6249)]
private def wheel2050At208Caps := absTableU 2 22894 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22894 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(17,6254),(1,6254),(51,6256),(17,6266),(25,6269),(27,6275),(29,6283),(5,6287),(35,6290),(13,6302),(58,6307),(40,6318),(30,6328),(0,6335)]
private def wheel2050At224Caps := absTableU 2 23152 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23152 wheel2050At224Qs (by decide +kernel)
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
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1226959875567000000 248066000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux210LightWAt1908t2302Part8
end
section
namespace ClosedCusp.Aux210LightWAt1908t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow26At7Over125Curve13Over10Window210To211Span6Stop780 Aux210WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(53,5323),(8,5337),(45,5340),(1,5352),(9,5353),(34,5357),(0,5366),(13,5367),(21,5369),(11,5373),(1,5378),(17,5379),(14,5382),(18,5385),(2,5391),(3,5393),(28,5395),(0,5404),(3,5405),(6,5406),(10,5408),(14,5411),(1,5412),(12,5413),(0,5416),(11,5417),(2,5419),(6,5421),(6,5424),(24,5426),(2,5429),(11,5431),(4,5432),(0,5433),(6,5434),(1,5436),(23,5437),(19,5441),(0,5443),(7,5444),(4,5446),(15,5448),(2,5451),(4,5452),(1,5455),(1,5456),(2,5457),(17,5459),(0,5463),(10,5464),(0,5466),(1,5467),(3,5468),(14,5471),(1,5477),(14,5479),(18,5480),(7,5481),(2,5482),(0,5483),(5,5484),(1,5486),(23,5487),(8,5491),(11,5494),(2,5497),(12,5498),(11,5500),(2,5502),(10,5503),(2,5507),(6,5508),(1,5512),(11,5513),(4,5514),(1,5517),(7,5518),(17,5520),(2,5522),(3,5524),(1,5525),(2,5526),(0,5527),(19,5528),(0,5531),(17,5532),(1,5535),(3,5536),(2,5537),(4,5538),(0,5539),(4,5540),(3,5541),(4,5542),(5,5544),(1,5546),(10,5547),(17,5549),(1,5552),(8,5553),(0,5556),(3,5557),(4,5559),(10,5561),(1,5562),(2,5563),(4,5564),(1,5566),(0,5567),(18,5568),(14,5570),(6,5572),(18,5573),(1,5576),(3,5577),(2,5579),(2,5580),(4,5582),(8,5583),(0,5584),(3,5585),(2,5586),(1,5587),(1,5588),(2,5589),(2,5591),(14,5593),(11,5595),(0,5598),(8,5599),(1,5600),(8,5601),(8,5605),(2,5607),(0,5609),(14,5611),(3,5612),(6,5614),(17,5616),(6,5618),(7,5620),(8,5622),(0,5623),(4,5624),(1,5625),(4,5626),(1,5629),(10,5630),(3,5631),(3,5632),(6,5634),(1,5636),(5,5637),(14,5639),(13,5640),(5,5646),(14,5647),(2,5649),(8,5650),(1,5652),(11,5653),(1,5654),(3,5655),(7,5656),(2,5657),(19,5658),(0,5664),(4,5665),(2,5667),(23,5668),(9,5673),(8,5674),(10,5676),(3,5679),(1,5681),(17,5682),(8,5686),(11,5687),(3,5687),(1,5688),(13,5689),(7,5692),(2,5695),(4,5697),(4,5699),(1,5700),(9,5701),(12,5706),(2,5710),(9,5711),(3,5714),(10,5715),(19,5720),(2,5721),(14,5722),(3,5725),(1,5727),(7,5728),(9,5729),(25,5733),(0,5734),(3,5734),(1,5736),(11,5738),(2,5741),(3,5742),(5,5744),(19,5747),(11,5753),(0,5755),(8,5756),(4,5757),(26,5760),(0,5764),(1,5765),(0,5766),(19,5767),(27,5771),(10,5778),(26,5780),(5,5783),(2,5786),(2,5787),(10,5789),(1,5790),(12,5791),(26,5793),(40,5805),(4,5812),(9,5814),(9,5815),(6,5819),(5,5820),(0,5822),(8,5823),(20,5824),(21,5828),(39,5836),(14,5845),(8,5848),(1,5852),(7,5853),(29,5855),(27,5865),(25,5870),(25,5877),(11,5884),(2,5890),(66,5891),(19,5903),(31,5909),(14,5918),(66,5922),(0,5941)]
def C2052 := absTableU 2 19482 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1224350374353000000 247509000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19482 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(62,4982),(54,4995),(2,5009),(4,5011),(39,5013),(8,5023),(3,5025),(20,5027),(18,5030),(16,5036),(1,5040),(9,5043),(1,5047),(0,5050),(26,5051),(14,5057),(1,5059),(22,5060),(6,5064),(14,5066),(3,5069),(5,5072),(2,5074),(10,5075),(0,5078),(4,5079),(7,5082),(3,5083),(22,5085),(6,5086),(3,5088),(10,5090),(2,5092),(7,5093),(14,5096),(7,5099),(1,5100),(18,5101),(4,5104),(6,5106),(1,5108),(6,5109),(6,5111),(30,5113),(9,5116),(1,5120),(1,5121),(7,5122),(7,5125),(12,5126),(1,5129),(5,5130),(2,5132),(2,5134),(0,5136),(10,5137),(17,5140),(2,5142),(17,5143),(0,5147),(4,5148),(3,5149),(4,5151),(0,5154),(7,5155),(16,5156),(15,5160),(11,5162),(2,5163),(3,5164),(13,5165),(6,5168),(1,5170),(0,5171),(5,5172),(5,5174),(1,5176),(2,5177),(3,5178),(2,5180),(4,5181),(12,5182),(1,5183),(14,5184),(8,5188),(2,5190),(2,5191),(0,5192),(4,5193),(0,5194),(5,5195),(1,5197),(12,5198),(17,5199),(1,5202),(1,5203),(1,5205),(4,5206),(1,5207),(7,5208),(5,5210),(10,5211),(3,5214),(10,5216),(5,5217),(6,5219),(5,5221),(1,5223),(4,5224),(12,5226),(2,5227),(3,5228),(5,5230),(16,5231),(3,5233),(5,5234),(2,5235),(4,5236),(15,5237),(2,5241),(4,5243),(6,5244),(5,5246),(8,5248),(5,5251),(31,5252),(8,5257),(2,5260),(3,5262),(10,5263),(2,5265),(11,5267),(3,5269),(3,5270),(24,5271),(7,5275),(9,5277),(3,5279),(7,5280),(8,5283),(7,5286),(10,5290),(1,5292),(6,5293),(1,5296),(29,5297),(2,5303),(0,5304),(6,5305),(9,5307),(19,5310),(1,5313),(1,5314),(2,5315),(17,5317),(2,5320),(2,5322),(2,5323),(14,5323),(6,5325),(7,5326),(5,5331),(20,5334),(3,5338),(2,5339),(30,5341),(1,5347),(11,5348),(1,5352),(4,5353),(4,5356),(2,5357),(17,5358),(3,5363),(10,5364),(11,5367),(6,5368),(1,5370),(12,5371),(9,5372),(23,5376),(10,5382),(1,5384),(4,5384),(0,5386),(1,5387),(15,5388),(3,5393),(6,5395),(15,5397),(7,5401),(2,5406),(17,5406),(19,5411),(6,5414),(2,5415),(8,5416),(6,5419),(1,5421),(9,5423),(41,5425),(12,5432),(1,5436),(20,5437),(2,5440),(21,5441),(15,5445),(17,5449),(24,5454),(1,5461),(11,5463),(0,5466),(2,5467),(4,5469),(39,5472),(16,5481),(18,5482),(20,5490),(3,5492),(12,5494),(48,5497),(21,5510),(22,5517),(16,5521),(61,5527),(43,5542),(17,5552),(0,5560)]
def C2054 := absTableU 2 18140 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1220321778249000000 246954000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18140 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(48,4668),(13,4680),(26,4684),(8,4693),(24,4696),(31,4701),(18,4706),(40,4710),(2,4718),(14,4719),(5,4723),(16,4724),(31,4731),(14,4739),(22,4744),(2,4747),(17,4748),(3,4754),(1,4757),(1,4758),(24,4759),(17,4764),(3,4768),(13,4770),(6,4771),(5,4774),(8,4776),(19,4779),(0,4783),(1,4784),(5,4785),(2,4787),(27,4789),(1,4793),(5,4794),(12,4796),(1,4797),(2,4798),(14,4800),(9,4804),(1,4806),(1,4807),(1,4808),(9,4810),(10,4813),(13,4815),(10,4817),(3,4821),(3,4822),(29,4823),(8,4829),(2,4831),(2,4832),(7,4834),(8,4835),(2,4836),(20,4838),(3,4843),(4,4846),(2,4848),(6,4851),(2,4852),(4,4853),(8,4856),(0,4858),(1,4859),(9,4860),(1,4862),(13,4863),(2,4866),(1,4867),(0,4868),(0,4869),(5,4870),(11,4872),(0,4873),(1,4874),(2,4875),(17,4877),(2,4879),(3,4880),(4,4882),(0,4883),(14,4884),(5,4887),(2,4889),(2,4890),(4,4891),(2,4892),(2,4893),(5,4894),(8,4895),(0,4897),(1,4898),(3,4899),(14,4900),(13,4902),(6,4905),(13,4906),(2,4907),(5,4909),(1,4911),(2,4913),(8,4915),(7,4916),(2,4917),(1,4919),(3,4920),(14,4922),(7,4924),(2,4926),(4,4928),(6,4930),(5,4932),(17,4934),(12,4936),(3,4938),(1,4940),(7,4941),(3,4943),(11,4945),(1,4946),(2,4947),(3,4948),(1,4950),(6,4951),(19,4952),(0,4954),(17,4955),(17,4957),(7,4962),(2,4965),(7,4966),(1,4968),(15,4969),(4,4970),(1,4971),(0,4972),(10,4973),(9,4977),(7,4979),(7,4981),(3,4983),(20,4983),(3,4988),(19,4989),(5,4994),(1,4995),(6,4995),(5,4998),(5,5002),(14,5003),(5,5004),(11,5005),(0,5007),(1,5008),(14,5009),(26,5015),(9,5021),(1,5024),(5,5025),(18,5026),(2,5029),(5,5030),(1,5032),(18,5033),(2,5039),(7,5039),(9,5043),(17,5047),(10,5054),(0,5056),(4,5057),(17,5059),(25,5062),(11,5068),(3,5069),(0,5071),(11,5072),(7,5076),(0,5078),(29,5079),(9,5086),(14,5086),(27,5091),(2,5098),(11,5099),(8,5101),(11,5103),(23,5105),(44,5113),(6,5121),(4,5124),(6,5126),(19,5127),(2,5132),(11,5134),(13,5138),(56,5141),(25,5157),(20,5161),(9,5165),(57,5167),(56,5184),(0,5199)]
def C2056 := absTableU 2 16911 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1217585579168000000 246400000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16911 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(39,4367),(4,4379),(38,4380),(1,4390),(4,4391),(27,4392),(2,4401),(17,4402),(14,4405),(16,4410),(2,4413),(11,4414),(8,4419),(10,4420),(7,4423),(4,4426),(31,4428),(1,4432),(24,4433),(4,4437),(9,4438),(2,4444),(6,4445),(20,4447),(3,4450),(13,4451),(2,4454),(15,4455),(1,4457),(12,4458),(4,4461),(2,4462),(18,4463),(1,4470),(6,4471),(3,4474),(1,4475),(8,4476),(1,4479),(23,4480),(2,4483),(8,4484),(3,4486),(13,4489),(2,4491),(3,4492),(10,4494),(4,4496),(1,4497),(1,4499),(3,4500),(1,4502),(3,4504),(3,4506),(34,4507),(1,4509),(1,4510),(1,4511),(1,4512),(7,4513),(3,4515),(6,4517),(11,4518),(1,4520),(2,4521),(17,4522),(6,4523),(5,4525),(8,4526),(2,4529),(2,4530),(5,4532),(16,4535),(3,4539),(16,4540),(4,4543),(2,4544),(3,4545),(2,4546),(12,4547),(19,4550),(5,4554),(0,4555),(4,4556),(0,4557),(6,4558),(13,4561),(11,4564),(10,4568),(2,4569),(2,4570),(5,4571),(0,4572),(10,4573),(0,4577),(8,4578),(5,4580),(2,4582),(4,4583),(9,4585),(4,4588),(12,4589),(1,4592),(4,4593),(3,4594),(20,4595),(2,4599),(11,4601),(2,4603),(8,4604),(3,4605),(4,4607),(2,4609),(10,4610),(6,4614),(7,4616),(18,4620),(8,4622),(5,4625),(12,4627),(7,4628),(11,4632),(2,4634),(11,4636),(0,4637),(1,4638),(20,4639),(1,4645),(15,4648),(2,4650),(3,4652),(20,4653),(1,4659),(0,4661),(13,4662),(2,4664),(13,4665),(3,4666),(2,4666),(1,4668),(16,4669),(19,4671),(2,4675),(1,4677),(0,4679),(5,4679),(6,4681),(1,4682),(9,4683),(6,4687),(17,4688),(1,4694),(2,4695),(2,4697),(33,4698),(8,4704),(0,4705),(8,4705),(0,4706),(9,4707),(16,4709),(10,4712),(2,4714),(8,4715),(0,4716),(40,4717),(3,4729),(3,4729),(19,4731),(2,4734),(1,4735),(6,4736),(1,4739),(9,4740),(28,4744),(9,4748),(12,4752),(2,4758),(1,4759),(13,4760),(8,4763),(14,4764),(4,4767),(3,4769),(46,4771),(4,4782),(10,4783),(30,4787),(7,4793),(2,4796),(43,4797),(7,4808),(7,4812),(44,4814),(4,4825),(47,4826),(4,4836),(20,4837),(26,4842),(46,4855),(5,4870),(0,4872)]
def C2058 := absTableU 2 15746 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1213000432945000000 245849000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15746 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(44,4091),(15,4102),(11,4108),(28,4113),(20,4120),(0,4124),(7,4125),(32,4126),(0,4135),(4,4136),(15,4139),(8,4143),(8,4147),(7,4149),(6,4152),(17,4153),(1,4157),(5,4158),(21,4161),(16,4164),(2,4168),(9,4169),(14,4172),(17,4173),(2,4177),(1,4179),(8,4180),(9,4183),(7,4187),(11,4188),(0,4191),(1,4192),(16,4193),(6,4195),(5,4198),(4,4201),(1,4202),(2,4203),(18,4205),(1,4209),(1,4211),(1,4212),(15,4214),(5,4216),(0,4217),(1,4218),(1,4219),(13,4220),(1,4222),(6,4223),(6,4225),(6,4226),(7,4228),(4,4229),(1,4231),(5,4232),(2,4234),(1,4235),(16,4236),(4,4237),(0,4239),(5,4240),(11,4241),(7,4242),(2,4244),(0,4246),(1,4247),(6,4248),(4,4249),(2,4251),(1,4252),(2,4253),(22,4254),(4,4257),(0,4258),(13,4259),(8,4261),(8,4262),(2,4265),(9,4267),(13,4270),(2,4271),(3,4272),(7,4273),(6,4274),(10,4276),(8,4277),(0,4282),(11,4283),(2,4284),(1,4286),(8,4287),(11,4288),(2,4292),(2,4293),(8,4295),(5,4298),(8,4300),(4,4301),(0,4302),(6,4303),(5,4305),(1,4306),(32,4307),(10,4313),(12,4317),(0,4320),(2,4321),(4,4322),(3,4323),(5,4325),(1,4327),(13,4328),(4,4331),(1,4332),(2,4334),(0,4335),(3,4337),(27,4338),(30,4343),(1,4348),(2,4349),(3,4350),(8,4351),(2,4354),(27,4355),(1,4362),(15,4363),(0,4367),(3,4368),(4,4369),(9,4371),(14,4376),(2,4377),(1,4378),(7,4379),(12,4381),(6,4384),(1,4385),(5,4386),(9,4388),(8,4391),(13,4393),(5,4397),(1,4399),(1,4400),(14,4401),(1,4403),(3,4404),(2,4405),(0,4406),(6,4406),(15,4408),(19,4412),(2,4419),(16,4420),(3,4423),(14,4425),(10,4429),(0,4430),(21,4431),(2,4434),(1,4435),(20,4436),(5,4439),(12,4443),(19,4448),(8,4450),(2,4452),(8,4452),(30,4455),(4,4461),(12,4462),(23,4467),(4,4476),(6,4477),(34,4481),(3,4486),(8,4489),(9,4491),(12,4493),(17,4496),(7,4505),(47,4508),(48,4515),(3,4524),(20,4525),(23,4532),(48,4540),(0,4551)]
def C2060 := absTableU 2 14685 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1210036184242000000 245298000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14685 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(27,3828),(18,3833),(7,3838),(14,3841),(16,3845),(2,3848),(7,3849),(8,3852),(14,3855),(5,3859),(10,3860),(6,3861),(21,3864),(1,3868),(1,3869),(8,3870),(15,3871),(23,3876),(1,3878),(3,3880),(7,3881),(19,3884),(1,3889),(16,3890),(9,3893),(2,3894),(2,3895),(6,3896),(6,3898),(21,3900),(1,3908),(13,3909),(0,3910),(2,3911),(5,3912),(2,3913),(18,3915),(2,3920),(14,3921),(1,3922),(10,3923),(3,3926),(2,3928),(6,3929),(8,3931),(1,3933),(6,3934),(4,3936),(0,3938),(3,3939),(0,3940),(0,3941),(8,3942),(11,3943),(4,3944),(0,3946),(4,3947),(0,3948),(9,3949),(2,3951),(1,3953),(1,3954),(5,3955),(15,3956),(2,3957),(4,3959),(11,3960),(0,3962),(14,3963),(1,3965),(2,3966),(6,3967),(1,3969),(2,3970),(6,3971),(16,3973),(3,3976),(1,3977),(0,3978),(2,3979),(1,3980),(9,3981),(2,3982),(2,3983),(0,3984),(13,3985),(1,3987),(8,3988),(0,3990),(4,3991),(9,3993),(4,3996),(0,3997),(11,3998),(4,3999),(8,4000),(2,4003),(9,4004),(1,4006),(12,4007),(1,4011),(0,4012),(1,4013),(2,4014),(2,4015),(2,4016),(2,4017),(0,4018),(10,4019),(4,4021),(2,4023),(1,4024),(2,4025),(0,4026),(13,4027),(7,4029),(6,4030),(1,4032),(2,4033),(11,4034),(0,4036),(1,4037),(1,4038),(9,4039),(5,4041),(6,4042),(4,4043),(4,4044),(6,4045),(5,4046),(9,4048),(2,4049),(1,4050),(5,4051),(2,4052),(3,4054),(5,4055),(7,4056),(9,4059),(2,4063),(14,4064),(6,4066),(10,4067),(1,4069),(1,4070),(6,4071),(0,4072),(10,4073),(8,4074),(1,4075),(21,4076),(11,4081),(1,4086),(1,4087),(6,4087),(6,4090),(0,4091),(14,4092),(8,4093),(2,4094),(9,4095),(3,4099),(3,4101),(13,4103),(5,4106),(5,4111),(12,4113),(2,4114),(1,4115),(2,4116),(17,4118),(1,4121),(2,4122),(16,4123),(9,4127),(1,4130),(12,4131),(1,4134),(7,4135),(0,4137),(22,4138),(3,4144),(7,4147),(0,4149),(7,4149),(6,4152),(19,4153),(0,4158),(4,4159),(1,4161),(21,4162),(5,4165),(15,4167),(1,4170),(2,4170),(17,4171),(18,4174),(2,4179),(7,4181),(2,4183),(2,4185),(23,4186),(6,4191),(25,4194),(9,4201),(7,4205),(9,4206),(6,4208),(27,4214),(21,4221),(13,4225),(8,4228),(5,4230),(3,4232),(35,4233),(22,4241),(21,4246),(44,4254),(0,4262)]
def C2062 := absTableU 2 13643 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1205327165743000000 244750000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13643 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(35,3587),(32,3596),(0,3605),(31,3606),(3,3614),(8,3615),(19,3616),(6,3623),(21,3625),(9,3629),(0,3631),(9,3632),(4,3634),(23,3635),(2,3641),(1,3642),(0,3643),(22,3644),(5,3649),(4,3652),(2,3653),(19,3654),(2,3656),(7,3658),(14,3660),(0,3662),(5,3663),(10,3664),(15,3666),(5,3670),(1,3671),(2,3672),(5,3673),(5,3675),(5,3677),(12,3678),(8,3682),(3,3683),(1,3684),(4,3685),(0,3686),(5,3687),(2,3692),(10,3693),(5,3695),(3,3696),(5,3698),(11,3700),(2,3702),(4,3703),(2,3704),(2,3705),(2,3706),(11,3708),(1,3709),(0,3710),(9,3711),(10,3712),(5,3715),(0,3717),(8,3718),(1,3720),(4,3721),(1,3723),(0,3724),(1,3725),(2,3726),(10,3727),(2,3728),(0,3729),(2,3730),(2,3731),(15,3733),(6,3735),(2,3736),(2,3737),(4,3739),(7,3740),(4,3741),(2,3743),(3,3744),(1,3746),(0,3747),(14,3748),(1,3750),(2,3751),(12,3752),(1,3753),(2,3754),(8,3755),(0,3757),(5,3758),(2,3759),(11,3761),(5,3762),(6,3764),(1,3765),(1,3766),(3,3767),(13,3769),(0,3772),(2,3773),(20,3775),(1,3777),(2,3778),(0,3779),(2,3780),(1,3781),(1,3782),(7,3784),(2,3785),(5,3786),(1,3788),(6,3789),(1,3790),(1,3791),(1,3792),(9,3793),(6,3797),(3,3798),(1,3799),(17,3800),(1,3803),(6,3804),(7,3807),(15,3809),(5,3812),(0,3814),(4,3815),(5,3816),(12,3817),(5,3822),(6,3823),(6,3824),(2,3826),(7,3827),(7,3829),(10,3830),(0,3832),(4,3832),(3,3833),(10,3834),(3,3837),(5,3838),(1,3840),(7,3841),(0,3843),(20,3843),(1,3847),(2,3848),(3,3849),(3,3851),(1,3852),(2,3853),(1,3854),(9,3854),(2,3857),(9,3858),(10,3860),(2,3861),(1,3862),(16,3864),(10,3867),(11,3870),(7,3872),(4,3875),(23,3876),(3,3878),(12,3881),(13,3885),(2,3888),(10,3889),(17,3893),(12,3894),(6,3898),(2,3900),(5,3901),(9,3904),(22,3906),(1,3912),(41,3913),(11,3922),(4,3925),(5,3927),(17,3930),(10,3935),(30,3938),(18,3946),(12,3951),(8,3956),(41,3957),(41,3965),(3,3976),(37,3977),(0,3986)]
def C2064 := absTableU 2 12726 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1202305425063000000 244203000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12726 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(25,3360),(18,3368),(23,3370),(18,3377),(5,3382),(6,3386),(12,3388),(17,3389),(2,3394),(5,3395),(18,3397),(7,3402),(0,3404),(13,3405),(0,3408),(19,3409),(2,3413),(2,3414),(36,3415),(1,3420),(2,3421),(3,3422),(4,3423),(6,3425),(4,3427),(4,3429),(10,3430),(9,3434),(4,3436),(1,3438),(2,3439),(2,3440),(9,3441),(11,3443),(8,3445),(22,3447),(0,3448),(7,3449),(0,3451),(13,3452),(0,3454),(9,3455),(1,3457),(1,3458),(14,3459),(5,3462),(0,3464),(1,3465),(0,3466),(0,3467),(6,3468),(9,3469),(4,3472),(3,3473),(7,3475),(2,3477),(0,3478),(1,3479),(0,3480),(5,3481),(7,3482),(4,3485),(1,3487),(5,3488),(3,3490),(2,3492),(3,3494),(3,3496),(1,3497),(12,3498),(6,3499),(1,3500),(4,3501),(5,3502),(1,3503),(1,3504),(5,3505),(2,3507),(5,3508),(4,3509),(0,3511),(1,3512),(15,3513),(1,3515),(3,3516),(4,3518),(7,3520),(7,3521),(1,3523),(2,3524),(11,3525),(0,3528),(1,3529),(5,3530),(2,3531),(1,3532),(16,3533),(1,3537),(1,3538),(1,3539),(5,3540),(1,3541),(2,3542),(5,3543),(14,3544),(0,3545),(4,3546),(1,3547),(10,3548),(1,3550),(6,3551),(4,3553),(0,3554),(4,3555),(1,3557),(4,3558),(4,3559),(2,3561),(8,3562),(6,3564),(1,3567),(32,3568),(0,3573),(4,3574),(1,3575),(4,3577),(4,3578),(18,3580),(11,3583),(1,3585),(2,3586),(3,3587),(4,3588),(9,3589),(5,3591),(1,3593),(1,3594),(6,3595),(4,3596),(7,3597),(1,3598),(7,3599),(6,3601),(3,3604),(4,3606),(3,3607),(5,3609),(4,3609),(9,3612),(1,3613),(3,3614),(9,3615),(0,3617),(1,3617),(11,3618),(3,3621),(6,3623),(11,3625),(6,3627),(2,3628),(17,3629),(7,3633),(1,3635),(12,3636),(5,3638),(0,3639),(1,3640),(4,3641),(10,3643),(1,3646),(11,3646),(22,3650),(0,3655),(10,3656),(8,3657),(14,3660),(2,3662),(3,3664),(8,3664),(24,3665),(3,3672),(8,3673),(24,3676),(19,3683),(2,3688),(15,3690),(26,3696),(10,3702),(37,3705),(0,3714),(37,3715),(38,3728),(0,3736)]
def C2066 := absTableU 2 11862 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1198769603010000000 243658000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11862 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux210WheelTails.admiss Aux210WheelTails.degree 211 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux210LightWAt1908t2302Part9
end
end

-- SmoothPrices.MiddleAux.R210.Physical360
section
namespace ClosedCusp.Aux210Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210Receipt1700.paid pe
  · exact Aux210Receipt1704.paid pe
  · exact Aux210Receipt1708.paid pe
  · exact Aux210Receipt1712.paid pe
  · exact Aux210Receipt1716.paid pe
  · exact Aux210Receipt1720.paid pe
  · exact Aux210Receipt1724.paid pe
  · exact Aux210Receipt1728.paid pe
  · exact Aux210Receipt1732.paid pe
  · exact Aux210Receipt1736.paid pe
  · exact Aux210Receipt1740.paid pe
  · exact Aux210Receipt1744.paid pe
  · exact Aux210Receipt1748.paid pe
  · exact Aux210Receipt1752.paid pe
  · exact Aux210Receipt1756.paid pe
  · exact Aux210Receipt1760.paid pe
  · exact Aux210Receipt1764.paid pe
  · exact Aux210Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210Receipt1772.paid pe
  · exact Aux210Receipt1776.paid pe
  · exact Aux210Receipt1780.paid pe
  · exact Aux210Receipt1784.paid pe
  · exact Aux210Receipt1788.paid pe
  · exact Aux210Receipt1792.paid pe
  · exact Aux210Receipt1796.paid pe
  · exact Aux210PureFixed1800.paid pe
  · exact Aux210PureFixed1804.paid pe
  · exact Aux210PureFixed1808.paid pe
  · exact Aux210PureFixed1812.paid pe
  · exact Aux210PureFixed1816.paid pe
  · exact Aux210PureFixed1820.paid pe
  · exact Aux210PureFixed1824.paid pe
  · exact Aux210PureFixed1828.paid pe
  · exact Aux210PureFixed1832.paid pe
  · exact Aux210PureFixed1836.paid pe
  · exact Aux210PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210PureFixed1844.paid pe
  · exact Aux210PureFixed1848.paid pe
  · exact Aux210PureFixed1852.paid pe
  · exact Aux210PureFixed1856.paid pe
  · exact Aux210PureFixed1860.paid pe
  · exact Aux210PureFixed1864.paid pe
  · exact Aux210PureFixed1868.paid pe
  · exact Aux210PureFixed1872.paid pe
  · exact Aux210PureFixed1876.paid pe
  · exact Aux210PureFixed1880.paid pe
  · exact Aux210PureFixed1884.paid pe
  · exact Aux210PureFixed1888.paid pe
  · exact Aux210PureFixed1892.paid pe
  · exact Aux210PureFixed1896.paid pe
  · exact Aux210PureFixed1900.paid pe
  · exact Aux210PureFixed1904.paid pe
  · exact Aux210LightWAt1908t2302Part0.paid1908
  · exact Aux210LightWAt1908t2302Part0.paid1910
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part0.paid1912
  · exact Aux210LightWAt1908t2302Part0.paid1914
  · exact Aux210LightWAt1908t2302Part0.paid1916
  · exact Aux210LightWAt1908t2302Part0.paid1918
  · exact Aux210LightWAt1908t2302Part0.paid1920
  · exact Aux210LightWAt1908t2302Part0.paid1922
  · exact Aux210LightWAt1908t2302Part1.paid1924
  · exact Aux210LightWAt1908t2302Part1.paid1926
  · exact Aux210LightWAt1908t2302Part1.paid1928
  · exact Aux210LightWAt1908t2302Part1.paid1930
  · exact Aux210LightWAt1908t2302Part1.paid1932
  · exact Aux210LightWAt1908t2302Part1.paid1934
  · exact Aux210LightWAt1908t2302Part1.paid1936
  · exact Aux210LightWAt1908t2302Part1.paid1938
  · exact Aux210LightWAt1908t2302Part2.paid1940
  · exact Aux210LightWAt1908t2302Part2.paid1942
  · exact Aux210LightWAt1908t2302Part2.paid1944
  · exact Aux210LightWAt1908t2302Part2.paid1946
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part2.paid1948
  · exact Aux210LightWAt1908t2302Part2.paid1950
  · exact Aux210LightWAt1908t2302Part2.paid1952
  · exact Aux210LightWAt1908t2302Part2.paid1954
  · exact Aux210LightWAt1908t2302Part3.paid1956
  · exact Aux210LightWAt1908t2302Part3.paid1958
  · exact Aux210LightWAt1908t2302Part3.paid1960
  · exact Aux210LightWAt1908t2302Part3.paid1962
  · exact Aux210LightWAt1908t2302Part3.paid1964
  · exact Aux210LightWAt1908t2302Part3.paid1966
  · exact Aux210LightWAt1908t2302Part3.paid1968
  · exact Aux210LightWAt1908t2302Part3.paid1970
  · exact Aux210LightWAt1908t2302Part4.paid1972
  · exact Aux210LightWAt1908t2302Part4.paid1974
  · exact Aux210LightWAt1908t2302Part4.paid1976
  · exact Aux210LightWAt1908t2302Part4.paid1978
  · exact Aux210LightWAt1908t2302Part4.paid1980
  · exact Aux210LightWAt1908t2302Part4.paid1982
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part4.paid1984
  · exact Aux210LightWAt1908t2302Part4.paid1986
  · exact Aux210LightWAt1908t2302Part5.paid1988
  · exact Aux210LightWAt1908t2302Part5.paid1990
  · exact Aux210LightWAt1908t2302Part5.paid1992
  · exact Aux210LightWAt1908t2302Part5.paid1994
  · exact Aux210LightWAt1908t2302Part5.paid1996
  · exact Aux210LightWAt1908t2302Part5.paid1998
  · exact Aux210LightWAt1908t2302Part5.paid2000
  · exact Aux210LightWAt1908t2302Part5.paid2002
  · exact Aux210LightWAt1908t2302Part6.paid2004
  · exact Aux210LightWAt1908t2302Part6.paid2006
  · exact Aux210LightWAt1908t2302Part6.paid2008
  · exact Aux210LightWAt1908t2302Part6.paid2010
  · exact Aux210LightWAt1908t2302Part6.paid2012
  · exact Aux210LightWAt1908t2302Part6.paid2014
  · exact Aux210LightWAt1908t2302Part6.paid2016
  · exact Aux210LightWAt1908t2302Part6.paid2018
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part7.paid2020
  · exact Aux210LightWAt1908t2302Part7.paid2022
  · exact Aux210LightWAt1908t2302Part7.paid2024
  · exact Aux210LightWAt1908t2302Part7.paid2026
  · exact Aux210LightWAt1908t2302Part7.paid2028
  · exact Aux210LightWAt1908t2302Part7.paid2030
  · exact Aux210LightWAt1908t2302Part7.paid2032
  · exact Aux210LightWAt1908t2302Part7.paid2034
  · exact Aux210LightWAt1908t2302Part8.paid2036
  · exact Aux210LightWAt1908t2302Part8.paid2038
  · exact Aux210LightWAt1908t2302Part8.paid2040
  · exact Aux210LightWAt1908t2302Part8.paid2042
  · exact Aux210LightWAt1908t2302Part8.paid2044
  · exact Aux210LightWAt1908t2302Part8.paid2046
  · exact Aux210LightWAt1908t2302Part8.paid2048
  · exact Aux210LightWAt1908t2302Part8.paid2050
  · exact Aux210LightWAt1908t2302Part9.paid2052
  · exact Aux210LightWAt1908t2302Part9.paid2054
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part9.paid2056
  · exact Aux210LightWAt1908t2302Part9.paid2058
  · exact Aux210LightWAt1908t2302Part9.paid2060
  · exact Aux210LightWAt1908t2302Part9.paid2062
  · exact Aux210LightWAt1908t2302Part9.paid2064
  · exact Aux210LightWAt1908t2302Part9.paid2066
  · exact Aux210LightWAt1908t2302Part10.paid2068
  · exact Aux210LightWAt1908t2302Part10.paid2070
  · exact Aux210LightWAt1908t2302Part10.paid2072
  · exact Aux210LightWAt1908t2302Part10.paid2074
  · exact Aux210LightWAt1908t2302Part10.paid2076
  · exact Aux210LightWAt1908t2302Part10.paid2078
  · exact Aux210LightWAt1908t2302Part10.paid2080
  · exact Aux210LightWAt1908t2302Part10.paid2082
  · exact Aux210LightWAt1908t2302Part11.paid2084
  · exact Aux210LightWAt1908t2302Part11.paid2086
  · exact Aux210LightWAt1908t2302Part11.paid2088
  · exact Aux210LightWAt1908t2302Part11.paid2090
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part11.paid2092
  · exact Aux210LightWAt1908t2302Part11.paid2094
  · exact Aux210LightWAt1908t2302Part11.paid2096
  · exact Aux210LightWAt1908t2302Part11.paid2098
  · exact Aux210LightWAt1908t2302Part12.paid2100
  · exact Aux210LightWAt1908t2302Part12.paid2102
  · exact Aux210LightWAt1908t2302Part12.paid2104
  · exact Aux210LightWAt1908t2302Part12.paid2106
  · exact Aux210LightWAt1908t2302Part12.paid2108
  · exact Aux210LightWAt1908t2302Part12.paid2110
  · exact Aux210LightWAt1908t2302Part12.paid2112
  · exact Aux210LightWAt1908t2302Part12.paid2114
  · exact Aux210LightWAt1908t2302Part13.paid2116
  · exact Aux210LightWAt1908t2302Part13.paid2118
  · exact Aux210LightWAt1908t2302Part13.paid2120
  · exact Aux210LightWAt1908t2302Part13.paid2122
  · exact Aux210LightWAt1908t2302Part13.paid2124
  · exact Aux210LightWAt1908t2302Part13.paid2126
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part13.paid2128
  · exact Aux210LightWAt1908t2302Part13.paid2130
  · exact Aux210LightWAt1908t2302Part14.paid2132
  · exact Aux210LightWAt1908t2302Part14.paid2134
  · exact Aux210LightWAt1908t2302Part14.paid2136
  · exact Aux210LightWAt1908t2302Part14.paid2138
  · exact Aux210LightWAt1908t2302Part14.paid2140
  · exact Aux210LightWAt1908t2302Part14.paid2142
  · exact Aux210LightWAt1908t2302Part14.paid2144
  · exact Aux210LightWAt1908t2302Part14.paid2146
  · exact Aux210LightWAt1908t2302Part15.paid2148
  · exact Aux210LightWAt1908t2302Part15.paid2150
  · exact Aux210LightWAt1908t2302Part15.paid2152
  · exact Aux210LightWAt1908t2302Part15.paid2154
  · exact Aux210LightWAt1908t2302Part15.paid2156
  · exact Aux210LightWAt1908t2302Part15.paid2158
  · exact Aux210LightWAt1908t2302Part15.paid2160
  · exact Aux210LightWAt1908t2302Part15.paid2162
end ClosedCusp.Aux210Funding
end

-- SmoothPrices.MiddleAux.R210.Physical540
section
namespace ClosedCusp.Aux210Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part16.paid2164
  · exact Aux210LightWAt1908t2302Part16.paid2166
  · exact Aux210LightWAt1908t2302Part16.paid2168
  · exact Aux210LightWAt1908t2302Part16.paid2170
  · exact Aux210LightWAt1908t2302Part16.paid2172
  · exact Aux210LightWAt1908t2302Part16.paid2174
  · exact Aux210LightWAt1908t2302Part16.paid2176
  · exact Aux210LightWAt1908t2302Part16.paid2178
  · exact Aux210LightWAt1908t2302Part17.paid2180
  · exact Aux210LightWAt1908t2302Part17.paid2182
  · exact Aux210LightWAt1908t2302Part17.paid2184
  · exact Aux210LightWAt1908t2302Part17.paid2186
  · exact Aux210LightWAt1908t2302Part17.paid2188
  · exact Aux210LightWAt1908t2302Part17.paid2190
  · exact Aux210LightWAt1908t2302Part17.paid2192
  · exact Aux210LightWAt1908t2302Part17.paid2194
  · exact Aux210LightWAt1908t2302Part18.paid2196
  · exact Aux210LightWAt1908t2302Part18.paid2198
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part18.paid2200
  · exact Aux210LightWAt1908t2302Part18.paid2202
  · exact Aux210LightWAt1908t2302Part18.paid2204
  · exact Aux210LightWAt1908t2302Part18.paid2206
  · exact Aux210LightWAt1908t2302Part18.paid2208
  · exact Aux210LightWAt1908t2302Part18.paid2210
  · exact Aux210LightWAt1908t2302Part19.paid2212
  · exact Aux210LightWAt1908t2302Part19.paid2214
  · exact Aux210LightWAt1908t2302Part19.paid2216
  · exact Aux210LightWAt1908t2302Part19.paid2218
  · exact Aux210LightWAt1908t2302Part19.paid2220
  · exact Aux210LightWAt1908t2302Part19.paid2222
  · exact Aux210LightWAt1908t2302Part19.paid2224
  · exact Aux210LightWAt1908t2302Part19.paid2226
  · exact Aux210LightWAt1908t2302Part20.paid2228
  · exact Aux210LightWAt1908t2302Part20.paid2230
  · exact Aux210LightWAt1908t2302Part20.paid2232
  · exact Aux210LightWAt1908t2302Part20.paid2234
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part20.paid2236
  · exact Aux210LightWAt1908t2302Part20.paid2238
  · exact Aux210LightWAt1908t2302Part20.paid2240
  · exact Aux210LightWAt1908t2302Part20.paid2242
  · exact Aux210LightWAt1908t2302Part21.paid2244
  · exact Aux210LightWAt1908t2302Part21.paid2246
  · exact Aux210LightWAt1908t2302Part21.paid2248
  · exact Aux210LightWAt1908t2302Part21.paid2250
  · exact Aux210LightWAt1908t2302Part21.paid2252
  · exact Aux210LightWAt1908t2302Part21.paid2254
  · exact Aux210LightWAt1908t2302Part21.paid2256
  · exact Aux210LightWAt1908t2302Part21.paid2258
  · exact Aux210LightWAt1908t2302Part22.paid2260
  · exact Aux210LightWAt1908t2302Part22.paid2262
  · exact Aux210LightWAt1908t2302Part22.paid2264
  · exact Aux210LightWAt1908t2302Part22.paid2266
  · exact Aux210LightWAt1908t2302Part22.paid2268
  · exact Aux210LightWAt1908t2302Part22.paid2270
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 610) :
    PrimeHeightJob Aux210.row Aux210.job (Aux210.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux210LightWAt1908t2302Part22.paid2272
  · exact Aux210LightWAt1908t2302Part22.paid2274
  · exact Aux210LightWAt1908t2302Part23.paid2276
  · exact Aux210LightWAt1908t2302Part23.paid2278
  · exact Aux210LightWAt1908t2302Part23.paid2280
  · exact Aux210LightWAt1908t2302Part23.paid2282
  · exact Aux210LightWAt1908t2302Part23.paid2284
  · exact Aux210LightWAt1908t2302Part23.paid2286
  · exact Aux210LightWAt1908t2302Part23.paid2288
  · exact Aux210LightWAt1908t2302Part23.paid2290
  · exact Aux210LightWAt1908t2302Part24.paid2292
  · exact Aux210LightWAt1908t2302Part24.paid2294
  · exact Aux210LightWAt1908t2302Part24.paid2296
  · exact Aux210LightWAt1908t2302Part24.paid2298
  · exact Aux210LightWAt1908t2302Part24.paid2300
  · exact Aux210LightWAt1908t2302Part24.paid2302
end ClosedCusp.Aux210Funding
end

-- SmoothPrices.MiddleAux.R210.Complete
section
namespace ClosedCusp.Aux210Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux210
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
  Aux210.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow26At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow26At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (212:ℚ) at ht
  have e : 212=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux210Funding
namespace ClosedCusp.Aux210Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 210 211 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux210Funding
end
