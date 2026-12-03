import S8.MiddleRows.Wheel1559
import S8.MiddleRows.R208.B00
import S8.MiddleRows.R208.B19
import S8.MiddleRows.R208.B20
import S8.MiddleRows.R208.B21
import S8.MiddleRows.R208.B22
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R208.Wheel01
section
section
namespace ClosedCusp.Aux208LightWAt1904t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At208To209Span6 Aux208WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2016
private def C2016p0q : List (ℕ×ℕ) := [(104,15805),(107,15858),(120,15913),(113,15967),(133,16027),(142,16083),(152,16152),(186,16217),(192,16305),(215,16400),(242,16497),(253,16607),(284,16731),(286,16858),(324,17000),(0,17150)]
private def C2016p0 := absTableU 4 31248 C2016p0q
private theorem C2016p0Bound : p1559.wheel.CapTable C2016p0 := QuotientTable.certify_fast p1559 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1559 31248 C2016p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1559 (by decide +kernel)
private def C2016p1q : List (ℕ×ℕ) := [(358,17314),(362,17489),(121,17661),(0,17717)]
private def C2016p1 := absTableU 4 34479 C2016p1q
private theorem C2016p1Bound : p1559.wheel.CapTable C2016p1 := QuotientTable.certify_fast p1559 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1559 34479 C2016p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1559 (by decide +kernel)
def C2016 : List (ℕ×ℕ) := (C2016p0++C2016p1)
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1288877081797000000 265299000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1559.wheel.CapTable C2016 := (PhysicalCap.append C2016p0Bound C2016p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
private def C2018p0q : List (ℕ×ℕ) := [(73,14810),(90,14857),(111,14900),(113,14952),(111,15008),(128,15068),(153,15125),(171,15188),(178,15270),(197,15356),(219,15449),(229,15550),(242,15661),(242,15779),(261,15901),(0,16024)]
private def C2018p0 := absTableU 4 29157 C2018p0q
private theorem C2018p0Bound : p1559.wheel.CapTable C2018p0 := QuotientTable.certify_fast p1559 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1559 29157 C2018p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1559 (by decide +kernel)
private def C2018p1q : List (ℕ×ℕ) := [(317,16151),(289,16296),(336,16433),(0,16580)]
private def C2018p1 := absTableU 4 31972 C2018p1q
private theorem C2018p1Bound : p1559.wheel.CapTable C2018p1 := QuotientTable.certify_fast p1559 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1559 31972 C2018p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1559 (by decide +kernel)
def C2018 : List (ℕ×ℕ) := (C2018p0++C2018p1)
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1286112066938000000 264696000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1559.wheel.CapTable C2018 := (PhysicalCap.append C2018p0Bound C2018p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(165,13807),(154,13857),(189,13890),(193,13939),(243,13981),(271,14036),(300,14098),(308,14163),(344,14242),(374,14324),(386,14412),(448,14505),(441,14607),(468,14717),(541,14830),(0,14949)]
private def C2020p0 := absTableU 2 54330 C2020p0q
private theorem C2020p0Bound : p1559.wheel.CapTable C2020p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 54330 C2020p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(539,15090),(660,15222),(376,15383),(0,15464)]
private def C2020p1 := absTableU 2 59772 C2020p1q
private theorem C2020p1Bound : p1559.wheel.CapTable C2020p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 59772 C2020p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++C2020p1)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1277475553405000000 264095000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1559.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound C2020p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(156,12914),(209,12954),(248,13007),(275,13061),(281,13127),(257,13195),(327,13265),(314,13335),(380,13418),(403,13499),(409,13598),(446,13698),(444,13805),(499,13919),(564,14034),(0,14159)]
private def C2022p0 := absTableU 2 50603 C2022p0q
private theorem C2022p0Bound : p1559.wheel.CapTable C2022p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 50603 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(590,14306),(164,14442),(0,14477)]
private def C2022p1 := absTableU 2 56415 C2022p1q
private theorem C2022p1Bound : p1559.wheel.CapTable C2022p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 56415 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++C2022p1)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1274579148786000000 263495000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1559.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound C2022p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(170,12120),(182,12160),(221,12204),(214,12255),(271,12307),(265,12366),(287,12433),(298,12506),(322,12579),(379,12648),(432,12738),(478,12838),(537,12947),(518,13071),(596,13204),(0,13342)]
private def C2024p0 := absTableU 2 47202 C2024p0q
private theorem C2024p0Bound : p1559.wheel.CapTable C2024p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 47202 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(356,13472),(0,13555)]
private def C2024p1 := absTableU 2 52920 C2024p1q
private theorem C2024p1Bound : p1559.wheel.CapTable C2024p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 52920 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++C2024p1)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1272468358159000000 262898000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1559.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound C2024p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(126,11350),(153,11382),(146,11416),(165,11457),(177,11496),(205,11540),(222,11585),(265,11638),(272,11695),(318,11765),(298,11837),(341,11916),(371,11997),(385,12085),(421,12180),(0,12278)]
private def C2026p0 := absTableU 2 43998 C2026p0q
private theorem C2026p0Bound : p1559.wheel.CapTable C2026p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 43998 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(478,12391),(492,12508),(331,12619),(0,12695)]
private def C2026p1 := absTableU 2 48345 C2026p1q
private theorem C2026p1Bound : p1559.wheel.CapTable C2026p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 48345 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++C2026p1)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1268806319693000000 262302000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1559.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound C2026p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(124,10617),(129,10649),(164,10684),(164,10722),(165,10763),(205,10806),(217,10851),(229,10907),(269,10962),(275,11022),(323,11093),(332,11165),(375,11248),(379,11335),(422,11434),(0,11533)]
private def C2028p0 := absTableU 2 40973 C2028p0q
private theorem C2028p0Bound : p1559.wheel.CapTable C2028p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 40973 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(508,11640),(555,11758),(0,11889)]
private def C2028p1 := absTableU 2 45202 C2028p1q
private theorem C2028p1Bound : p1559.wheel.CapTable C2028p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 45202 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++C2028p1)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1266101596926000000 261708000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p1559.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound C2028p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(135,9959),(127,9994),(157,10028),(169,10061),(192,10100),(233,10144),(230,10199),(237,10260),(258,10318),(289,10381),(337,10447),(340,10526),(358,10613),(379,10703),(393,10797),(0,10891)]
private def C2030p0 := absTableU 2 38238 C2030p0q
private theorem C2030p0Bound : p1559.wheel.CapTable C2030p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 38238 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(432,10998),(141,11105),(0,11139)]
private def C2030p1 := absTableU 2 42541 C2030p1q
private theorem C2030p1Bound : p1559.wheel.CapTable C2030p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 42541 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++C2030p1)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1262902309507000000 261116000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p1559.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound C2030p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux208LightWAt1904t2302Part7
end
section
namespace ClosedCusp.Aux208LightWAt1904t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At208To209Span6 Aux208WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(145,9334),(141,9373),(138,9411),(174,9444),(173,9485),(176,9529),(206,9576),(227,9622),(264,9676),(281,9737),(292,9807),(326,9877),(314,9957),(386,10038),(417,10126),(0,10223)]
private def C2032p0 := absTableU 2 35680 C2032p0q
private theorem C2032p0Bound : p1559.wheel.CapTable C2032p0 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 35680 C2032p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(394,10334),(0,10426)]
private def C2032p1 := absTableU 2 39785 C2032p1q
private theorem C2032p1Bound : p1559.wheel.CapTable C2032p1 := QuotientTable.certify_fast p1559 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1559 39785 C2032p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1559 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := (C2032p0++C2032p1)
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1260085695616000000 260525000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p1559.wheel.CapTable C2032 := (PhysicalCap.append C2032p0Bound C2032p1Bound)
  exact RowWheel.cap_paid (domain:=p1559.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(108,8735),(117,8765),(148,8794),(160,8840),(165,8878),(166,8915),(184,8965),(214,9011),(227,9058),(254,9117),(277,9176),(321,9245),(316,9318),(354,9402),(376,9483),(0,9581)]
private def C2034p0 := absTableU 2 33243 C2034p0q
private theorem C2034p0Bound : p113.wheel.CapTable C2034p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33243 C2034p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(452,9662),(0,9765)]
private def C2034p1 := absTableU 2 36990 C2034p1q
private theorem C2034p1Bound : p113.wheel.CapTable C2034p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 36990 C2034p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := (C2034p0++C2034p1)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1257856332654000000 259937000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p113.wheel.CapTable C2034 := (PhysicalCap.append C2034p0Bound C2034p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
private def C2036p0q : List (ℕ×ℕ) := [(114,8180),(173,8206),(166,8252),(188,8298),(203,8343),(185,8393),(221,8447),(214,8495),(226,8555),(275,8612),(300,8670),(327,8741),(353,8826),(347,8912),(379,9007),(0,9096)]
private def C2036p0 := absTableU 2 30981 C2036p0q
private theorem C2036p0Bound : p113.wheel.CapTable C2036p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30981 C2036p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p1q : List (ℕ×ℕ) := [(0,9152)]
private def C2036p1 := absTableU 2 34893 C2036p1q
private theorem C2036p1Bound : p113.wheel.CapTable C2036p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34893 C2036p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2036 : List (ℕ×ℕ) := (C2036p0++C2036p1)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1254272132589000000 259350000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p113.wheel.CapTable C2036 := (PhysicalCap.append C2036p0Bound C2036p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl .leaf job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(67,7663),(43,7674),(19,7685),(43,7692),(26,7701),(3,7708),(29,7709),(32,7718),(17,7723),(7,7729),(8,7730),(42,7734),(10,7741),(12,7745),(10,7750),(35,7752),(34,7762),(25,7766),(1,7773),(3,7775),(2,7778),(20,7780),(19,7785),(27,7790),(4,7796),(11,7798),(0,7799),(3,7800),(11,7801),(27,7803),(11,7809),(4,7815),(1,7818),(2,7819),(4,7820),(15,7822),(4,7824),(11,7825),(14,7828),(15,7831),(13,7834),(8,7835),(0,7837),(19,7838),(4,7841),(6,7843),(0,7847),(29,7848),(17,7852),(10,7855),(2,7857),(27,7859),(10,7866),(2,7869),(12,7870),(2,7875),(4,7876),(18,7877),(29,7881),(2,7887),(2,7888),(1,7889),(2,7890),(9,7891),(10,7895),(10,7897),(9,7901),(21,7902),(1,7907),(3,7908),(6,7909),(7,7911),(10,7915),(7,7917),(10,7919),(8,7922),(1,7924),(2,7925),(0,7926),(23,7927),(5,7929),(1,7931),(23,7932),(15,7934),(4,7938),(9,7939),(3,7941),(5,7942),(25,7944),(3,7946),(6,7948),(17,7952),(1,7957),(2,7958),(3,7959),(7,7961),(21,7965),(5,7967),(4,7969),(1,7971),(25,7972),(8,7978),(2,7981),(5,7983),(5,7984),(2,7985),(15,7987),(10,7992),(9,7994),(1,7997),(12,7998),(7,7999),(2,8000),(4,8002),(3,8004),(7,8005),(6,8009),(0,8012),(5,8013),(22,8014),(2,8017),(9,8018),(11,8020),(10,8023),(2,8025),(5,8026),(0,8028),(17,8029),(5,8031),(5,8032),(30,8034),(1,8041),(4,8042),(3,8043),(4,8045),(8,8047),(0,8049),(7,8050),(38,8052),(2,8057),(12,8059),(10,8061),(2,8063),(14,8064),(2,8065),(0,8066),(1,8067),(3,8069),(5,8070),(0,8071),(3,8073),(9,8076),(38,8077),(10,8086),(5,8087),(0,8089),(4,8090),(6,8093),(1,8096),(5,8097),(14,8098),(4,8104),(6,8106),(15,8108),(1,8112),(0,8113),(31,8114),(2,8120),(18,8121),(6,8126),(10,8127),(8,8130),(4,8133),(10,8135),(3,8136),(14,8137),(0,8143),(6,8144),(4,8145),(1,8147),(0,8148),(9,8149),(21,8150),(14,8152),(26,8154),(0,8159),(11,8160),(16,8163),(0,8168),(8,8169),(31,8172),(3,8178),(1,8180),(33,8181),(4,8183),(10,8183),(3,8185),(18,8187),(2,8190),(35,8192),(7,8198),(13,8201),(5,8205),(1,8206),(10,8208),(27,8211),(1,8213),(20,8214),(6,8222),(22,8226),(6,8232),(20,8233),(4,8239),(1,8241),(3,8242),(1,8245),(28,8246),(8,8250),(8,8252),(12,8255),(2,8260),(6,8261),(11,8262),(44,8265),(19,8277),(2,8281),(10,8282),(3,8285),(9,8286),(21,8288),(2,8295),(1,8296),(12,8297),(1,8303),(29,8304),(14,8310),(23,8314),(13,8320),(7,8324),(13,8327),(3,8330),(10,8332),(26,8335),(24,8340),(25,8343),(8,8349),(2,8352),(6,8354),(4,8357),(11,8359),(14,8363),(0,8365),(58,8365),(32,8378),(3,8387),(4,8389),(24,8392),(19,8396),(57,8401),(28,8416),(8,8422),(23,8426),(20,8436),(8,8439),(10,8441),(5,8444),(48,8446),(20,8459),(26,8463),(56,8467),(45,8481),(16,8490),(29,8494),(56,8502),(77,8517),(26,8538),(103,8545),(0,8573)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(67,7663),(43,7674),(19,7685),(43,7692),(26,7701),(3,7708),(29,7709),(32,7718),(17,7723),(7,7729),(8,7730),(42,7734),(10,7741),(12,7745),(10,7750),(35,7752)]
private def wheel2038At0Caps := absTableU 2 28828 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28828 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(34,7762),(25,7766),(1,7773),(3,7775),(2,7778),(20,7780),(19,7785),(27,7790),(4,7796),(11,7798),(0,7799),(3,7800),(11,7801),(27,7803),(11,7809),(4,7815)]
private def wheel2038At16Caps := absTableU 2 29247 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29247 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(1,7818),(2,7819),(4,7820),(15,7822),(4,7824),(11,7825),(14,7828),(15,7831),(13,7834),(8,7835),(0,7837),(19,7838),(4,7841),(6,7843),(0,7847),(29,7848)]
private def wheel2038At32Caps := absTableU 2 29465 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29465 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(17,7852),(10,7855),(2,7857),(27,7859),(10,7866),(2,7869),(12,7870),(2,7875),(4,7876),(18,7877),(29,7881),(2,7887),(2,7888),(1,7889),(2,7890),(9,7891)]
private def wheel2038At48Caps := absTableU 2 29626 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29626 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(10,7895),(10,7897),(9,7901),(21,7902),(1,7907),(3,7908),(6,7909),(7,7911),(10,7915),(7,7917),(10,7919),(8,7922),(1,7924),(2,7925),(0,7926),(23,7927)]
private def wheel2038At64Caps := absTableU 2 29791 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29791 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(5,7929),(1,7931),(23,7932),(15,7934),(4,7938),(9,7939),(3,7941),(5,7942),(25,7944),(3,7946),(6,7948),(17,7952),(1,7957),(2,7958),(3,7959),(7,7961)]
private def wheel2038At80Caps := absTableU 2 29935 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29935 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(21,7965),(5,7967),(4,7969),(1,7971),(25,7972),(8,7978),(2,7981),(5,7983),(5,7984),(2,7985),(15,7987),(10,7992),(9,7994),(1,7997),(12,7998),(7,7999)]
private def wheel2038At96Caps := absTableU 2 30080 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30080 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(2,8000),(4,8002),(3,8004),(7,8005),(6,8009),(0,8012),(5,8013),(22,8014),(2,8017),(9,8018),(11,8020),(10,8023),(2,8025),(5,8026),(0,8028),(17,8029)]
private def wheel2038At112Caps := absTableU 2 30228 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30228 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(5,8031),(5,8032),(30,8034),(1,8041),(4,8042),(3,8043),(4,8045),(8,8047),(0,8049),(7,8050),(38,8052),(2,8057),(12,8059),(10,8061),(2,8063),(14,8064)]
private def wheel2038At128Caps := absTableU 2 30349 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30349 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(2,8065),(0,8066),(1,8067),(3,8069),(5,8070),(0,8071),(3,8073),(9,8076),(38,8077),(10,8086),(5,8087),(0,8089),(4,8090),(6,8093),(1,8096),(5,8097)]
private def wheel2038At144Caps := absTableU 2 30510 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30510 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(14,8098),(4,8104),(6,8106),(15,8108),(1,8112),(0,8113),(31,8114),(2,8120),(18,8121),(6,8126),(10,8127),(8,8130),(4,8133),(10,8135),(3,8136),(14,8137)]
private def wheel2038At160Caps := absTableU 2 30618 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30618 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(0,8143),(6,8144),(4,8145),(1,8147),(0,8148),(9,8149),(21,8150),(14,8152),(26,8154),(0,8159),(11,8160),(16,8163),(0,8168),(8,8169),(31,8172),(3,8178)]
private def wheel2038At176Caps := absTableU 2 30780 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30780 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(1,8180),(33,8181),(4,8183),(10,8183),(3,8185),(18,8187),(2,8190),(35,8192),(7,8198),(13,8201),(5,8205),(1,8206),(10,8208),(27,8211),(1,8213),(20,8214)]
private def wheel2038At192Caps := absTableU 2 30946 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30946 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(6,8222),(22,8226),(6,8232),(20,8233),(4,8239),(1,8241),(3,8242),(1,8245),(28,8246),(8,8250),(8,8252),(12,8255),(2,8260),(6,8261),(11,8262),(44,8265)]
private def wheel2038At208Caps := absTableU 2 31152 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31152 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(19,8277),(2,8281),(10,8282),(3,8285),(9,8286),(21,8288),(2,8295),(1,8296),(12,8297),(1,8303),(29,8304),(14,8310),(23,8314),(13,8320),(7,8324),(13,8327)]
private def wheel2038At224Caps := absTableU 2 31350 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31350 wheel2038At224Qs (by decide +kernel)
private def wheel2038At240Qs : List (ℕ×ℕ) := [(3,8330),(10,8332),(26,8335),(24,8340),(25,8343),(8,8349),(2,8352),(6,8354),(4,8357),(11,8359),(14,8363),(0,8365),(58,8365),(32,8378),(3,8387),(4,8389)]
private def wheel2038At240Caps := absTableU 2 31545 wheel2038At240Qs
private theorem wheel2038At240 : p109.wheel.CapTable wheel2038At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31545 wheel2038At240Qs (by decide +kernel)
private def wheel2038At256Qs : List (ℕ×ℕ) := [(24,8392),(19,8396),(57,8401),(28,8416),(8,8422),(23,8426),(20,8436),(8,8439),(10,8441),(5,8444),(48,8446),(20,8459),(26,8463),(56,8467),(45,8481),(16,8490)]
private def wheel2038At256Caps := absTableU 2 31791 wheel2038At256Qs
private theorem wheel2038At256 : p109.wheel.CapTable wheel2038At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31791 wheel2038At256Qs (by decide +kernel)
private def wheel2038At272Qs : List (ℕ×ℕ) := [(29,8494),(56,8502),(77,8517),(26,8538),(103,8545),(0,8573)]
private def wheel2038At272Caps := absTableU 2 32220 wheel2038At272Qs
private theorem wheel2038At272 : p109.wheel.CapTable wheel2038At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 32220 wheel2038At272Qs (by decide +kernel)
def C2038 : List (ℕ×ℕ) := [wheel2038At0Caps,wheel2038At16Caps,wheel2038At32Caps,wheel2038At48Caps,wheel2038At64Caps,wheel2038At80Caps,wheel2038At96Caps,wheel2038At112Caps,wheel2038At128Caps,wheel2038At144Caps,wheel2038At160Caps,wheel2038At176Caps,wheel2038At192Caps,wheel2038At208Caps,wheel2038At224Caps,wheel2038At240Caps,wheel2038At256Caps,wheel2038At272Caps].flatten
private theorem caps2038 : p109.wheel.CapTable C2038 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2038At256 item hit
  · exact wheel2038At272 item hit
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1243126906307000000 258764000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(56,7182),(42,7196),(14,7203),(43,7211),(11,7220),(8,7224),(29,7226),(1,7235),(25,7237),(13,7244),(23,7248),(5,7250),(36,7253),(23,7259),(1,7265),(6,7266),(39,7267),(6,7277),(7,7279),(33,7281),(2,7287),(18,7288),(13,7294),(2,7296),(26,7298),(4,7303),(12,7305),(14,7308),(3,7311),(9,7312),(4,7317),(4,7319),(2,7320),(26,7323),(9,7329),(20,7331),(1,7333),(2,7334),(5,7336),(3,7337),(9,7339),(13,7341),(7,7348),(2,7350),(3,7351),(14,7353),(1,7358),(12,7359),(1,7361),(5,7362),(19,7363),(6,7364),(0,7365),(26,7366),(1,7370),(12,7371),(14,7373),(31,7375),(0,7383),(11,7384),(1,7387),(5,7388),(6,7390),(1,7392),(17,7393),(24,7399),(10,7404),(0,7407),(12,7408),(10,7409),(1,7410),(1,7412),(7,7413),(14,7414),(5,7416),(7,7420),(3,7423),(1,7425),(6,7426),(9,7428),(11,7430),(9,7432),(4,7433),(0,7435),(11,7436),(30,7439),(4,7442),(9,7443),(8,7445),(6,7446),(2,7448),(12,7449),(9,7452),(7,7454),(9,7456),(1,7458),(9,7459),(6,7462),(11,7464),(3,7467),(17,7468),(0,7471),(17,7472),(7,7478),(36,7481),(13,7488),(0,7491),(17,7492),(22,7496),(8,7499),(3,7501),(0,7502),(3,7503),(2,7505),(11,7508),(9,7511),(4,7515),(27,7517),(7,7522),(3,7523),(1,7524),(12,7525),(15,7529),(6,7534),(11,7535),(15,7538),(7,7542),(0,7544),(8,7545),(10,7546),(21,7548),(7,7552),(2,7555),(4,7556),(14,7557),(2,7560),(6,7561),(4,7563),(11,7565),(9,7569),(2,7571),(17,7572),(14,7577),(3,7580),(9,7582),(6,7585),(3,7588),(23,7590),(10,7594),(1,7599),(1,7601),(4,7602),(11,7603),(2,7605),(12,7606),(9,7608),(7,7609),(13,7612),(17,7615),(11,7618),(5,7619),(16,7622),(1,7628),(8,7629),(2,7631),(2,7632),(5,7633),(5,7636),(2,7639),(5,7640),(31,7643),(4,7648),(12,7649),(17,7652),(3,7656),(3,7658),(10,7659),(28,7663),(23,7664),(3,7670),(7,7671),(2,7673),(6,7674),(11,7676),(1,7678),(2,7679),(0,7680),(38,7681),(4,7692),(8,7694),(1,7696),(11,7696),(18,7698),(5,7702),(8,7705),(15,7707),(28,7710),(5,7719),(24,7720),(14,7723),(2,7727),(13,7729),(3,7733),(25,7735),(5,7736),(9,7737),(2,7741),(10,7742),(57,7746),(4,7763),(17,7764),(11,7765),(0,7767),(16,7768),(11,7771),(0,7777),(7,7778),(24,7781),(2,7788),(57,7788),(32,7801),(7,7807),(1,7810),(5,7811),(2,7813),(3,7815),(41,7816),(28,7827),(3,7834),(23,7834),(28,7838),(37,7845),(4,7854),(19,7854),(2,7857),(66,7859),(4,7879),(15,7879),(66,7884),(6,7901),(26,7902),(10,7908),(39,7911),(8,7923),(8,7925),(95,7928),(25,7946),(67,7948),(1,7968),(96,7969),(94,7997),(1,8021),(0,8022)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(56,7182),(42,7196),(14,7203),(43,7211),(11,7220),(8,7224),(29,7226),(1,7235),(25,7237),(13,7244),(23,7248),(5,7250),(36,7253),(23,7259),(1,7265),(6,7266)]
private def wheel2040At0Caps := absTableU 2 26886 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26886 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(39,7267),(6,7277),(7,7279),(33,7281),(2,7287),(18,7288),(13,7294),(2,7296),(26,7298),(4,7303),(12,7305),(14,7308),(3,7311),(9,7312),(4,7317),(4,7319)]
private def wheel2040At16Caps := absTableU 2 27238 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27238 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(2,7320),(26,7323),(9,7329),(20,7331),(1,7333),(2,7334),(5,7336),(3,7337),(9,7339),(13,7341),(7,7348),(2,7350),(3,7351),(14,7353),(1,7358),(12,7359)]
private def wheel2040At32Caps := absTableU 2 27450 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27450 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(1,7361),(5,7362),(19,7363),(6,7364),(0,7365),(26,7366),(1,7370),(12,7371),(14,7373),(31,7375),(0,7383),(11,7384),(1,7387),(5,7388),(6,7390),(1,7392)]
private def wheel2040At48Caps := absTableU 2 27595 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27595 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(17,7393),(24,7399),(10,7404),(0,7407),(12,7408),(10,7409),(1,7410),(1,7412),(7,7413),(14,7414),(5,7416),(7,7420),(3,7423),(1,7425),(6,7426),(9,7428)]
private def wheel2040At64Caps := absTableU 2 27750 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27750 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(11,7430),(9,7432),(4,7433),(0,7435),(11,7436),(30,7439),(4,7442),(9,7443),(8,7445),(6,7446),(2,7448),(12,7449),(9,7452),(7,7454),(9,7456),(1,7458)]
private def wheel2040At80Caps := absTableU 2 27893 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27893 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(9,7459),(6,7462),(11,7464),(3,7467),(17,7468),(0,7471),(17,7472),(7,7478),(36,7481),(13,7488),(0,7491),(17,7492),(22,7496),(8,7499),(3,7501),(0,7502)]
private def wheel2040At96Caps := absTableU 2 28041 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28041 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(3,7503),(2,7505),(11,7508),(9,7511),(4,7515),(27,7517),(7,7522),(3,7523),(1,7524),(12,7525),(15,7529),(6,7534),(11,7535),(15,7538),(7,7542),(0,7544)]
private def wheel2040At112Caps := absTableU 2 28226 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28226 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(8,7545),(10,7546),(21,7548),(7,7552),(2,7555),(4,7556),(14,7557),(2,7560),(6,7561),(4,7563),(11,7565),(9,7569),(2,7571),(17,7572),(14,7577),(3,7580)]
private def wheel2040At128Caps := absTableU 2 28375 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28375 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(9,7582),(6,7585),(3,7588),(23,7590),(10,7594),(1,7599),(1,7601),(4,7602),(11,7603),(2,7605),(12,7606),(9,7608),(7,7609),(13,7612),(17,7615),(11,7618)]
private def wheel2040At144Caps := absTableU 2 28525 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28525 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(5,7619),(16,7622),(1,7628),(8,7629),(2,7631),(2,7632),(5,7633),(5,7636),(2,7639),(5,7640),(31,7643),(4,7648),(12,7649),(17,7652),(3,7656),(3,7658)]
private def wheel2040At160Caps := absTableU 2 28680 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28680 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(10,7659),(28,7663),(23,7664),(3,7670),(7,7671),(2,7673),(6,7674),(11,7676),(1,7678),(2,7679),(0,7680),(38,7681),(4,7692),(8,7694),(1,7696),(11,7696)]
private def wheel2040At176Caps := absTableU 2 28817 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28817 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(18,7698),(5,7702),(8,7705),(15,7707),(28,7710),(5,7719),(24,7720),(14,7723),(2,7727),(13,7729),(3,7733),(25,7735),(5,7736),(9,7737),(2,7741),(10,7742)]
private def wheel2040At192Caps := absTableU 2 28988 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28988 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(57,7746),(4,7763),(17,7764),(11,7765),(0,7767),(16,7768),(11,7771),(0,7777),(7,7778),(24,7781),(2,7788),(57,7788),(32,7801),(7,7807),(1,7810),(5,7811)]
private def wheel2040At208Caps := absTableU 2 29190 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29190 wheel2040At208Qs (by decide +kernel)
private def wheel2040At224Qs : List (ℕ×ℕ) := [(2,7813),(3,7815),(41,7816),(28,7827),(3,7834),(23,7834),(28,7838),(37,7845),(4,7854),(19,7854),(2,7857),(66,7859),(4,7879),(15,7879),(66,7884),(6,7901)]
private def wheel2040At224Caps := absTableU 2 29457 wheel2040At224Qs
private theorem wheel2040At224 : p109.wheel.CapTable wheel2040At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29457 wheel2040At224Qs (by decide +kernel)
private def wheel2040At240Qs : List (ℕ×ℕ) := [(26,7902),(10,7908),(39,7911),(8,7923),(8,7925),(95,7928),(25,7946),(67,7948),(1,7968),(96,7969),(94,7997),(1,8021),(0,8022)]
private def wheel2040At240Caps := absTableU 2 29820 wheel2040At240Qs
private theorem wheel2040At240 : p109.wheel.CapTable wheel2040At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29820 wheel2040At240Qs (by decide +kernel)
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
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1240500885142000000 258181000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(69,6735),(12,6754),(59,6758),(1,6774),(14,6775),(51,6781),(5,6793),(19,6795),(27,6801),(4,6809),(3,6811),(16,6813),(24,6815),(5,6822),(8,6824),(19,6827),(9,6832),(4,6835),(4,6837),(14,6839),(2,6843),(14,6844),(7,6849),(4,6852),(24,6854),(7,6857),(11,6859),(25,6862),(30,6865),(1,6869),(25,6871),(7,6875),(25,6877),(6,6883),(21,6884),(4,6888),(3,6890),(19,6891),(8,6896),(26,6902),(3,6909),(1,6911),(5,6912),(3,6915),(2,6916),(37,6918),(11,6923),(18,6924),(4,6927),(0,6928),(5,6929),(7,6930),(5,6931),(6,6933),(4,6936),(18,6937),(1,6942),(12,6943),(25,6946),(12,6950),(6,6954),(0,6958),(11,6959),(4,6961),(1,6962),(1,6963),(20,6964),(6,6967),(20,6970),(38,6974),(1,6979),(14,6980),(0,6983),(4,6984),(8,6985),(8,6989),(9,6990),(2,6993),(3,6995),(25,6996),(29,6999),(3,7005),(3,7007),(5,7009),(4,7010),(3,7011),(8,7013),(14,7017),(1,7021),(16,7022),(14,7026),(1,7028),(2,7030),(5,7031),(3,7034),(4,7035),(32,7036),(2,7045),(1,7046),(10,7047),(7,7049),(3,7050),(6,7052),(14,7054),(1,7057),(8,7058),(1,7061),(21,7062),(11,7067),(1,7071),(10,7072),(1,7074),(4,7075),(0,7076),(1,7077),(4,7078),(15,7079),(26,7082),(6,7085),(17,7087),(10,7091),(29,7095),(17,7098),(11,7105),(3,7107),(1,7109),(5,7110),(15,7112),(9,7116),(9,7118),(0,7121),(29,7122),(7,7126),(6,7129),(1,7133),(4,7134),(29,7136),(8,7140),(1,7142),(0,7143),(10,7144),(6,7149),(19,7152),(1,7156),(0,7157),(11,7158),(1,7160),(32,7161),(11,7172),(2,7173),(2,7175),(17,7176),(11,7179),(2,7182),(0,7183),(10,7184),(17,7185),(2,7190),(0,7191),(28,7192),(0,7199),(32,7200),(4,7203),(8,7206),(2,7209),(4,7212),(33,7215),(6,7219),(1,7221),(5,7222),(13,7224),(10,7228),(4,7232),(6,7233),(8,7234),(16,7239),(60,7243),(16,7254),(0,7256),(11,7257),(4,7260),(12,7261),(1,7265),(18,7266),(3,7273),(12,7276),(10,7277),(67,7277),(7,7292),(8,7295),(0,7296),(7,7297),(23,7300),(12,7304),(3,7307),(18,7309),(8,7313),(8,7318),(0,7320),(28,7322),(44,7329),(3,7338),(37,7340),(14,7354),(33,7359),(13,7364),(0,7365),(72,7366),(2,7378),(10,7379),(4,7382),(44,7385),(23,7399),(7,7403),(40,7405),(39,7414),(1,7428),(31,7428),(7,7433),(46,7437),(37,7444),(50,7451),(45,7465),(42,7475),(82,7487),(6,7507),(0,7509)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(69,6735),(12,6754),(59,6758),(1,6774),(14,6775),(51,6781),(5,6793),(19,6795),(27,6801),(4,6809),(3,6811),(16,6813),(24,6815),(5,6822),(8,6824),(19,6827)]
private def wheel2042At0Caps := absTableU 2 25103 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25103 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(9,6832),(4,6835),(4,6837),(14,6839),(2,6843),(14,6844),(7,6849),(4,6852),(24,6854),(7,6857),(11,6859),(25,6862),(30,6865),(1,6869),(25,6871),(7,6875)]
private def wheel2042At16Caps := absTableU 2 25455 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25455 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(25,6877),(6,6883),(21,6884),(4,6888),(3,6890),(19,6891),(8,6896),(26,6902),(3,6909),(1,6911),(5,6912),(3,6915),(2,6916),(37,6918),(11,6923),(18,6924)]
private def wheel2042At32Caps := absTableU 2 25659 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25659 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(4,6927),(0,6928),(5,6929),(7,6930),(5,6931),(6,6933),(4,6936),(18,6937),(1,6942),(12,6943),(25,6946),(12,6950),(6,6954),(0,6958),(11,6959),(4,6961)]
private def wheel2042At48Caps := absTableU 2 25867 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25867 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(1,6962),(1,6963),(20,6964),(6,6967),(20,6970),(38,6974),(1,6979),(14,6980),(0,6983),(4,6984),(8,6985),(8,6989),(9,6990),(2,6993),(3,6995),(25,6996)]
private def wheel2042At64Caps := absTableU 2 26003 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26003 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(29,6999),(3,7005),(3,7007),(5,7009),(4,7010),(3,7011),(8,7013),(14,7017),(1,7021),(16,7022),(14,7026),(1,7028),(2,7030),(5,7031),(3,7034),(4,7035)]
private def wheel2042At80Caps := absTableU 2 26179 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26179 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(32,7036),(2,7045),(1,7046),(10,7047),(7,7049),(3,7050),(6,7052),(14,7054),(1,7057),(8,7058),(1,7061),(21,7062),(11,7067),(1,7071),(10,7072),(1,7074)]
private def wheel2042At96Caps := absTableU 2 26310 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26310 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(4,7075),(0,7076),(1,7077),(4,7078),(15,7079),(26,7082),(6,7085),(17,7087),(10,7091),(29,7095),(17,7098),(11,7105),(3,7107),(1,7109),(5,7110),(15,7112)]
private def wheel2042At112Caps := absTableU 2 26455 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26455 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(9,7116),(9,7118),(0,7121),(29,7122),(7,7126),(6,7129),(1,7133),(4,7134),(29,7136),(8,7140),(1,7142),(0,7143),(10,7144),(6,7149),(19,7152),(1,7156)]
private def wheel2042At128Caps := absTableU 2 26635 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26635 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(0,7157),(11,7158),(1,7160),(32,7161),(11,7172),(2,7173),(2,7175),(17,7176),(11,7179),(2,7182),(0,7183),(10,7184),(17,7185),(2,7190),(0,7191),(28,7192)]
private def wheel2042At144Caps := absTableU 2 26790 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26790 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(0,7199),(32,7200),(4,7203),(8,7206),(2,7209),(4,7212),(33,7215),(6,7219),(1,7221),(5,7222),(13,7224),(10,7228),(4,7232),(6,7233),(8,7234),(16,7239)]
private def wheel2042At160Caps := absTableU 2 26952 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26952 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(60,7243),(16,7254),(0,7256),(11,7257),(4,7260),(12,7261),(1,7265),(18,7266),(3,7273),(12,7276),(10,7277),(67,7277),(7,7292),(8,7295),(0,7296),(7,7297)]
private def wheel2042At176Caps := absTableU 2 27120 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27120 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(23,7300),(12,7304),(3,7307),(18,7309),(8,7313),(8,7318),(0,7320),(28,7322),(44,7329),(3,7338),(37,7340),(14,7354),(33,7359),(13,7364),(0,7365),(72,7366)]
private def wheel2042At192Caps := absTableU 2 27372 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27372 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(2,7378),(10,7379),(4,7382),(44,7385),(23,7399),(7,7403),(40,7405),(39,7414),(1,7428),(31,7428),(7,7433),(46,7437),(37,7444),(50,7451),(45,7465),(42,7475)]
private def wheel2042At208Caps := absTableU 2 27704 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27704 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(82,7487),(6,7507),(0,7509)]
private def wheel2042At224Caps := absTableU 2 28148 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28148 wheel2042At224Qs (by decide +kernel)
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
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1238407360142000000 257599000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(70,6304),(22,6318),(53,6322),(11,6337),(2,6340),(68,6342),(3,6358),(56,6360),(2,6375),(2,6376),(7,6377),(17,6380),(30,6381),(1,6391),(0,6392),(10,6393),(23,6395),(14,6399),(0,6406),(9,6407),(7,6409),(9,6412),(29,6414),(6,6419),(9,6421),(15,6423),(7,6426),(7,6429),(14,6433),(7,6435),(25,6439),(19,6442),(1,6447),(16,6448),(4,6450),(2,6452),(9,6454),(2,6456),(14,6458),(16,6461),(4,6467),(2,6470),(4,6471),(1,6473),(2,6474),(8,6475),(7,6476),(24,6479),(18,6480),(4,6485),(0,6486),(4,6487),(6,6488),(1,6490),(23,6492),(1,6498),(9,6499),(2,6503),(5,6504),(11,6505),(2,6507),(2,6508),(5,6510),(8,6512),(2,6513),(8,6515),(5,6517),(4,6519),(3,6520),(10,6521),(10,6522),(1,6526),(1,6527),(1,6528),(4,6529),(9,6531),(7,6533),(1,6534),(10,6535),(16,6537),(6,6540),(2,6541),(4,6543),(6,6545),(5,6547),(17,6549),(3,6553),(7,6554),(1,6555),(8,6556),(3,6557),(15,6559),(1,6562),(20,6563),(1,6565),(4,6566),(7,6568),(4,6569),(0,6570),(4,6571),(9,6572),(1,6574),(1,6575),(10,6576),(2,6578),(10,6579),(0,6581),(4,6582),(2,6584),(3,6585),(4,6587),(9,6588),(1,6591),(2,6592),(11,6593),(8,6595),(2,6597),(2,6598),(3,6600),(2,6601),(4,6602),(6,6603),(5,6605),(7,6608),(8,6611),(23,6615),(2,6616),(5,6617),(12,6619),(2,6620),(1,6621),(2,6622),(6,6623),(5,6625),(3,6626),(1,6627),(17,6628),(2,6632),(1,6634),(2,6635),(14,6636),(4,6640),(0,6641),(12,6642),(1,6644),(23,6645),(3,6649),(1,6650),(4,6651),(9,6653),(6,6655),(8,6657),(6,6660),(9,6661),(0,6662),(2,6663),(8,6664),(7,6665),(13,6667),(20,6672),(4,6675),(34,6677),(8,6682),(0,6683),(26,6684),(17,6693),(8,6697),(10,6700),(4,6702),(3,6703),(3,6704),(7,6706),(3,6708),(14,6709),(25,6714),(2,6720),(22,6722),(23,6726),(1,6733),(1,6733),(1,6734),(18,6735),(7,6737),(6,6740),(2,6741),(0,6742),(4,6743),(6,6744),(4,6747),(4,6748),(1,6749),(10,6750),(9,6755),(16,6758),(2,6764),(29,6767),(9,6773),(1,6774),(0,6775),(6,6776),(0,6778),(2,6778),(2,6780),(3,6781),(5,6782),(41,6783),(5,6793),(4,6795),(9,6796),(7,6799),(7,6802),(15,6804),(16,6808),(11,6814),(1,6817),(10,6818),(5,6819),(9,6821),(4,6824),(13,6826),(9,6830),(0,6832),(8,6833),(20,6835),(9,6841),(1,6846),(4,6846),(7,6848),(4,6850),(6,6852),(15,6855),(17,6856),(19,6860),(14,6864),(20,6865),(2,6866),(6,6868),(4,6869),(22,6872),(6,6875),(16,6877),(35,6880),(11,6887),(1,6891),(13,6892),(1,6895),(8,6895),(32,6901),(37,6911),(12,6921),(25,6922),(12,6926),(25,6929),(2,6935),(36,6937),(29,6946),(14,6952),(20,6957),(1,6963),(48,6964),(9,6974),(58,6976),(23,6988),(33,6995),(48,7000),(59,7013),(22,7030),(0,7038)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(70,6304),(22,6318),(53,6322),(11,6337),(2,6340),(68,6342),(3,6358),(56,6360),(2,6375),(2,6376),(7,6377),(17,6380),(30,6381),(1,6391),(0,6392),(10,6393)]
private def wheel2044At0Caps := absTableU 2 23375 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23375 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(23,6395),(14,6399),(0,6406),(9,6407),(7,6409),(9,6412),(29,6414),(6,6419),(9,6421),(15,6423),(7,6426),(7,6429),(14,6433),(7,6435),(25,6439),(19,6442)]
private def wheel2044At16Caps := absTableU 2 23745 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23745 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(1,6447),(16,6448),(4,6450),(2,6452),(9,6454),(2,6456),(14,6458),(16,6461),(4,6467),(2,6470),(4,6471),(1,6473),(2,6474),(8,6475),(7,6476),(24,6479)]
private def wheel2044At32Caps := absTableU 2 23961 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23961 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(18,6480),(4,6485),(0,6486),(4,6487),(6,6488),(1,6490),(23,6492),(1,6498),(9,6499),(2,6503),(5,6504),(11,6505),(2,6507),(2,6508),(5,6510),(8,6512)]
private def wheel2044At48Caps := absTableU 2 24093 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24093 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(2,6513),(8,6515),(5,6517),(4,6519),(3,6520),(10,6521),(10,6522),(1,6526),(1,6527),(1,6528),(4,6529),(9,6531),(7,6533),(1,6534),(10,6535),(16,6537)]
private def wheel2044At64Caps := absTableU 2 24210 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24210 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(6,6540),(2,6541),(4,6543),(6,6545),(5,6547),(17,6549),(3,6553),(7,6554),(1,6555),(8,6556),(3,6557),(15,6559),(1,6562),(20,6563),(1,6565),(4,6566)]
private def wheel2044At80Caps := absTableU 2 24318 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24318 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(7,6568),(4,6569),(0,6570),(4,6571),(9,6572),(1,6574),(1,6575),(10,6576),(2,6578),(10,6579),(0,6581),(4,6582),(2,6584),(3,6585),(4,6587),(9,6588)]
private def wheel2044At96Caps := absTableU 2 24437 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24437 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(1,6591),(2,6592),(11,6593),(8,6595),(2,6597),(2,6598),(3,6600),(2,6601),(4,6602),(6,6603),(5,6605),(7,6608),(8,6611),(23,6615),(2,6616),(5,6617)]
private def wheel2044At112Caps := absTableU 2 24523 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24523 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(12,6619),(2,6620),(1,6621),(2,6622),(6,6623),(5,6625),(3,6626),(1,6627),(17,6628),(2,6632),(1,6634),(2,6635),(14,6636),(4,6640),(0,6641),(12,6642)]
private def wheel2044At128Caps := absTableU 2 24630 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24630 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(1,6644),(23,6645),(3,6649),(1,6650),(4,6651),(9,6653),(6,6655),(8,6657),(6,6660),(9,6661),(0,6662),(2,6663),(8,6664),(7,6665),(13,6667),(20,6672)]
private def wheel2044At144Caps := absTableU 2 24730 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24730 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(4,6675),(34,6677),(8,6682),(0,6683),(26,6684),(17,6693),(8,6697),(10,6700),(4,6702),(3,6703),(3,6704),(7,6706),(3,6708),(14,6709),(25,6714),(2,6720)]
private def wheel2044At160Caps := absTableU 2 24866 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24866 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(22,6722),(23,6726),(1,6733),(1,6733),(1,6734),(18,6735),(7,6737),(6,6740),(2,6741),(0,6742),(4,6743),(6,6744),(4,6747),(4,6748),(1,6749),(10,6750)]
private def wheel2044At176Caps := absTableU 2 25050 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25050 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(9,6755),(16,6758),(2,6764),(29,6767),(9,6773),(1,6774),(0,6775),(6,6776),(0,6778),(2,6778),(2,6780),(3,6781),(5,6782),(41,6783),(5,6793),(4,6795)]
private def wheel2044At192Caps := absTableU 2 25176 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25176 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(9,6796),(7,6799),(7,6802),(15,6804),(16,6808),(11,6814),(1,6817),(10,6818),(5,6819),(9,6821),(4,6824),(13,6826),(9,6830),(0,6832),(8,6833),(20,6835)]
private def wheel2044At208Caps := absTableU 2 25326 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25326 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(9,6841),(1,6846),(4,6846),(7,6848),(4,6850),(6,6852),(15,6855),(17,6856),(19,6860),(14,6864),(20,6865),(2,6866),(6,6868),(4,6869),(22,6872),(6,6875)]
private def wheel2044At224Caps := absTableU 2 25486 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25486 wheel2044At224Qs (by decide +kernel)
private def wheel2044At240Qs : List (ℕ×ℕ) := [(16,6877),(35,6880),(11,6887),(1,6891),(13,6892),(1,6895),(8,6895),(32,6901),(37,6911),(12,6921),(25,6922),(12,6926),(25,6929),(2,6935),(36,6937),(29,6946)]
private def wheel2044At240Caps := absTableU 2 25658 wheel2044At240Qs
private theorem wheel2044At240 : p109.wheel.CapTable wheel2044At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25658 wheel2044At240Qs (by decide +kernel)
private def wheel2044At256Qs : List (ℕ×ℕ) := [(14,6952),(20,6957),(1,6963),(48,6964),(9,6974),(58,6976),(23,6988),(33,6995),(48,7000),(59,7013),(22,7030),(0,7038)]
private def wheel2044At256Caps := absTableU 2 25969 wheel2044At256Qs
private theorem wheel2044At256 : p109.wheel.CapTable wheel2044At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25969 wheel2044At256Qs (by decide +kernel)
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
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1233878197332000000 257020000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(54,5906),(1,5922),(50,5923),(13,5936),(13,5937),(48,5940),(9,5950),(0,5955),(56,5956),(1,5970),(4,5971),(9,5973),(44,5974),(23,5985),(13,5988),(18,5990),(12,5995),(5,6000),(23,6002),(1,6007),(4,6009),(25,6011),(2,6016),(13,6018),(0,6023),(13,6024),(23,6026),(14,6033),(0,6036),(13,6037),(5,6038),(2,6041),(2,6042),(11,6043),(12,6048),(25,6050),(0,6054),(1,6055),(3,6056),(5,6058),(5,6061),(2,6064),(23,6065),(10,6068),(23,6070),(1,6074),(4,6075),(1,6077),(1,6078),(7,6079),(4,6081),(4,6083),(7,6085),(5,6089),(7,6092),(2,6095),(15,6096),(1,6098),(17,6099),(9,6100),(13,6101),(0,6104),(1,6105),(2,6106),(3,6107),(10,6108),(26,6111),(1,6117),(6,6118),(0,6120),(17,6121),(4,6126),(0,6127),(0,6128),(2,6129),(30,6130),(2,6134),(0,6135),(6,6136),(7,6138),(8,6140),(5,6144),(2,6145),(3,6146),(1,6149),(16,6150),(8,6151),(1,6153),(7,6154),(3,6155),(0,6158),(3,6159),(2,6161),(9,6163),(1,6165),(1,6166),(14,6167),(3,6168),(11,6169),(2,6171),(1,6172),(4,6173),(6,6175),(2,6178),(4,6179),(1,6180),(22,6181),(2,6183),(9,6185),(4,6187),(3,6188),(1,6189),(0,6190),(1,6191),(7,6193),(7,6195),(10,6197),(9,6198),(10,6200),(4,6203),(1,6205),(4,6206),(0,6207),(34,6209),(2,6214),(5,6215),(0,6216),(4,6217),(2,6218),(5,6219),(3,6221),(6,6223),(1,6224),(7,6225),(2,6227),(3,6228),(11,6229),(20,6231),(6,6235),(1,6239),(4,6240),(0,6242),(4,6243),(8,6244),(4,6246),(12,6248),(21,6252),(2,6254),(7,6257),(9,6259),(4,6260),(11,6262),(27,6263),(1,6267),(3,6268),(17,6269),(2,6272),(4,6273),(6,6275),(9,6278),(6,6280),(3,6282),(6,6283),(14,6284),(13,6286),(5,6290),(1,6292),(5,6293),(2,6295),(3,6296),(11,6297),(7,6301),(21,6303),(2,6310),(16,6310),(2,6315),(27,6316),(10,6318),(10,6321),(0,6322),(2,6322),(0,6323),(4,6324),(2,6326),(26,6327),(12,6333),(1,6336),(2,6337),(12,6339),(2,6343),(8,6344),(1,6344),(5,6345),(2,6347),(27,6348),(16,6353),(5,6358),(1,6361),(0,6362),(16,6363),(27,6370),(9,6374),(8,6376),(1,6379),(7,6380),(25,6381),(7,6386),(5,6388),(0,6389),(1,6391),(27,6392),(3,6398),(6,6399),(5,6400),(24,6403),(36,6412),(2,6418),(3,6419),(32,6420),(9,6427),(16,6432),(5,6435),(0,6438),(27,6439),(18,6443),(9,6447),(13,6449),(4,6452),(0,6455),(39,6455),(6,6466),(26,6470),(39,6479),(19,6482),(4,6489),(5,6490),(4,6494),(35,6495),(11,6505),(27,6507),(10,6516),(32,6519),(26,6527),(4,6534),(34,6536),(35,6543),(4,6553),(48,6555),(27,6564),(67,6570),(7,6590),(0,6591)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(54,5906),(1,5922),(50,5923),(13,5936),(13,5937),(48,5940),(9,5950),(0,5955),(56,5956),(1,5970),(4,5971),(9,5973),(44,5974),(23,5985),(13,5988),(18,5990)]
private def wheel2046At0Caps := absTableU 2 21798 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21798 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(12,5995),(5,6000),(23,6002),(1,6007),(4,6009),(25,6011),(2,6016),(13,6018),(0,6023),(13,6024),(23,6026),(14,6033),(0,6036),(13,6037),(5,6038),(2,6041)]
private def wheel2046At16Caps := absTableU 2 22170 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22170 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(2,6042),(11,6043),(12,6048),(25,6050),(0,6054),(1,6055),(3,6056),(5,6058),(5,6061),(2,6064),(23,6065),(10,6068),(23,6070),(1,6074),(4,6075),(1,6077)]
private def wheel2046At32Caps := absTableU 2 22341 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22341 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(1,6078),(7,6079),(4,6081),(4,6083),(7,6085),(5,6089),(7,6092),(2,6095),(15,6096),(1,6098),(17,6099),(9,6100),(13,6101),(0,6104),(1,6105),(2,6106)]
private def wheel2046At48Caps := absTableU 2 22485 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22485 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(3,6107),(10,6108),(26,6111),(1,6117),(6,6118),(0,6120),(17,6121),(4,6126),(0,6127),(0,6128),(2,6129),(30,6130),(2,6134),(0,6135),(6,6136),(7,6138)]
private def wheel2046At64Caps := absTableU 2 22596 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22596 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(8,6140),(5,6144),(2,6145),(3,6146),(1,6149),(16,6150),(8,6151),(1,6153),(7,6154),(3,6155),(0,6158),(3,6159),(2,6161),(9,6163),(1,6165),(1,6166)]
private def wheel2046At80Caps := absTableU 2 22726 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22726 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(14,6167),(3,6168),(11,6169),(2,6171),(1,6172),(4,6173),(6,6175),(2,6178),(4,6179),(1,6180),(22,6181),(2,6183),(9,6185),(4,6187),(3,6188),(1,6189)]
private def wheel2046At96Caps := absTableU 2 22812 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22812 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(0,6190),(1,6191),(7,6193),(7,6195),(10,6197),(9,6198),(10,6200),(4,6203),(1,6205),(4,6206),(0,6207),(34,6209),(2,6214),(5,6215),(0,6216),(4,6217)]
private def wheel2046At112Caps := absTableU 2 22917 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22917 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(2,6218),(5,6219),(3,6221),(6,6223),(1,6224),(7,6225),(2,6227),(3,6228),(11,6229),(20,6231),(6,6235),(1,6239),(4,6240),(0,6242),(4,6243),(8,6244)]
private def wheel2046At128Caps := absTableU 2 23031 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23031 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(4,6246),(12,6248),(21,6252),(2,6254),(7,6257),(9,6259),(4,6260),(11,6262),(27,6263),(1,6267),(3,6268),(17,6269),(2,6272),(4,6273),(6,6275),(9,6278)]
private def wheel2046At144Caps := absTableU 2 23130 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23130 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(6,6280),(3,6282),(6,6283),(14,6284),(13,6286),(5,6290),(1,6292),(5,6293),(2,6295),(3,6296),(11,6297),(7,6301),(21,6303),(2,6310),(16,6310),(2,6315)]
private def wheel2046At160Caps := absTableU 2 23285 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23285 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(27,6316),(10,6318),(10,6321),(0,6322),(2,6322),(0,6323),(4,6324),(2,6326),(26,6327),(12,6333),(1,6336),(2,6337),(12,6339),(2,6343),(8,6344),(1,6344)]
private def wheel2046At176Caps := absTableU 2 23418 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23418 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(5,6345),(2,6347),(27,6348),(16,6353),(5,6358),(1,6361),(0,6362),(16,6363),(27,6370),(9,6374),(8,6376),(1,6379),(7,6380),(25,6381),(7,6386),(5,6388)]
private def wheel2046At192Caps := absTableU 2 23553 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23553 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(0,6389),(1,6391),(27,6392),(3,6398),(6,6399),(5,6400),(24,6403),(36,6412),(2,6418),(3,6419),(32,6420),(9,6427),(16,6432),(5,6435),(0,6438),(27,6439)]
private def wheel2046At208Caps := absTableU 2 23730 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23730 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(18,6443),(9,6447),(13,6449),(4,6452),(0,6455),(39,6455),(6,6466),(26,6470),(39,6479),(19,6482),(4,6489),(5,6490),(4,6494),(35,6495),(11,6505),(27,6507)]
private def wheel2046At224Caps := absTableU 2 23942 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23942 wheel2046At224Qs (by decide +kernel)
private def wheel2046At240Qs : List (ℕ×ℕ) := [(10,6516),(32,6519),(26,6527),(4,6534),(34,6536),(35,6543),(4,6553),(48,6555),(27,6564),(67,6570),(7,6590),(0,6591)]
private def wheel2046At240Caps := absTableU 2 24217 wheel2046At240Qs
private theorem wheel2046At240 : p109.wheel.CapTable wheel2046At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24217 wheel2046At240Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps,wheel2046At240Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2046At240 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1230646388677000000 256441000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux208LightWAt1904t2302Part8
end
section
namespace ClosedCusp.Aux208LightWAt1904t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At208To209Span6 Aux208WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(44,5534),(18,5546),(18,5550),(14,5558),(7,5562),(21,5565),(14,5569),(6,5571),(30,5572),(13,5581),(0,5583),(13,5584),(24,5590),(1,5595),(3,5596),(19,5598),(9,5604),(2,5607),(14,5610),(1,5611),(24,5612),(2,5615),(5,5617),(1,5618),(14,5619),(7,5621),(4,5624),(1,5627),(14,5628),(8,5630),(1,5633),(7,5634),(14,5637),(4,5638),(0,5639),(4,5640),(0,5642),(1,5643),(5,5644),(17,5645),(3,5648),(6,5649),(11,5651),(13,5652),(2,5655),(1,5656),(1,5657),(12,5658),(3,5659),(7,5662),(11,5665),(0,5667),(3,5668),(16,5669),(12,5671),(4,5674),(1,5675),(5,5676),(42,5679),(1,5684),(11,5685),(1,5687),(1,5688),(5,5689),(14,5691),(1,5697),(7,5699),(6,5702),(5,5704),(2,5706),(8,5707),(0,5709),(8,5710),(2,5712),(2,5713),(19,5716),(8,5717),(3,5719),(4,5720),(3,5721),(1,5723),(7,5724),(7,5725),(1,5728),(26,5729),(2,5730),(12,5731),(6,5735),(1,5739),(4,5740),(0,5742),(7,5743),(7,5746),(1,5747),(13,5748),(9,5751),(2,5753),(1,5754),(5,5756),(3,5757),(17,5759),(1,5760),(32,5761),(0,5767),(10,5768),(0,5770),(2,5771),(13,5772),(23,5775),(0,5777),(1,5778),(7,5779),(13,5782),(13,5784),(6,5787),(4,5791),(2,5792),(2,5793),(6,5794),(15,5797),(2,5800),(3,5801),(5,5802),(12,5803),(1,5805),(15,5806),(3,5809),(1,5810),(13,5811),(0,5815),(17,5816),(4,5819),(6,5820),(1,5821),(0,5822),(19,5823),(4,5829),(8,5830),(5,5834),(22,5835),(10,5840),(2,5842),(3,5843),(10,5845),(0,5848),(2,5849),(16,5850),(3,5856),(1,5857),(17,5858),(29,5861),(2,5865),(2,5866),(8,5867),(0,5871),(13,5872),(0,5873),(1,5874),(2,5876),(3,5877),(1,5879),(0,5880),(16,5881),(32,5887),(8,5889),(2,5892),(0,5893),(29,5894),(0,5900),(1,5901),(1,5903),(21,5904),(2,5908),(3,5909),(4,5911),(1,5913),(18,5914),(6,5915),(0,5918),(0,5919),(13,5920),(12,5927),(5,5931),(1,5931),(5,5932),(11,5933),(23,5935),(4,5938),(12,5939),(15,5942),(10,5943),(2,5947),(11,5949),(14,5952),(2,5957),(2,5958),(4,5959),(4,5960),(9,5960),(1,5963),(37,5964),(2,5974),(9,5976),(0,5979),(0,5980),(24,5980),(4,5984),(37,5985),(6,5990),(12,5991),(8,5996),(5,5999),(26,6001),(5,6007),(0,6010),(24,6011),(17,6015),(0,6023),(20,6024),(3,6029),(12,6030),(29,6033),(12,6038),(8,6044),(4,6047),(15,6050),(19,6051),(6,6054),(26,6058),(26,6066),(31,6072),(10,6080),(1,6083),(4,6084),(9,6086),(52,6090),(70,6101),(7,6118),(2,6121),(58,6123),(70,6135),(7,6155),(62,6156),(0,6175)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(44,5534),(18,5546),(18,5550),(14,5558),(7,5562),(21,5565),(14,5569),(6,5571),(30,5572),(13,5581),(0,5583),(13,5584),(24,5590),(1,5595),(3,5596),(19,5598)]
private def wheel2048At0Caps := absTableU 2 20310 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20310 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(9,5604),(2,5607),(14,5610),(1,5611),(24,5612),(2,5615),(5,5617),(1,5618),(14,5619),(7,5621),(4,5624),(1,5627),(14,5628),(8,5630),(1,5633),(7,5634)]
private def wheel2048At16Caps := absTableU 2 20571 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20571 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(14,5637),(4,5638),(0,5639),(4,5640),(0,5642),(1,5643),(5,5644),(17,5645),(3,5648),(6,5649),(11,5651),(13,5652),(2,5655),(1,5656),(1,5657),(12,5658)]
private def wheel2048At32Caps := absTableU 2 20701 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20701 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(3,5659),(7,5662),(11,5665),(0,5667),(3,5668),(16,5669),(12,5671),(4,5674),(1,5675),(5,5676),(42,5679),(1,5684),(11,5685),(1,5687),(1,5688),(5,5689)]
private def wheel2048At48Caps := absTableU 2 20811 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20811 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(14,5691),(1,5697),(7,5699),(6,5702),(5,5704),(2,5706),(8,5707),(0,5709),(8,5710),(2,5712),(2,5713),(19,5716),(8,5717),(3,5719),(4,5720),(3,5721)]
private def wheel2048At64Caps := absTableU 2 20950 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20950 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(1,5723),(7,5724),(7,5725),(1,5728),(26,5729),(2,5730),(12,5731),(6,5735),(1,5739),(4,5740),(0,5742),(7,5743),(7,5746),(1,5747),(13,5748),(9,5751)]
private def wheel2048At80Caps := absTableU 2 21058 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21058 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(2,5753),(1,5754),(5,5756),(3,5757),(17,5759),(1,5760),(32,5761),(0,5767),(10,5768),(0,5770),(2,5771),(13,5772),(23,5775),(0,5777),(1,5778),(7,5779)]
private def wheel2048At96Caps := absTableU 2 21178 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21178 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(13,5782),(13,5784),(6,5787),(4,5791),(2,5792),(2,5793),(6,5794),(15,5797),(2,5800),(3,5801),(5,5802),(12,5803),(1,5805),(15,5806),(3,5809),(1,5810)]
private def wheel2048At112Caps := absTableU 2 21311 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21311 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(13,5811),(0,5815),(17,5816),(4,5819),(6,5820),(1,5821),(0,5822),(19,5823),(4,5829),(8,5830),(5,5834),(22,5835),(10,5840),(2,5842),(3,5843),(10,5845)]
private def wheel2048At128Caps := absTableU 2 21430 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21430 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(0,5848),(2,5849),(16,5850),(3,5856),(1,5857),(17,5858),(29,5861),(2,5865),(2,5866),(8,5867),(0,5871),(13,5872),(0,5873),(1,5874),(2,5876),(3,5877)]
private def wheel2048At144Caps := absTableU 2 21570 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21570 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(1,5879),(0,5880),(16,5881),(32,5887),(8,5889),(2,5892),(0,5893),(29,5894),(0,5900),(1,5901),(1,5903),(21,5904),(2,5908),(3,5909),(4,5911),(1,5913)]
private def wheel2048At160Caps := absTableU 2 21685 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21685 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(18,5914),(6,5915),(0,5918),(0,5919),(13,5920),(12,5927),(5,5931),(1,5931),(5,5932),(11,5933),(23,5935),(4,5938),(12,5939),(15,5942),(10,5943),(2,5947)]
private def wheel2048At176Caps := absTableU 2 21822 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21822 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(11,5949),(14,5952),(2,5957),(2,5958),(4,5959),(4,5960),(9,5960),(1,5963),(37,5964),(2,5974),(9,5976),(0,5979),(0,5980),(24,5980),(4,5984),(37,5985)]
private def wheel2048At192Caps := absTableU 2 21975 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21975 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(6,5990),(12,5991),(8,5996),(5,5999),(26,6001),(5,6007),(0,6010),(24,6011),(17,6015),(0,6023),(20,6024),(3,6029),(12,6030),(29,6033),(12,6038),(8,6044)]
private def wheel2048At208Caps := absTableU 2 22151 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22151 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(4,6047),(15,6050),(19,6051),(6,6054),(26,6058),(26,6066),(31,6072),(10,6080),(1,6083),(4,6084),(9,6086),(52,6090),(70,6101),(7,6118),(2,6121),(58,6123)]
private def wheel2048At224Caps := absTableU 2 22354 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22354 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(70,6135),(7,6155),(62,6156),(0,6175)]
private def wheel2048At240Caps := absTableU 2 22710 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22710 wheel2048At240Qs (by decide +kernel)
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
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1227353424364000000 255865000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(63,5187),(41,5202),(13,5216),(2,5218),(35,5219),(9,5228),(16,5231),(12,5233),(22,5236),(5,5242),(3,5244),(17,5245),(37,5251),(6,5257),(1,5259),(32,5260),(26,5269),(8,5274),(4,5276),(9,5277),(3,5279),(2,5280),(17,5281),(3,5289),(2,5290),(12,5291),(5,5294),(20,5297),(11,5301),(0,5304),(9,5305),(9,5308),(18,5311),(1,5314),(2,5315),(15,5317),(1,5319),(0,5320),(29,5321),(3,5326),(1,5329),(4,5330),(0,5332),(1,5333),(17,5334),(6,5337),(4,5339),(8,5342),(2,5343),(12,5344),(3,5346),(1,5347),(11,5348),(1,5352),(2,5353),(5,5355),(3,5356),(1,5358),(15,5359),(3,5363),(9,5364),(0,5366),(11,5367),(1,5368),(5,5369),(0,5370),(14,5371),(1,5373),(5,5374),(1,5376),(1,5377),(17,5378),(2,5381),(11,5383),(1,5384),(2,5385),(2,5386),(2,5388),(12,5389),(1,5393),(1,5394),(6,5395),(11,5397),(2,5399),(0,5400),(1,5401),(4,5402),(3,5405),(2,5406),(3,5407),(1,5408),(3,5409),(4,5410),(14,5411),(1,5412),(2,5413),(6,5414),(2,5415),(0,5416),(11,5417),(1,5419),(7,5420),(4,5424),(1,5425),(6,5426),(19,5428),(0,5430),(11,5431),(4,5432),(0,5433),(3,5434),(2,5435),(3,5436),(18,5438),(2,5440),(16,5441),(2,5442),(0,5443),(5,5444),(1,5445),(2,5446),(5,5447),(7,5449),(3,5450),(9,5451),(16,5456),(3,5460),(0,5461),(0,5462),(8,5463),(2,5465),(0,5466),(5,5467),(1,5471),(0,5472),(5,5473),(4,5474),(0,5475),(35,5477),(7,5481),(2,5482),(3,5483),(2,5485),(1,5486),(6,5487),(16,5490),(5,5491),(2,5493),(0,5494),(19,5495),(18,5499),(2,5502),(2,5503),(7,5505),(2,5507),(0,5508),(2,5509),(16,5510),(1,5514),(2,5516),(22,5517),(4,5521),(2,5522),(8,5524),(21,5527),(19,5532),(3,5536),(7,5537),(5,5539),(1,5541),(1,5542),(2,5542),(1,5543),(17,5544),(0,5548),(6,5549),(10,5550),(1,5552),(1,5553),(6,5555),(0,5556),(6,5557),(14,5560),(7,5563),(2,5566),(1,5568),(16,5569),(17,5570),(3,5573),(30,5573),(4,5582),(8,5583),(4,5584),(2,5586),(3,5587),(1,5589),(3,5590),(6,5593),(31,5594),(18,5601),(1,5608),(0,5609),(14,5611),(3,5612),(33,5614),(5,5621),(3,5622),(10,5623),(6,5625),(12,5629),(6,5631),(0,5633),(8,5634),(5,5637),(9,5639),(9,5640),(53,5641),(3,5654),(3,5655),(7,5656),(2,5657),(19,5658),(0,5664),(4,5665),(18,5667),(48,5672),(15,5683),(17,5687),(3,5687),(1,5688),(13,5689),(10,5692),(15,5697),(21,5704),(42,5711),(1,5721),(6,5721),(10,5722),(44,5725),(21,5734),(22,5739),(19,5750),(65,5755),(42,5771),(22,5780),(0,5783)]
def C2050 := absTableU 2 18945 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1224513068645000000 255290000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18945 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(41,4861),(0,4873),(34,4874),(6,4883),(10,4885),(17,4888),(17,4893),(20,4897),(6,4901),(28,4903),(2,4907),(5,4909),(4,4911),(8,4915),(16,4916),(1,4922),(20,4923),(2,4926),(4,4928),(4,4930),(1,4931),(2,4932),(20,4933),(16,4936),(7,4940),(1,4942),(3,4943),(11,4945),(10,4946),(6,4951),(37,4952),(5,4956),(4,4958),(6,4959),(4,4961),(16,4964),(15,4969),(13,4970),(1,4975),(14,4976),(5,4980),(1,4981),(9,4982),(14,4983),(12,4986),(9,4991),(16,4993),(1,4996),(3,4997),(10,4999),(20,5003),(12,5005),(2,5008),(1,5010),(4,5011),(4,5013),(21,5014),(1,5019),(4,5020),(9,5021),(4,5024),(3,5025),(20,5027),(9,5030),(8,5034),(1,5036),(1,5037),(6,5038),(5,5039),(1,5040),(2,5043),(1,5044),(4,5045),(2,5047),(10,5051),(2,5052),(11,5053),(0,5056),(1,5057),(12,5058),(1,5059),(2,5060),(16,5061),(2,5063),(3,5064),(2,5065),(1,5066),(12,5068),(2,5069),(0,5071),(4,5072),(0,5073),(2,5074),(2,5075),(1,5076),(5,5077),(3,5078),(1,5080),(11,5082),(22,5085),(6,5086),(0,5088),(2,5089),(3,5090),(6,5091),(3,5092),(6,5094),(7,5096),(1,5097),(4,5098),(18,5099),(11,5103),(9,5105),(5,5108),(2,5110),(9,5111),(27,5114),(1,5116),(3,5117),(5,5119),(1,5121),(28,5122),(1,5129),(8,5130),(2,5134),(0,5136),(8,5137),(1,5139),(38,5140),(0,5147),(8,5148),(1,5151),(2,5152),(0,5154),(7,5155),(12,5156),(3,5159),(27,5160),(20,5163),(6,5168),(2,5170),(5,5172),(4,5174),(0,5175),(1,5176),(14,5177),(12,5182),(4,5183),(0,5185),(11,5186),(1,5189),(12,5190),(5,5193),(5,5195),(1,5197),(14,5198),(15,5200),(1,5202),(3,5203),(6,5206),(24,5208),(0,5214),(19,5215),(1,5219),(6,5220),(23,5222),(2,5227),(22,5228),(3,5233),(3,5233),(13,5234),(15,5237),(7,5241),(3,5244),(2,5245),(4,5246),(4,5248),(4,5249),(27,5251),(11,5256),(9,5258),(14,5262),(0,5265),(36,5266),(3,5273),(1,5274),(6,5275),(4,5276),(16,5277),(7,5281),(13,5285),(7,5290),(10,5292),(23,5295),(19,5301),(2,5307),(1,5308),(26,5309),(1,5314),(30,5315),(20,5324),(35,5326),(2,5338),(1,5339),(15,5340),(26,5345),(14,5351),(20,5357),(35,5363),(2,5371),(17,5372),(42,5375),(52,5386),(6,5404),(4,5407),(55,5408),(0,5420)]
def C2052 := absTableU 2 17655 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1221241091473000000 254717000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17655 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(39,4552),(25,4564),(20,4570),(3,4577),(29,4579),(4,4588),(11,4589),(2,4591),(30,4593),(5,4600),(7,4602),(11,4603),(3,4605),(16,4607),(1,4613),(21,4614),(11,4621),(5,4622),(2,4624),(3,4625),(1,4626),(33,4627),(1,4635),(11,4636),(0,4637),(2,4638),(5,4640),(14,4641),(5,4646),(13,4649),(11,4652),(0,4655),(3,4656),(4,4657),(2,4658),(19,4659),(17,4665),(4,4666),(7,4669),(8,4670),(10,4671),(1,4673),(7,4674),(1,4676),(0,4677),(1,4678),(12,4679),(5,4682),(1,4685),(3,4686),(6,4687),(4,4688),(2,4689),(4,4691),(6,4693),(2,4695),(2,4697),(18,4698),(1,4700),(1,4701),(3,4702),(6,4703),(19,4704),(7,4707),(1,4708),(7,4709),(1,4710),(17,4711),(11,4714),(0,4716),(10,4717),(11,4719),(2,4722),(7,4723),(1,4726),(8,4728),(1,4729),(1,4730),(1,4731),(24,4732),(2,4737),(1,4738),(5,4739),(1,4742),(6,4743),(19,4744),(0,4745),(4,4746),(2,4748),(6,4750),(4,4752),(2,4753),(3,4754),(1,4757),(1,4758),(1,4759),(7,4760),(2,4761),(24,4762),(1,4766),(2,4767),(3,4768),(13,4770),(0,4771),(5,4772),(5,4774),(1,4776),(6,4777),(1,4779),(0,4780),(17,4781),(1,4784),(1,4785),(27,4786),(8,4790),(5,4794),(15,4796),(3,4799),(6,4801),(5,4802),(2,4804),(8,4805),(1,4807),(1,4808),(1,4810),(7,4811),(10,4813),(6,4815),(9,4816),(4,4819),(6,4820),(10,4822),(6,4825),(4,4827),(10,4828),(5,4829),(5,4830),(1,4832),(18,4833),(13,4837),(6,4840),(1,4842),(2,4843),(2,4845),(2,4847),(0,4848),(1,4850),(9,4851),(14,4853),(11,4859),(1,4862),(2,4863),(3,4864),(0,4865),(12,4866),(2,4870),(14,4871),(0,4873),(1,4874),(17,4875),(1,4878),(0,4879),(2,4879),(15,4880),(8,4885),(1,4887),(9,4888),(7,4891),(2,4893),(1,4894),(3,4895),(3,4895),(4,4896),(6,4897),(26,4900),(6,4904),(1,4906),(13,4906),(8,4907),(0,4911),(0,4912),(19,4913),(5,4917),(1,4921),(21,4922),(4,4925),(2,4928),(1,4929),(4,4930),(1,4931),(5,4932),(9,4934),(20,4935),(11,4938),(17,4942),(1,4946),(0,4947),(7,4948),(6,4951),(38,4952),(0,4957),(13,4958),(14,4960),(6,4967),(19,4968),(5,4971),(7,4973),(6,4976),(33,4978),(2,4985),(16,4985),(16,4991),(18,4994),(7,5002),(27,5003),(15,5006),(2,5013),(23,5014),(21,5019),(9,5025),(50,5028),(4,5040),(9,5044),(45,5051),(46,5061),(9,5072),(0,5076)]
def C2054 := absTableU 2 16482 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1216974802067000000 254146000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16482 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(59,4265),(3,4277),(31,4279),(15,4288),(5,4294),(10,4297),(14,4300),(21,4303),(7,4309),(5,4311),(22,4312),(21,4317),(17,4323),(12,4329),(4,4332),(0,4335),(3,4337),(12,4338),(15,4340),(16,4344),(3,4345),(8,4347),(1,4348),(12,4349),(5,4353),(11,4355),(8,4358),(6,4359),(7,4362),(9,4366),(7,4367),(1,4370),(5,4371),(2,4374),(18,4375),(1,4378),(11,4379),(0,4381),(16,4382),(1,4386),(3,4387),(7,4388),(1,4390),(4,4391),(3,4392),(14,4393),(4,4398),(1,4399),(4,4400),(11,4402),(1,4403),(3,4404),(3,4405),(2,4406),(6,4407),(9,4409),(2,4411),(7,4412),(1,4414),(1,4415),(1,4416),(3,4417),(1,4418),(12,4419),(6,4422),(2,4423),(0,4424),(3,4425),(1,4426),(8,4427),(10,4429),(1,4430),(12,4431),(1,4432),(5,4433),(4,4434),(13,4436),(4,4437),(1,4438),(3,4439),(1,4441),(1,4443),(4,4444),(5,4446),(8,4448),(10,4449),(3,4450),(7,4451),(5,4452),(2,4454),(6,4455),(8,4456),(1,4457),(12,4458),(4,4461),(2,4462),(5,4463),(0,4465),(2,4466),(1,4467),(8,4468),(2,4471),(7,4472),(1,4475),(7,4476),(2,4478),(1,4480),(1,4481),(27,4482),(3,4485),(2,4486),(4,4488),(9,4490),(2,4491),(1,4492),(1,4493),(10,4494),(4,4496),(1,4497),(11,4499),(31,4506),(6,4508),(1,4509),(1,4510),(3,4511),(7,4513),(1,4515),(1,4516),(6,4517),(39,4518),(1,4524),(5,4525),(11,4526),(1,4530),(0,4531),(3,4532),(18,4533),(9,4539),(5,4541),(4,4542),(11,4543),(5,4546),(9,4549),(10,4550),(2,4551),(5,4552),(5,4554),(0,4555),(12,4556),(9,4561),(3,4564),(1,4564),(23,4566),(17,4570),(0,4575),(0,4576),(10,4577),(8,4580),(4,4583),(0,4585),(23,4586),(1,4591),(7,4591),(3,4594),(20,4595),(0,4599),(13,4600),(0,4603),(10,4604),(8,4605),(2,4609),(6,4610),(15,4612),(3,4619),(5,4621),(11,4621),(0,4622),(26,4623),(4,4628),(10,4631),(18,4633),(3,4637),(5,4640),(1,4641),(8,4642),(3,4644),(23,4646),(5,4653),(16,4654),(0,4661),(37,4662),(1,4668),(9,4669),(6,4671),(20,4671),(10,4676),(12,4681),(5,4685),(29,4687),(14,4697),(6,4700),(14,4700),(18,4704),(10,4706),(51,4709),(37,4719),(13,4731),(8,4733),(42,4735),(0,4745)]
def C2056 := absTableU 2 15354 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1213517291623000000 253577000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15354 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(40,3998),(14,4007),(15,4012),(12,4019),(11,4022),(13,4027),(7,4029),(11,4030),(16,4034),(5,4039),(3,4040),(30,4041),(19,4047),(5,4051),(0,4052),(29,4053),(13,4063),(3,4065),(16,4066),(0,4068),(10,4069),(0,4072),(10,4073),(23,4074),(5,4079),(12,4080),(5,4085),(3,4087),(34,4088),(4,4094),(5,4096),(1,4098),(3,4099),(3,4101),(13,4103),(2,4106),(6,4109),(17,4112),(4,4115),(6,4118),(1,4119),(10,4120),(2,4122),(15,4123),(0,4126),(5,4127),(1,4128),(1,4129),(14,4130),(7,4134),(1,4136),(0,4137),(1,4138),(5,4139),(2,4140),(4,4141),(6,4142),(0,4144),(9,4146),(6,4148),(0,4150),(1,4151),(17,4152),(1,4154),(1,4155),(2,4156),(1,4157),(0,4158),(1,4159),(17,4160),(5,4162),(0,4163),(1,4164),(1,4165),(3,4166),(8,4167),(2,4168),(5,4169),(3,4170),(16,4172),(3,4174),(11,4176),(1,4177),(2,4178),(1,4180),(1,4181),(14,4182),(7,4187),(6,4188),(4,4189),(0,4191),(1,4192),(16,4193),(1,4195),(2,4196),(1,4197),(0,4198),(4,4199),(4,4201),(1,4202),(15,4203),(5,4206),(1,4209),(1,4211),(0,4212),(13,4213),(2,4215),(5,4216),(0,4217),(3,4218),(11,4220),(3,4221),(3,4223),(2,4224),(6,4225),(6,4226),(12,4228),(1,4231),(3,4232),(6,4233),(19,4236),(2,4238),(5,4240),(11,4241),(1,4242),(6,4243),(1,4245),(2,4246),(6,4248),(9,4249),(2,4253),(12,4254),(14,4256),(0,4258),(1,4259),(11,4260),(8,4261),(0,4262),(1,4263),(2,4264),(3,4265),(4,4266),(6,4268),(28,4270),(0,4274),(5,4276),(10,4276),(0,4277),(8,4278),(16,4283),(2,4287),(5,4288),(11,4288),(3,4292),(1,4294),(2,4295),(11,4296),(6,4300),(10,4301),(3,4304),(22,4305),(8,4311),(10,4313),(1,4314),(6,4315),(12,4317),(3,4320),(4,4322),(4,4323),(6,4326),(28,4328),(10,4338),(4,4339),(12,4341),(28,4344),(9,4348),(4,4351),(0,4352),(8,4353),(21,4357),(4,4361),(27,4363),(14,4372),(17,4377),(6,4380),(0,4381),(20,4382),(7,4388),(39,4389),(17,4402),(6,4405),(16,4407),(5,4411),(8,4413),(38,4416),(20,4428),(26,4431),(47,4437),(0,4449)]
def C2058 := absTableU 2 14317 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1210256110820000000 253009000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14317 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(40,3746),(5,3755),(39,3756),(1,3766),(37,3767),(4,3776),(4,3777),(0,3779),(17,3780),(1,3786),(12,3787),(5,3790),(1,3793),(3,3794),(1,3795),(19,3796),(2,3801),(11,3802),(4,3804),(4,3806),(4,3808),(14,3809),(0,3811),(5,3812),(5,3814),(5,3816),(0,3817),(4,3819),(6,3821),(5,3822),(6,3823),(6,3824),(2,3826),(4,3827),(2,3828),(7,3829),(1,3830),(9,3831),(8,3832),(0,3834),(0,3835),(8,3836),(3,3837),(4,3838),(0,3839),(1,3840),(11,3841),(4,3844),(12,3846),(1,3847),(2,3848),(1,3849),(1,3850),(12,3851),(7,3855),(2,3857),(20,3858),(2,3861),(0,3862),(2,3863),(1,3864),(6,3865),(12,3866),(3,3868),(17,3870),(1,3874),(4,3875),(1,3876),(21,3877),(8,3878),(2,3882),(1,3883),(2,3884),(13,3885),(2,3888),(1,3889),(5,3890),(10,3892),(12,3893),(7,3895),(4,3897),(3,3899),(2,3900),(5,3901),(1,3904),(10,3905),(1,3908),(23,3909),(0,3913),(5,3914),(1,3916),(9,3917),(5,3918),(14,3921),(1,3922),(7,3923),(2,3925),(1,3926),(4,3927),(0,3929),(14,3930),(1,3933),(6,3934),(5,3936),(4,3939),(0,3941),(8,3942),(13,3943),(9,3945),(4,3949),(4,3950),(2,3951),(9,3953),(15,3956),(7,3957),(11,3960),(0,3962),(16,3963),(2,3966),(0,3967),(7,3968),(7,3970),(1,3972),(1,3973),(18,3974),(1,3977),(3,3978),(1,3980),(9,3981),(5,3982),(0,3984),(15,3985),(6,3988),(4,3989),(8,3992),(2,3995),(0,3996),(5,3996),(16,3998),(0,4000),(7,4001),(9,4003),(4,4006),(2,4007),(8,4009),(3,4010),(1,4013),(2,4014),(2,4015),(5,4016),(7,4018),(8,4021),(2,4023),(1,4024),(2,4025),(25,4026),(3,4031),(1,4032),(2,4033),(1,4034),(20,4035),(3,4040),(5,4041),(0,4042),(5,4043),(4,4043),(11,4044),(20,4046),(18,4051),(7,4056),(9,4059),(5,4063),(7,4065),(3,4065),(29,4066),(1,4073),(8,4074),(29,4074),(4,4080),(1,4082),(7,4083),(18,4086),(13,4092),(26,4093),(3,4101),(12,4103),(1,4106),(26,4108),(15,4115),(6,4121),(31,4121),(4,4130),(16,4133),(26,4135),(44,4144),(30,4157),(13,4164),(0,4168)]
def C2060 := absTableU 2 13333 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1206610496485000000 252443000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13333 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(29,3510),(28,3519),(6,3527),(17,3528),(5,3535),(8,3536),(11,3538),(2,3542),(5,3543),(20,3544),(12,3547),(14,3550),(4,3555),(6,3557),(2,3559),(1,3560),(2,3561),(2,3562),(11,3563),(2,3566),(5,3568),(14,3570),(2,3571),(8,3572),(5,3573),(6,3575),(8,3578),(20,3582),(5,3584),(1,3585),(6,3586),(4,3588),(15,3589),(1,3593),(1,3594),(18,3595),(0,3597),(1,3598),(0,3599),(6,3600),(4,3601),(1,3603),(20,3604),(0,3610),(1,3611),(9,3612),(1,3613),(3,3614),(8,3615),(1,3616),(1,3617),(3,3618),(5,3619),(3,3620),(1,3622),(3,3623),(2,3624),(8,3625),(7,3626),(1,3627),(2,3628),(10,3629),(6,3632),(2,3633),(4,3634),(1,3635),(12,3636),(5,3638),(0,3639),(1,3640),(2,3641),(1,3642),(5,3643),(8,3645),(3,3647),(4,3648),(3,3649),(1,3651),(7,3652),(19,3654),(1,3656),(8,3657),(2,3660),(11,3661),(0,3662),(14,3663),(1,3665),(2,3666),(18,3667),(4,3671),(2,3673),(2,3674),(2,3675),(2,3676),(5,3677),(0,3678),(2,3679),(8,3680),(14,3682),(4,3685),(0,3686),(2,3687),(1,3689),(0,3690),(2,3692),(5,3693),(10,3694),(2,3696),(0,3697),(5,3698),(7,3700),(3,3701),(2,3702),(4,3703),(2,3704),(3,3705),(1,3707),(11,3708),(1,3709),(0,3710),(16,3711),(6,3714),(2,3716),(0,3717),(8,3718),(1,3720),(7,3721),(4,3725),(10,3727),(3,3728),(4,3730),(0,3732),(15,3733),(9,3735),(0,3737),(6,3738),(7,3740),(1,3741),(2,3742),(2,3743),(3,3744),(1,3746),(4,3747),(4,3749),(10,3749),(14,3752),(2,3754),(4,3755),(10,3756),(1,3759),(0,3760),(11,3761),(5,3762),(7,3764),(5,3766),(0,3768),(6,3769),(7,3770),(17,3773),(0,3776),(6,3776),(3,3778),(5,3780),(0,3783),(12,3784),(3,3787),(3,3788),(4,3790),(5,3790),(7,3793),(12,3796),(7,3799),(1,3802),(9,3802),(8,3803),(18,3807),(3,3811),(0,3811),(0,3812),(16,3813),(3,3817),(8,3820),(4,3822),(25,3823),(9,3829),(3,3831),(10,3832),(5,3833),(8,3836),(14,3837),(5,3843),(7,3843),(21,3846),(4,3851),(13,3853),(4,3856),(20,3858),(0,3861),(7,3862),(32,3865),(8,3871),(30,3874),(0,3878),(27,3880),(12,3887),(40,3892),(0,3900)]
def C2062 := absTableU 2 12432 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1202913656692000000 251878000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12432 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux208WheelTails.admiss Aux208WheelTails.degree 209 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux208LightWAt1904t2302Part9
end
end

-- SmoothPrices.MiddleAux.R208.Physical360
section
namespace ClosedCusp.Aux208Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208Receipt1700.paid pe
  · exact Aux208Receipt1704.paid pe
  · exact Aux208Receipt1708.paid pe
  · exact Aux208Receipt1712.paid pe
  · exact Aux208Receipt1716.paid pe
  · exact Aux208Receipt1720.paid pe
  · exact Aux208Receipt1724.paid pe
  · exact Aux208Receipt1728.paid pe
  · exact Aux208Receipt1732.paid pe
  · exact Aux208Receipt1736.paid pe
  · exact Aux208Receipt1740.paid pe
  · exact Aux208Receipt1744.paid pe
  · exact Aux208Receipt1748.paid pe
  · exact Aux208Receipt1752.paid pe
  · exact Aux208Receipt1756.paid pe
  · exact Aux208Receipt1760.paid pe
  · exact Aux208Receipt1764.paid pe
  · exact Aux208Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208Receipt1772.paid pe
  · exact Aux208Receipt1776.paid pe
  · exact Aux208Receipt1780.paid pe
  · exact Aux208Receipt1784.paid pe
  · exact Aux208Receipt1788.paid pe
  · exact Aux208Receipt1792.paid pe
  · exact Aux208PureFixed1796.paid pe
  · exact Aux208PureFixed1800.paid pe
  · exact Aux208PureFixed1804.paid pe
  · exact Aux208PureFixed1808.paid pe
  · exact Aux208PureFixed1812.paid pe
  · exact Aux208PureFixed1816.paid pe
  · exact Aux208PureFixed1820.paid pe
  · exact Aux208PureFixed1824.paid pe
  · exact Aux208PureFixed1828.paid pe
  · exact Aux208PureFixed1832.paid pe
  · exact Aux208PureFixed1836.paid pe
  · exact Aux208PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208PureFixed1844.paid pe
  · exact Aux208PureFixed1848.paid pe
  · exact Aux208PureFixed1852.paid pe
  · exact Aux208PureFixed1856.paid pe
  · exact Aux208PureFixed1860.paid pe
  · exact Aux208PureFixed1864.paid pe
  · exact Aux208PureFixed1868.paid pe
  · exact Aux208PureFixed1872.paid pe
  · exact Aux208PureFixed1876.paid pe
  · exact Aux208PureFixed1880.paid pe
  · exact Aux208PureFixed1884.paid pe
  · exact Aux208PureFixed1888.paid pe
  · exact Aux208PureFixed1892.paid pe
  · exact Aux208PureFixed1896.paid pe
  · exact Aux208PureFixed1900.paid pe
  · exact Aux208LightWAt1904t2302Part0.paid1904
  · exact Aux208LightWAt1904t2302Part0.paid1906
  · exact Aux208LightWAt1904t2302Part0.paid1908
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part0.paid1910
  · exact Aux208LightWAt1904t2302Part0.paid1912
  · exact Aux208LightWAt1904t2302Part0.paid1914
  · exact Aux208LightWAt1904t2302Part0.paid1916
  · exact Aux208LightWAt1904t2302Part0.paid1918
  · exact Aux208LightWAt1904t2302Part1.paid1920
  · exact Aux208LightWAt1904t2302Part1.paid1922
  · exact Aux208LightWAt1904t2302Part1.paid1924
  · exact Aux208LightWAt1904t2302Part1.paid1926
  · exact Aux208LightWAt1904t2302Part1.paid1928
  · exact Aux208LightWAt1904t2302Part1.paid1930
  · exact Aux208LightWAt1904t2302Part1.paid1932
  · exact Aux208LightWAt1904t2302Part1.paid1934
  · exact Aux208LightWAt1904t2302Part2.paid1936
  · exact Aux208LightWAt1904t2302Part2.paid1938
  · exact Aux208LightWAt1904t2302Part2.paid1940
  · exact Aux208LightWAt1904t2302Part2.paid1942
  · exact Aux208LightWAt1904t2302Part2.paid1944
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part2.paid1946
  · exact Aux208LightWAt1904t2302Part2.paid1948
  · exact Aux208LightWAt1904t2302Part2.paid1950
  · exact Aux208LightWAt1904t2302Part3.paid1952
  · exact Aux208LightWAt1904t2302Part3.paid1954
  · exact Aux208LightWAt1904t2302Part3.paid1956
  · exact Aux208LightWAt1904t2302Part3.paid1958
  · exact Aux208LightWAt1904t2302Part3.paid1960
  · exact Aux208LightWAt1904t2302Part3.paid1962
  · exact Aux208LightWAt1904t2302Part3.paid1964
  · exact Aux208LightWAt1904t2302Part3.paid1966
  · exact Aux208LightWAt1904t2302Part4.paid1968
  · exact Aux208LightWAt1904t2302Part4.paid1970
  · exact Aux208LightWAt1904t2302Part4.paid1972
  · exact Aux208LightWAt1904t2302Part4.paid1974
  · exact Aux208LightWAt1904t2302Part4.paid1976
  · exact Aux208LightWAt1904t2302Part4.paid1978
  · exact Aux208LightWAt1904t2302Part4.paid1980
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part4.paid1982
  · exact Aux208LightWAt1904t2302Part5.paid1984
  · exact Aux208LightWAt1904t2302Part5.paid1986
  · exact Aux208LightWAt1904t2302Part5.paid1988
  · exact Aux208LightWAt1904t2302Part5.paid1990
  · exact Aux208LightWAt1904t2302Part5.paid1992
  · exact Aux208LightWAt1904t2302Part5.paid1994
  · exact Aux208LightWAt1904t2302Part5.paid1996
  · exact Aux208LightWAt1904t2302Part5.paid1998
  · exact Aux208LightWAt1904t2302Part6.paid2000
  · exact Aux208LightWAt1904t2302Part6.paid2002
  · exact Aux208LightWAt1904t2302Part6.paid2004
  · exact Aux208LightWAt1904t2302Part6.paid2006
  · exact Aux208LightWAt1904t2302Part6.paid2008
  · exact Aux208LightWAt1904t2302Part6.paid2010
  · exact Aux208LightWAt1904t2302Part6.paid2012
  · exact Aux208LightWAt1904t2302Part6.paid2014
  · exact Aux208LightWAt1904t2302Part7.paid2016
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part7.paid2018
  · exact Aux208LightWAt1904t2302Part7.paid2020
  · exact Aux208LightWAt1904t2302Part7.paid2022
  · exact Aux208LightWAt1904t2302Part7.paid2024
  · exact Aux208LightWAt1904t2302Part7.paid2026
  · exact Aux208LightWAt1904t2302Part7.paid2028
  · exact Aux208LightWAt1904t2302Part7.paid2030
  · exact Aux208LightWAt1904t2302Part8.paid2032
  · exact Aux208LightWAt1904t2302Part8.paid2034
  · exact Aux208LightWAt1904t2302Part8.paid2036
  · exact Aux208LightWAt1904t2302Part8.paid2038
  · exact Aux208LightWAt1904t2302Part8.paid2040
  · exact Aux208LightWAt1904t2302Part8.paid2042
  · exact Aux208LightWAt1904t2302Part8.paid2044
  · exact Aux208LightWAt1904t2302Part8.paid2046
  · exact Aux208LightWAt1904t2302Part9.paid2048
  · exact Aux208LightWAt1904t2302Part9.paid2050
  · exact Aux208LightWAt1904t2302Part9.paid2052
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part9.paid2054
  · exact Aux208LightWAt1904t2302Part9.paid2056
  · exact Aux208LightWAt1904t2302Part9.paid2058
  · exact Aux208LightWAt1904t2302Part9.paid2060
  · exact Aux208LightWAt1904t2302Part9.paid2062
  · exact Aux208LightWAt1904t2302Part10.paid2064
  · exact Aux208LightWAt1904t2302Part10.paid2066
  · exact Aux208LightWAt1904t2302Part10.paid2068
  · exact Aux208LightWAt1904t2302Part10.paid2070
  · exact Aux208LightWAt1904t2302Part10.paid2072
  · exact Aux208LightWAt1904t2302Part10.paid2074
  · exact Aux208LightWAt1904t2302Part10.paid2076
  · exact Aux208LightWAt1904t2302Part10.paid2078
  · exact Aux208LightWAt1904t2302Part11.paid2080
  · exact Aux208LightWAt1904t2302Part11.paid2082
  · exact Aux208LightWAt1904t2302Part11.paid2084
  · exact Aux208LightWAt1904t2302Part11.paid2086
  · exact Aux208LightWAt1904t2302Part11.paid2088
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part11.paid2090
  · exact Aux208LightWAt1904t2302Part11.paid2092
  · exact Aux208LightWAt1904t2302Part11.paid2094
  · exact Aux208LightWAt1904t2302Part12.paid2096
  · exact Aux208LightWAt1904t2302Part12.paid2098
  · exact Aux208LightWAt1904t2302Part12.paid2100
  · exact Aux208LightWAt1904t2302Part12.paid2102
  · exact Aux208LightWAt1904t2302Part12.paid2104
  · exact Aux208LightWAt1904t2302Part12.paid2106
  · exact Aux208LightWAt1904t2302Part12.paid2108
  · exact Aux208LightWAt1904t2302Part12.paid2110
  · exact Aux208LightWAt1904t2302Part13.paid2112
  · exact Aux208LightWAt1904t2302Part13.paid2114
  · exact Aux208LightWAt1904t2302Part13.paid2116
  · exact Aux208LightWAt1904t2302Part13.paid2118
  · exact Aux208LightWAt1904t2302Part13.paid2120
  · exact Aux208LightWAt1904t2302Part13.paid2122
  · exact Aux208LightWAt1904t2302Part13.paid2124
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part13.paid2126
  · exact Aux208LightWAt1904t2302Part14.paid2128
  · exact Aux208LightWAt1904t2302Part14.paid2130
  · exact Aux208LightWAt1904t2302Part14.paid2132
  · exact Aux208LightWAt1904t2302Part14.paid2134
  · exact Aux208LightWAt1904t2302Part14.paid2136
  · exact Aux208LightWAt1904t2302Part14.paid2138
  · exact Aux208LightWAt1904t2302Part14.paid2140
  · exact Aux208LightWAt1904t2302Part14.paid2142
  · exact Aux208LightWAt1904t2302Part15.paid2144
  · exact Aux208LightWAt1904t2302Part15.paid2146
  · exact Aux208LightWAt1904t2302Part15.paid2148
  · exact Aux208LightWAt1904t2302Part15.paid2150
  · exact Aux208LightWAt1904t2302Part15.paid2152
  · exact Aux208LightWAt1904t2302Part15.paid2154
  · exact Aux208LightWAt1904t2302Part15.paid2156
  · exact Aux208LightWAt1904t2302Part15.paid2158
  · exact Aux208LightWAt1904t2302Part16.paid2160
end ClosedCusp.Aux208Funding
end

-- SmoothPrices.MiddleAux.R208.Physical540
section
namespace ClosedCusp.Aux208Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part16.paid2162
  · exact Aux208LightWAt1904t2302Part16.paid2164
  · exact Aux208LightWAt1904t2302Part16.paid2166
  · exact Aux208LightWAt1904t2302Part16.paid2168
  · exact Aux208LightWAt1904t2302Part16.paid2170
  · exact Aux208LightWAt1904t2302Part16.paid2172
  · exact Aux208LightWAt1904t2302Part16.paid2174
  · exact Aux208LightWAt1904t2302Part17.paid2176
  · exact Aux208LightWAt1904t2302Part17.paid2178
  · exact Aux208LightWAt1904t2302Part17.paid2180
  · exact Aux208LightWAt1904t2302Part17.paid2182
  · exact Aux208LightWAt1904t2302Part17.paid2184
  · exact Aux208LightWAt1904t2302Part17.paid2186
  · exact Aux208LightWAt1904t2302Part17.paid2188
  · exact Aux208LightWAt1904t2302Part17.paid2190
  · exact Aux208LightWAt1904t2302Part18.paid2192
  · exact Aux208LightWAt1904t2302Part18.paid2194
  · exact Aux208LightWAt1904t2302Part18.paid2196
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part18.paid2198
  · exact Aux208LightWAt1904t2302Part18.paid2200
  · exact Aux208LightWAt1904t2302Part18.paid2202
  · exact Aux208LightWAt1904t2302Part18.paid2204
  · exact Aux208LightWAt1904t2302Part18.paid2206
  · exact Aux208LightWAt1904t2302Part19.paid2208
  · exact Aux208LightWAt1904t2302Part19.paid2210
  · exact Aux208LightWAt1904t2302Part19.paid2212
  · exact Aux208LightWAt1904t2302Part19.paid2214
  · exact Aux208LightWAt1904t2302Part19.paid2216
  · exact Aux208LightWAt1904t2302Part19.paid2218
  · exact Aux208LightWAt1904t2302Part19.paid2220
  · exact Aux208LightWAt1904t2302Part19.paid2222
  · exact Aux208LightWAt1904t2302Part20.paid2224
  · exact Aux208LightWAt1904t2302Part20.paid2226
  · exact Aux208LightWAt1904t2302Part20.paid2228
  · exact Aux208LightWAt1904t2302Part20.paid2230
  · exact Aux208LightWAt1904t2302Part20.paid2232
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part20.paid2234
  · exact Aux208LightWAt1904t2302Part20.paid2236
  · exact Aux208LightWAt1904t2302Part20.paid2238
  · exact Aux208LightWAt1904t2302Part21.paid2240
  · exact Aux208LightWAt1904t2302Part21.paid2242
  · exact Aux208LightWAt1904t2302Part21.paid2244
  · exact Aux208LightWAt1904t2302Part21.paid2246
  · exact Aux208LightWAt1904t2302Part21.paid2248
  · exact Aux208LightWAt1904t2302Part21.paid2250
  · exact Aux208LightWAt1904t2302Part21.paid2252
  · exact Aux208LightWAt1904t2302Part21.paid2254
  · exact Aux208LightWAt1904t2302Part22.paid2256
  · exact Aux208LightWAt1904t2302Part22.paid2258
  · exact Aux208LightWAt1904t2302Part22.paid2260
  · exact Aux208LightWAt1904t2302Part22.paid2262
  · exact Aux208LightWAt1904t2302Part22.paid2264
  · exact Aux208LightWAt1904t2302Part22.paid2266
  · exact Aux208LightWAt1904t2302Part22.paid2268
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 611) :
    PrimeHeightJob Aux208.row Aux208.job (Aux208.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux208LightWAt1904t2302Part22.paid2270
  · exact Aux208LightWAt1904t2302Part23.paid2272
  · exact Aux208LightWAt1904t2302Part23.paid2274
  · exact Aux208LightWAt1904t2302Part23.paid2276
  · exact Aux208LightWAt1904t2302Part23.paid2278
  · exact Aux208LightWAt1904t2302Part23.paid2280
  · exact Aux208LightWAt1904t2302Part23.paid2282
  · exact Aux208LightWAt1904t2302Part23.paid2284
  · exact Aux208LightWAt1904t2302Part23.paid2286
  · exact Aux208LightWAt1904t2302Part24.paid2288
  · exact Aux208LightWAt1904t2302Part24.paid2290
  · exact Aux208LightWAt1904t2302Part24.paid2292
  · exact Aux208LightWAt1904t2302Part24.paid2294
  · exact Aux208LightWAt1904t2302Part24.paid2296
  · exact Aux208LightWAt1904t2302Part24.paid2298
  · exact Aux208LightWAt1904t2302Part24.paid2300
  · exact Aux208LightWAt1904t2302Part24.paid2302
end ClosedCusp.Aux208Funding
end

-- SmoothPrices.MiddleAux.R208.Complete
section
namespace ClosedCusp.Aux208Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux208
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=611 := by decide +kernel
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
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding25.gain :=
  Aux208.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding25.credit pe) (by decide +kernel) NativeFunding25.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (210:ℚ) at ht
  have e : 210=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux208Funding
namespace ClosedCusp.Aux208Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 208 209 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux208Funding
end
