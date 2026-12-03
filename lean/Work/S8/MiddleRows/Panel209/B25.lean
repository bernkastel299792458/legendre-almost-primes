import S8.MiddleRows.Panel209.P06
import S8.MiddleRows.Panel209.P07
import S8.MiddleRows.Wheel1619
import S8.MiddleRows.Panel209.B00
import S8.MiddleRows.Panel209.B21
import S8.MiddleRows.Panel209.B22
import S8.MiddleRows.Panel209.B23
import S8.MiddleRows.Panel209.B24
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R209.Wheel01
section
section
namespace ClosedCusp.Panel209LightWAt1904t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At209To210Span6 Panel209WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2016
private def C2016p0q : List (ℕ×ℕ) := [(69,16608),(59,16635),(58,16670),(65,16699),(72,16733),(58,16764),(84,16796),(87,16833),(84,16870),(83,16921),(95,16960),(114,17002),(128,17054),(128,17112),(157,17177),(0,17241)]
private def C2016p0 := absTableU 4 32970 C2016p0q
private theorem C2016p0Bound : p1619.wheel.CapTable C2016p0 := QuotientTable.certify_fast p1619 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1619 32970 C2016p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1619 (by decide +kernel)
private def C2016p1q : List (ℕ×ℕ) := [(171,17322),(184,17405),(218,17494),(204,17581),(238,17693),(265,17795),(274,17917),(286,18055),(330,18181),(346,18335),(309,18504),(0,18645)]
private def C2016p1 := absTableU 4 34494 C2016p1q
private theorem C2016p1Bound : p1619.wheel.CapTable C2016p1 := QuotientTable.certify_fast p1619 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1619 34494 C2016p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1619 (by decide +kernel)
def C2016 : List (ℕ×ℕ) := (C2016p0++C2016p1)
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1287680672833000000 261509000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1619.wheel.CapTable C2016 := (PhysicalCap.append C2016p0Bound C2016p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
private def C2018p0q : List (ℕ×ℕ) := [(50,15559),(55,15586),(62,15612),(60,15640),(73,15671),(65,15705),(78,15738),(92,15774),(89,15817),(89,15863),(103,15908),(108,15954),(127,16007),(121,16064),(151,16126),(0,16191)]
private def C2018p0 := absTableU 4 30727 C2018p0q
private theorem C2018p0Bound : p1619.wheel.CapTable C2018p0 := QuotientTable.certify_fast p1619 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1619 30727 C2018p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1619 (by decide +kernel)
private def C2018p1q : List (ℕ×ℕ) := [(173,16267),(179,16344),(196,16429),(216,16523),(231,16615),(275,16732),(275,16853),(294,16990),(347,17130),(360,17283),(0,17459)]
private def C2018p1 := absTableU 4 32220 C2018p1q
private theorem C2018p1Bound : p1619.wheel.CapTable C2018p1 := QuotientTable.certify_fast p1619 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1619 32220 C2018p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1619 (by decide +kernel)
def C2018 : List (ℕ×ℕ) := (C2018p0++C2018p1)
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1285578603820000000 260915000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1619.wheel.CapTable C2018 := (PhysicalCap.append C2018p0Bound C2018p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(78,14500),(106,14522),(61,14546),(101,14565),(129,14584),(125,14613),(147,14643),(149,14678),(166,14717),(162,14751),(176,14795),(215,14838),(201,14882),(246,14928),(258,14990),(0,15052)]
private def C2020p0 := absTableU 2 57255 C2020p0q
private theorem C2020p0Bound : p1619.wheel.CapTable C2020p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 57255 C2020p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(317,15117),(320,15189),(315,15270),(362,15346),(370,15427),(435,15523),(456,15618),(471,15727),(472,15835),(515,15947),(526,16081),(350,16197),(0,16277)]
private def C2020p1 := absTableU 2 59871 C2020p1q
private theorem C2020p1Bound : p1619.wheel.CapTable C2020p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 59871 C2020p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++C2020p1)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1276733243869000000 260322000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1619.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound C2020p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(147,13584),(144,13616),(162,13654),(150,13691),(160,13733),(161,13772),(160,13810),(187,13857),(182,13898),(200,13945),(244,13991),(280,14044),(298,14106),(326,14174),(316,14254),(0,14335)]
private def C2022p0 := absTableU 2 53405 C2022p0q
private theorem C2022p0Bound : p1619.wheel.CapTable C2022p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 53405 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(363,14416),(393,14503),(442,14594),(456,14697),(533,14810),(495,14930),(571,15049),(203,15185),(0,15237)]
private def C2022p1 := absTableU 2 56895 C2022p1q
private theorem C2022p1Bound : p1619.wheel.CapTable C2022p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 56895 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++C2022p1)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1274369603665000000 259731000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1619.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound C2022p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(79,12714),(78,12738),(95,12758),(121,12779),(120,12803),(161,12834),(169,12868),(179,12909),(174,12949),(184,12999),(209,13039),(234,13089),(246,13145),(251,13206),(297,13269),(0,13334)]
private def C2024p0 := absTableU 2 49741 C2024p0q
private theorem C2024p0Bound : p1619.wheel.CapTable C2024p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 49741 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(342,13410),(360,13488),(353,13575),(389,13659),(392,13758),(419,13858),(376,13955),(555,14039),(377,14163),(0,14259)]
private def C2024p1 := absTableU 2 52657 C2024p1q
private theorem C2024p1Bound : p1619.wheel.CapTable C2024p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 52657 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++C2024p1)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1270922206424000000 259142000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1619.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound C2024p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(87,11915),(88,11937),(98,11960),(102,11983),(151,12010),(104,12038),(119,12070),(160,12100),(155,12135),(168,12171),(194,12214),(197,12259),(228,12306),(237,12359),(249,12421),(0,12482)]
private def C2026p0 := absTableU 2 46354 C2026p0q
private theorem C2026p0Bound : p1619.wheel.CapTable C2026p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 46354 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(314,12545),(353,12608),(392,12691),(414,12783),(433,12879),(504,12988),(484,13101),(523,13220),(0,13341)]
private def C2026p1 := absTableU 2 48957 C2026p1q
private theorem C2026p1Bound : p1619.wheel.CapTable C2026p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 48957 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++C2026p1)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1268954025993000000 258555000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1619.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound C2026p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(92,11153),(97,11174),(113,11198),(115,11223),(114,11255),(162,11281),(140,11314),(139,11357),(155,11394),(149,11431),(177,11469),(214,11507),(221,11555),(251,11611),(266,11669),(0,11734)]
private def C2028p0 := absTableU 2 43192 C2028p0q
private theorem C2028p0Bound : p1619.wheel.CapTable C2028p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 43192 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(311,11802),(312,11879),(363,11961),(307,12042),(341,12121),(417,12201),(379,12296),(451,12391),(0,12501)]
private def C2028p1 := absTableU 2 45908 C2028p1q
private theorem C2028p1Bound : p1619.wheel.CapTable C2028p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 45908 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++C2028p1)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1265610682059000000 257969000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p1619.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound C2028p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(98,10446),(93,10471),(119,10496),(119,10521),(142,10552),(144,10585),(118,10623),(138,10654),(169,10688),(162,10728),(191,10771),(203,10814),(204,10863),(238,10918),(248,10971),(0,11030)]
private def C2030p0 := absTableU 2 40272 C2030p0q
private theorem C2030p0Bound : p1619.wheel.CapTable C2030p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 40272 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(317,11097),(335,11167),(362,11252),(364,11339),(384,11431),(445,11525),(299,11627),(0,11695)]
private def C2030p1 := absTableU 2 42946 C2030p1q
private theorem C2030p1Bound : p1619.wheel.CapTable C2030p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 42946 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++C2030p1)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1262727788577000000 257385000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p1619.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound C2030p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2030 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209LightWAt1904t2302Part7
end
section
namespace ClosedCusp.Panel209LightWAt1904t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At209To210Span6 Panel209WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(64,9780),(70,9800),(109,9817),(117,9839),(95,9867),(101,9897),(121,9923),(124,9949),(130,9981),(131,10015),(142,10048),(185,10083),(186,10121),(206,10166),(205,10218),(0,10271)]
private def C2032p0 := absTableU 2 37521 C2032p0q
private theorem C2032p0Bound : p1619.wheel.CapTable C2032p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 37521 C2032p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(244,10320),(272,10380),(323,10441),(336,10517),(356,10602),(333,10690),(327,10775),(414,10853),(0,10955)]
private def C2032p1 := absTableU 2 39735 C2032p1q
private theorem C2032p1Bound : p1619.wheel.CapTable C2032p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 39735 C2032p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := (C2032p0++C2032p1)
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1259337930109000000 256803000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p1619.wheel.CapTable C2032 := (PhysicalCap.append C2032p0Bound C2032p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(61,9164),(72,9179),(65,9195),(103,9214),(106,9235),(107,9260),(117,9290),(144,9311),(145,9348),(138,9388),(142,9424),(176,9456),(176,9499),(197,9544),(216,9591),(0,9645)]
private def C2034p0 := absTableU 2 34948 C2034p0q
private theorem C2034p0Bound : p1619.wheel.CapTable C2034p0 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 34948 C2034p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(294,9698),(247,9762),(312,9829),(309,9904),(360,9978),(383,10068),(384,10151),(0,10248)]
private def C2034p1 := absTableU 2 37155 C2034p1q
private theorem C2034p1Bound : p1619.wheel.CapTable C2034p1 := QuotientTable.certify_fast p1619 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1619 37155 C2034p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1619 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := (C2034p0++C2034p1)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1257024219785000000 256223000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p1619.wheel.CapTable C2034 := (PhysicalCap.append C2034p0Bound C2034p1Bound)
  exact RowWheel.cap_paid (domain:=p1619.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
private def C2036p0q : List (ℕ×ℕ) := [(83,8588),(111,8614),(101,8639),(141,8664),(166,8692),(182,8730),(173,8777),(170,8825),(199,8870),(170,8917),(188,8968),(214,9014),(222,9062),(259,9119),(279,9179),(0,9248)]
private def C2036p0 := absTableU 2 32613 C2036p0q
private theorem C2036p0Bound : p113.wheel.CapTable C2036p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32613 C2036p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p1q : List (ℕ×ℕ) := [(305,9323),(351,9406),(366,9485),(105,9581),(0,9604)]
private def C2036p1 := absTableU 2 35620 C2036p1q
private theorem C2036p1Bound : p113.wheel.CapTable C2036p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35620 C2036p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2036 : List (ℕ×ℕ) := (C2036p0++C2036p1)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1254774639070000000 255645000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p113.wheel.CapTable C2036 := (PhysicalCap.append C2036p0Bound C2036p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
private def C2038p0q : List (ℕ×ℕ) := [(61,8032),(92,8049),(86,8066),(74,8090),(82,8115),(109,8133),(122,8157),(157,8182),(145,8219),(150,8261),(171,8301),(168,8341),(165,8386),(198,8431),(219,8475),(0,8528)]
private def C2038p0 := absTableU 2 30361 C2038p0q
private theorem C2038p0Bound : p113.wheel.CapTable C2038p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30361 C2038p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2038p1q : List (ℕ×ℕ) := [(227,8586),(258,8647),(269,8706),(285,8773),(255,8847),(322,8904),(6,8987),(0,8993)]
private def C2038p1 := absTableU 2 32608 C2038p1q
private theorem C2038p1Bound : p113.wheel.CapTable C2038p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32608 C2038p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2038 : List (ℕ×ℕ) := (C2038p0++C2038p1)
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1250097235124000000 255068000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p113.wheel.CapTable C2038 := (PhysicalCap.append C2038p0Bound C2038p1Bound)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl .leaf job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(75,7527),(14,7546),(67,7549),(6,7566),(10,7568),(56,7571),(2,7588),(9,7589),(46,7593),(2,7605),(22,7606),(21,7609),(17,7615),(11,7618),(9,7619),(12,7623),(10,7628),(10,7631),(4,7635),(6,7637),(0,7641),(19,7642),(6,7646),(14,7647),(10,7650),(12,7652),(4,7654),(7,7656),(39,7659),(10,7664),(6,7665),(0,7666),(23,7667),(14,7675),(5,7678),(10,7681),(9,7684),(4,7686),(0,7688),(2,7689),(10,7690),(33,7693),(13,7699),(0,7703),(10,7704),(8,7707),(6,7708),(18,7710),(2,7715),(2,7716),(26,7717),(10,7722),(11,7725),(13,7727),(2,7731),(2,7733),(32,7734),(6,7737),(5,7739),(0,7742),(13,7743),(1,7747),(11,7748),(2,7751),(1,7752),(13,7754),(1,7759),(52,7760),(0,7766),(0,7767),(14,7768),(5,7770),(2,7772),(2,7773),(1,7776),(8,7777),(3,7781),(5,7783),(5,7784),(19,7785),(5,7790),(8,7792),(0,7794),(16,7795),(12,7798),(29,7800),(7,7805),(6,7807),(1,7810),(3,7811),(1,7812),(2,7813),(3,7815),(0,7816),(6,7818),(2,7821),(0,7822),(19,7823),(9,7825),(8,7827),(7,7829),(6,7831),(8,7833),(13,7834),(8,7835),(7,7837),(1,7839),(12,7840),(2,7842),(1,7843),(1,7844),(2,7845),(0,7847),(21,7848),(7,7851),(17,7852),(10,7855),(0,7857),(1,7858),(2,7859),(39,7862),(1,7871),(8,7872),(0,7874),(2,7875),(4,7876),(18,7877),(1,7881),(20,7882),(6,7885),(5,7887),(1,7889),(3,7890),(19,7892),(3,7897),(6,7899),(9,7901),(2,7902),(12,7904),(5,7905),(1,7907),(8,7908),(1,7910),(6,7911),(0,7913),(26,7915),(11,7921),(1,7924),(2,7925),(20,7926),(3,7928),(5,7929),(1,7931),(20,7932),(11,7933),(6,7937),(18,7938),(5,7942),(25,7944),(1,7946),(6,7947),(1,7950),(0,7952),(16,7953),(1,7957),(6,7958),(3,7961),(25,7963),(14,7967),(8,7973),(11,7975),(2,7976),(6,7978),(1,7980),(14,7981),(2,7985),(13,7987),(1,7991),(3,7992),(11,7993),(4,7995),(1,7997),(12,7998),(24,7999),(2,8007),(1,8009),(29,8010),(4,8016),(12,8017),(9,8020),(15,8022),(6,8026),(28,8029),(0,8033),(10,8034),(2,8037),(0,8038),(13,8039),(1,8040),(1,8041),(4,8042),(33,8043),(2,8055),(46,8056),(11,8062),(0,8064),(16,8065),(0,8066),(1,8067),(3,8069),(7,8070),(15,8074),(33,8079),(15,8085),(6,8088),(1,8091),(14,8093),(4,8098),(9,8100),(4,8104),(9,8106),(9,8109),(19,8110),(2,8118),(10,8119),(24,8120),(15,8125),(6,8129),(7,8131),(12,8134),(6,8136),(11,8139),(10,8143),(36,8147),(34,8152),(6,8158),(7,8159),(10,8161),(3,8164),(3,8165),(7,8167),(36,8170),(5,8178),(39,8181),(35,8184),(50,8192),(12,8203),(7,8206),(32,8209),(1,8213),(14,8214),(12,8221),(27,8226),(12,8232),(60,8236),(16,8252),(7,8258),(0,8261),(51,8262),(5,8274),(27,8275),(14,8282),(46,8286),(2,8301),(16,8303),(32,8308),(46,8315),(53,8328),(22,8340),(13,8343),(63,8347),(13,8365),(81,8371),(5,8389),(101,8392),(0,8416)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(75,7527),(14,7546),(67,7549),(6,7566),(10,7568),(56,7571),(2,7588),(9,7589),(46,7593),(2,7605),(22,7606),(21,7609),(17,7615),(11,7618),(9,7619),(12,7623)]
private def wheel2040At0Caps := absTableU 2 28308 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28308 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(10,7628),(10,7631),(4,7635),(6,7637),(0,7641),(19,7642),(6,7646),(14,7647),(10,7650),(12,7652),(4,7654),(7,7656),(39,7659),(10,7664),(6,7665),(0,7666)]
private def wheel2040At16Caps := absTableU 2 28703 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28703 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(23,7667),(14,7675),(5,7678),(10,7681),(9,7684),(4,7686),(0,7688),(2,7689),(10,7690),(33,7693),(13,7699),(0,7703),(10,7704),(8,7707),(6,7708),(18,7710)]
private def wheel2040At32Caps := absTableU 2 28876 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28876 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(2,7715),(2,7716),(26,7717),(10,7722),(11,7725),(13,7727),(2,7731),(2,7733),(32,7734),(6,7737),(5,7739),(0,7742),(13,7743),(1,7747),(11,7748),(2,7751)]
private def wheel2040At48Caps := absTableU 2 29057 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29057 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(1,7752),(13,7754),(1,7759),(52,7760),(0,7766),(0,7767),(14,7768),(5,7770),(2,7772),(2,7773),(1,7776),(8,7777),(3,7781),(5,7783),(5,7784),(19,7785)]
private def wheel2040At64Caps := absTableU 2 29211 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29211 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(5,7790),(8,7792),(0,7794),(16,7795),(12,7798),(29,7800),(7,7805),(6,7807),(1,7810),(3,7811),(1,7812),(2,7813),(3,7815),(0,7816),(6,7818),(2,7821)]
private def wheel2040At80Caps := absTableU 2 29358 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29358 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(0,7822),(19,7823),(9,7825),(8,7827),(7,7829),(6,7831),(8,7833),(13,7834),(8,7835),(7,7837),(1,7839),(12,7840),(2,7842),(1,7843),(1,7844),(2,7845)]
private def wheel2040At96Caps := absTableU 2 29475 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29475 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(0,7847),(21,7848),(7,7851),(17,7852),(10,7855),(0,7857),(1,7858),(2,7859),(39,7862),(1,7871),(8,7872),(0,7874),(2,7875),(4,7876),(18,7877),(1,7881)]
private def wheel2040At112Caps := absTableU 2 29595 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29595 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(20,7882),(6,7885),(5,7887),(1,7889),(3,7890),(19,7892),(3,7897),(6,7899),(9,7901),(2,7902),(12,7904),(5,7905),(1,7907),(8,7908),(1,7910),(6,7911)]
private def wheel2040At128Caps := absTableU 2 29742 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29742 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(0,7913),(26,7915),(11,7921),(1,7924),(2,7925),(20,7926),(3,7928),(5,7929),(1,7931),(20,7932),(11,7933),(6,7937),(18,7938),(5,7942),(25,7944),(1,7946)]
private def wheel2040At144Caps := absTableU 2 29865 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29865 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(6,7947),(1,7950),(0,7952),(16,7953),(1,7957),(6,7958),(3,7961),(25,7963),(14,7967),(8,7973),(11,7975),(2,7976),(6,7978),(1,7980),(14,7981),(2,7985)]
private def wheel2040At160Caps := absTableU 2 30036 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30036 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(13,7987),(1,7991),(3,7992),(11,7993),(4,7995),(1,7997),(12,7998),(24,7999),(2,8007),(1,8009),(29,8010),(4,8016),(12,8017),(9,8020),(15,8022),(6,8026)]
private def wheel2040At176Caps := absTableU 2 30168 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30168 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(28,8029),(0,8033),(10,8034),(2,8037),(0,8038),(13,8039),(1,8040),(1,8041),(4,8042),(33,8043),(2,8055),(46,8056),(11,8062),(0,8064),(16,8065),(0,8066)]
private def wheel2040At192Caps := absTableU 2 30331 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30331 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(1,8067),(3,8069),(7,8070),(15,8074),(33,8079),(15,8085),(6,8088),(1,8091),(14,8093),(4,8098),(9,8100),(4,8104),(9,8106),(9,8109),(19,8110),(2,8118)]
private def wheel2040At208Caps := absTableU 2 30514 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30514 wheel2040At208Qs (by decide +kernel)
private def wheel2040At224Qs : List (ℕ×ℕ) := [(10,8119),(24,8120),(15,8125),(6,8129),(7,8131),(12,8134),(6,8136),(11,8139),(10,8143),(36,8147),(34,8152),(6,8158),(7,8159),(10,8161),(3,8164),(3,8165)]
private def wheel2040At224Caps := absTableU 2 30681 wheel2040At224Qs
private theorem wheel2040At224 : p109.wheel.CapTable wheel2040At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30681 wheel2040At224Qs (by decide +kernel)
private def wheel2040At240Qs : List (ℕ×ℕ) := [(7,8167),(36,8170),(5,8178),(39,8181),(35,8184),(50,8192),(12,8203),(7,8206),(32,8209),(1,8213),(14,8214),(12,8221),(27,8226),(12,8232),(60,8236),(16,8252)]
private def wheel2040At240Caps := absTableU 2 30897 wheel2040At240Qs
private theorem wheel2040At240 : p109.wheel.CapTable wheel2040At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30897 wheel2040At240Qs (by decide +kernel)
private def wheel2040At256Qs : List (ℕ×ℕ) := [(7,8258),(0,8261),(51,8262),(5,8274),(27,8275),(14,8282),(46,8286),(2,8301),(16,8303),(32,8308),(46,8315),(53,8328),(22,8340),(13,8343),(63,8347),(13,8365)]
private def wheel2040At256Caps := absTableU 2 31278 wheel2040At256Qs
private theorem wheel2040At256 : p109.wheel.CapTable wheel2040At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31278 wheel2040At256Qs (by decide +kernel)
private def wheel2040At272Qs : List (ℕ×ℕ) := [(81,8371),(5,8389),(101,8392),(0,8416)]
private def wheel2040At272Caps := absTableU 2 31704 wheel2040At272Qs
private theorem wheel2040At272 : p109.wheel.CapTable wheel2040At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31704 wheel2040At272Qs (by decide +kernel)
def C2040 : List (ℕ×ℕ) := [wheel2040At0Caps,wheel2040At16Caps,wheel2040At32Caps,wheel2040At48Caps,wheel2040At64Caps,wheel2040At80Caps,wheel2040At96Caps,wheel2040At112Caps,wheel2040At128Caps,wheel2040At144Caps,wheel2040At160Caps,wheel2040At176Caps,wheel2040At192Caps,wheel2040At208Caps,wheel2040At224Caps,wheel2040At240Caps,wheel2040At256Caps,wheel2040At272Caps].flatten
private theorem caps2040 : p109.wheel.CapTable C2040 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2040At256 item hit
  · exact wheel2040At272 item hit
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1241514541931000000 254493000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(68,7056),(0,7076),(76,7077),(8,7093),(2,7095),(79,7096),(1,7114),(10,7115),(1,7117),(63,7118),(11,7137),(13,7138),(14,7139),(25,7144),(14,7153),(8,7158),(22,7159),(13,7167),(12,7171),(15,7173),(7,7178),(30,7179),(1,7188),(11,7189),(2,7190),(29,7191),(0,7199),(4,7200),(29,7202),(2,7204),(11,7206),(12,7212),(25,7216),(6,7219),(7,7221),(3,7224),(4,7225),(0,7226),(4,7227),(21,7229),(12,7234),(5,7240),(6,7242),(8,7243),(8,7247),(14,7248),(11,7249),(17,7251),(19,7255),(1,7258),(5,7259),(4,7260),(9,7261),(13,7264),(11,7268),(0,7274),(0,7275),(27,7276),(2,7278),(5,7279),(12,7280),(11,7282),(16,7286),(12,7290),(2,7292),(13,7294),(0,7296),(1,7297),(1,7298),(18,7299),(5,7302),(17,7303),(20,7308),(2,7313),(4,7314),(2,7317),(6,7318),(2,7320),(29,7323),(6,7330),(15,7331),(4,7332),(1,7333),(8,7334),(3,7337),(10,7339),(2,7342),(0,7343),(8,7344),(5,7348),(4,7349),(2,7351),(2,7352),(14,7354),(12,7359),(7,7361),(26,7363),(0,7365),(19,7366),(5,7367),(23,7369),(6,7374),(11,7375),(1,7376),(6,7377),(8,7380),(4,7382),(0,7385),(8,7386),(11,7387),(14,7391),(4,7394),(0,7397),(3,7398),(17,7400),(1,7401),(1,7402),(7,7403),(17,7405),(10,7409),(26,7410),(3,7416),(1,7419),(7,7420),(5,7423),(6,7426),(6,7428),(2,7429),(1,7430),(9,7431),(14,7432),(0,7435),(9,7436),(26,7438),(5,7440),(10,7442),(3,7444),(8,7445),(19,7446),(29,7451),(0,7457),(11,7458),(14,7462),(10,7466),(14,7469),(12,7471),(1,7475),(0,7476),(2,7477),(44,7478),(17,7488),(1,7494),(12,7495),(2,7496),(25,7497),(12,7500),(1,7507),(5,7508),(20,7509),(4,7517),(22,7518),(7,7522),(3,7523),(7,7524),(19,7527),(1,7532),(7,7533),(21,7535),(14,7541),(19,7545),(12,7548),(8,7551),(0,7552),(9,7553),(12,7556),(13,7559),(18,7562),(26,7568),(1,7574),(5,7575),(5,7578),(7,7579),(1,7581),(24,7582),(24,7591),(23,7596),(5,7605),(30,7606),(8,7612),(1,7613),(2,7614),(5,7615),(24,7617),(8,7621),(1,7623),(12,7624),(39,7629),(27,7644),(6,7648),(1,7650),(5,7651),(20,7651),(7,7656),(8,7659),(1,7662),(44,7663),(1,7666),(45,7666),(26,7681),(2,7689),(13,7690),(17,7694),(23,7697),(50,7702),(14,7716),(56,7720),(19,7733),(22,7736),(26,7739),(10,7750),(5,7752),(19,7755),(5,7761),(78,7762),(13,7781),(21,7785),(54,7790),(16,7802),(3,7805),(88,7805),(46,7831),(46,7839),(37,7851),(56,7857),(0,7874)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(68,7056),(0,7076),(76,7077),(8,7093),(2,7095),(79,7096),(1,7114),(10,7115),(1,7117),(63,7118),(11,7137),(13,7138),(14,7139),(25,7144),(14,7153),(8,7158)]
private def wheel2042At0Caps := absTableU 2 26391 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26391 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(22,7159),(13,7167),(12,7171),(15,7173),(7,7178),(30,7179),(1,7188),(11,7189),(2,7190),(29,7191),(0,7199),(4,7200),(29,7202),(2,7204),(11,7206),(12,7212)]
private def wheel2042At16Caps := absTableU 2 26800 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26800 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(25,7216),(6,7219),(7,7221),(3,7224),(4,7225),(0,7226),(4,7227),(21,7229),(12,7234),(5,7240),(6,7242),(8,7243),(8,7247),(14,7248),(11,7249),(17,7251)]
private def wheel2042At32Caps := absTableU 2 27016 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27016 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(19,7255),(1,7258),(5,7259),(4,7260),(9,7261),(13,7264),(11,7268),(0,7274),(0,7275),(27,7276),(2,7278),(5,7279),(12,7280),(11,7282),(16,7286),(12,7290)]
private def wheel2042At48Caps := absTableU 2 27183 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27183 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(2,7292),(13,7294),(0,7296),(1,7297),(1,7298),(18,7299),(5,7302),(17,7303),(20,7308),(2,7313),(4,7314),(2,7317),(6,7318),(2,7320),(29,7323),(6,7330)]
private def wheel2042At64Caps := absTableU 2 27346 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27346 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(15,7331),(4,7332),(1,7333),(8,7334),(3,7337),(10,7339),(2,7342),(0,7343),(8,7344),(5,7348),(4,7349),(2,7351),(2,7352),(14,7354),(12,7359),(7,7361)]
private def wheel2042At80Caps := absTableU 2 27490 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27490 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(26,7363),(0,7365),(19,7366),(5,7367),(23,7369),(6,7374),(11,7375),(1,7376),(6,7377),(8,7380),(4,7382),(0,7385),(8,7386),(11,7387),(14,7391),(4,7394)]
private def wheel2042At96Caps := absTableU 2 27603 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27603 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(0,7397),(3,7398),(17,7400),(1,7401),(1,7402),(7,7403),(17,7405),(10,7409),(26,7410),(3,7416),(1,7419),(7,7420),(5,7423),(6,7426),(6,7428),(2,7429)]
private def wheel2042At112Caps := absTableU 2 27765 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27765 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(1,7430),(9,7431),(14,7432),(0,7435),(9,7436),(26,7438),(5,7440),(10,7442),(3,7444),(8,7445),(19,7446),(29,7451),(0,7457),(11,7458),(14,7462),(10,7466)]
private def wheel2042At128Caps := absTableU 2 27893 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27893 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(14,7469),(12,7471),(1,7475),(0,7476),(2,7477),(44,7478),(17,7488),(1,7494),(12,7495),(2,7496),(25,7497),(12,7500),(1,7507),(5,7508),(20,7509),(4,7517)]
private def wheel2042At144Caps := absTableU 2 28077 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28077 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(22,7518),(7,7522),(3,7523),(7,7524),(19,7527),(1,7532),(7,7533),(21,7535),(14,7541),(19,7545),(12,7548),(8,7551),(0,7552),(9,7553),(12,7556),(13,7559)]
private def wheel2042At160Caps := absTableU 2 28265 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28265 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(18,7562),(26,7568),(1,7574),(5,7575),(5,7578),(7,7579),(1,7581),(24,7582),(24,7591),(23,7596),(5,7605),(30,7606),(8,7612),(1,7613),(2,7614),(5,7615)]
private def wheel2042At176Caps := absTableU 2 28455 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28455 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(24,7617),(8,7621),(1,7623),(12,7624),(39,7629),(27,7644),(6,7648),(1,7650),(5,7651),(20,7651),(7,7656),(8,7659),(1,7662),(44,7663),(1,7666),(45,7666)]
private def wheel2042At192Caps := absTableU 2 28656 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28656 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(26,7681),(2,7689),(13,7690),(17,7694),(23,7697),(50,7702),(14,7716),(56,7720),(19,7733),(22,7736),(26,7739),(10,7750),(5,7752),(19,7755),(5,7761),(78,7762)]
private def wheel2042At208Caps := absTableU 2 28921 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28921 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(13,7781),(21,7785),(54,7790),(16,7802),(3,7805),(88,7805),(46,7831),(46,7839),(37,7851),(56,7857),(0,7874)]
private def wheel2042At224Caps := absTableU 2 29322 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29322 wheel2042At224Qs (by decide +kernel)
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
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1239385202694000000 253920000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(92,6614),(1,6632),(71,6633),(20,6651),(4,6656),(50,6659),(20,6670),(45,6674),(23,6682),(3,6685),(8,6689),(32,6693),(25,6701),(35,6708),(0,6715),(7,6717),(5,6720),(20,6724),(21,6727),(2,6732),(50,6733),(1,6745),(10,6746),(1,6749),(1,6750),(17,6751),(0,6757),(16,6758),(0,6764),(11,6765),(31,6769),(11,6775),(2,6780),(9,6781),(11,6783),(1,6785),(3,6786),(22,6787),(0,6792),(13,6793),(11,6797),(10,6801),(3,6804),(4,6806),(33,6807),(0,6815),(0,6816),(1,6817),(10,6818),(14,6819),(5,6823),(3,6826),(2,6827),(4,6828),(6,6829),(5,6831),(1,6833),(6,6834),(20,6835),(1,6841),(1,6842),(2,6843),(1,6844),(7,6845),(4,6848),(2,6849),(3,6850),(2,6851),(2,6853),(17,6854),(8,6856),(8,6858),(6,6860),(1,6861),(49,6862),(7,6868),(0,6870),(2,6871),(7,6872),(14,6873),(11,6875),(10,6878),(0,6879),(7,6880),(14,6882),(12,6886),(2,6887),(19,6888),(11,6893),(0,6897),(1,6898),(0,6900),(19,6901),(5,6906),(5,6908),(2,6910),(2,6912),(2,6913),(3,6915),(1,6916),(0,6917),(35,6918),(1,6922),(11,6923),(6,6924),(11,6925),(4,6927),(14,6928),(6,6931),(4,6934),(11,6935),(2,6939),(9,6940),(1,6942),(18,6943),(4,6947),(2,6948),(17,6949),(6,6953),(6,6954),(0,6958),(44,6959),(11,6968),(11,6971),(0,6973),(19,6974),(18,6977),(1,6979),(0,6980),(13,6981),(5,6983),(8,6985),(10,6989),(44,6991),(7,7000),(1,7001),(11,7002),(22,7004),(0,7011),(2,7012),(8,7013),(0,7017),(8,7018),(4,7020),(18,7021),(20,7026),(4,7032),(24,7034),(19,7039),(20,7046),(2,7050),(5,7051),(16,7053),(1,7057),(2,7058),(2,7059),(2,7060),(17,7061),(5,7065),(11,7067),(12,7071),(1,7074),(7,7075),(17,7078),(2,7082),(26,7082),(14,7085),(9,7088),(10,7091),(17,7095),(17,7097),(11,7102),(15,7105),(16,7109),(14,7113),(5,7117),(6,7119),(48,7122),(2,7135),(25,7136),(14,7139),(11,7143),(1,7149),(2,7150),(1,7151),(21,7152),(0,7157),(26,7158),(37,7165),(17,7176),(8,7179),(19,7181),(3,7186),(11,7189),(9,7190),(16,7193),(5,7197),(35,7199),(68,7204),(9,7224),(4,7227),(0,7229),(2,7230),(5,7230),(15,7232),(54,7237),(5,7249),(84,7250),(0,7270),(4,7271),(3,7273),(49,7276),(26,7282),(86,7289),(16,7311),(4,7314),(10,7317),(52,7322),(86,7332),(39,7361),(47,7366),(0,7374)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(92,6614),(1,6632),(71,6633),(20,6651),(4,6656),(50,6659),(20,6670),(45,6674),(23,6682),(3,6685),(8,6689),(32,6693),(25,6701),(35,6708),(0,6715),(7,6717)]
private def wheel2044At0Caps := absTableU 2 24595 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24595 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(5,6720),(20,6724),(21,6727),(2,6732),(50,6733),(1,6745),(10,6746),(1,6749),(1,6750),(17,6751),(0,6757),(16,6758),(0,6764),(11,6765),(31,6769),(11,6775)]
private def wheel2044At16Caps := absTableU 2 25047 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25047 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(2,6780),(9,6781),(11,6783),(1,6785),(3,6786),(22,6787),(0,6792),(13,6793),(11,6797),(10,6801),(3,6804),(4,6806),(33,6807),(0,6815),(0,6816),(1,6817)]
private def wheel2044At32Caps := absTableU 2 25260 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25260 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(10,6818),(14,6819),(5,6823),(3,6826),(2,6827),(4,6828),(6,6829),(5,6831),(1,6833),(6,6834),(20,6835),(1,6841),(1,6842),(2,6843),(1,6844),(7,6845)]
private def wheel2044At48Caps := absTableU 2 25399 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25399 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(4,6848),(2,6849),(3,6850),(2,6851),(2,6853),(17,6854),(8,6856),(8,6858),(6,6860),(1,6861),(49,6862),(7,6868),(0,6870),(2,6871),(7,6872),(14,6873)]
private def wheel2044At64Caps := absTableU 2 25503 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25503 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(11,6875),(10,6878),(0,6879),(7,6880),(14,6882),(12,6886),(2,6887),(19,6888),(11,6893),(0,6897),(1,6898),(0,6900),(19,6901),(5,6906),(5,6908),(2,6910)]
private def wheel2044At80Caps := absTableU 2 25651 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25651 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(2,6912),(2,6913),(3,6915),(1,6916),(0,6917),(35,6918),(1,6922),(11,6923),(6,6924),(11,6925),(4,6927),(14,6928),(6,6931),(4,6934),(11,6935),(2,6939)]
private def wheel2044At96Caps := absTableU 2 25785 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25785 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(9,6940),(1,6942),(18,6943),(4,6947),(2,6948),(17,6949),(6,6953),(6,6954),(0,6958),(44,6959),(11,6968),(11,6971),(0,6973),(19,6974),(18,6977),(1,6979)]
private def wheel2044At112Caps := absTableU 2 25914 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25914 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(0,6980),(13,6981),(5,6983),(8,6985),(10,6989),(44,6991),(7,7000),(1,7001),(11,7002),(22,7004),(0,7011),(2,7012),(8,7013),(0,7017),(8,7018),(4,7020)]
private def wheel2044At128Caps := absTableU 2 26097 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26097 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(18,7021),(20,7026),(4,7032),(24,7034),(19,7039),(20,7046),(2,7050),(5,7051),(16,7053),(1,7057),(2,7058),(2,7059),(2,7060),(17,7061),(5,7065),(11,7067)]
private def wheel2044At144Caps := absTableU 2 26256 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26256 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(12,7071),(1,7074),(7,7075),(17,7078),(2,7082),(26,7082),(14,7085),(9,7088),(10,7091),(17,7095),(17,7097),(11,7102),(15,7105),(16,7109),(14,7113),(5,7117)]
private def wheel2044At160Caps := absTableU 2 26440 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26440 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(6,7119),(48,7122),(2,7135),(25,7136),(14,7139),(11,7143),(1,7149),(2,7150),(1,7151),(21,7152),(0,7157),(26,7158),(37,7165),(17,7176),(8,7179),(19,7181)]
private def wheel2044At176Caps := absTableU 2 26649 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26649 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(3,7186),(11,7189),(9,7190),(16,7193),(5,7197),(35,7199),(68,7204),(9,7224),(4,7227),(0,7229),(2,7230),(5,7230),(15,7232),(54,7237),(5,7249),(84,7250)]
private def wheel2044At192Caps := absTableU 2 26903 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26903 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(0,7270),(4,7271),(3,7273),(49,7276),(26,7282),(86,7289),(16,7311),(4,7314),(10,7317),(52,7322),(86,7332),(39,7361),(47,7366),(0,7374)]
private def wheel2044At208Caps := absTableU 2 27244 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27244 wheel2044At208Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1237060911944000000 253348000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(39,6185),(29,6197),(13,6202),(35,6207),(17,6214),(3,6219),(22,6220),(18,6227),(8,6231),(16,6234),(1,6237),(7,6239),(18,6243),(9,6248),(2,6249),(21,6252),(1,6254),(20,6256),(14,6261),(0,6263),(25,6264),(24,6266),(2,6272),(1,6273),(11,6274),(12,6279),(5,6281),(21,6283),(12,6286),(0,6289),(5,6290),(16,6292),(2,6298),(6,6299),(7,6301),(8,6303),(2,6307),(24,6308),(1,6313),(5,6314),(33,6316),(4,6319),(17,6321),(2,6325),(2,6326),(21,6327),(22,6332),(8,6339),(0,6340),(1,6341),(12,6342),(1,6344),(3,6345),(11,6346),(20,6352),(5,6353),(4,6355),(3,6356),(4,6357),(2,6359),(1,6361),(3,6362),(5,6364),(14,6366),(7,6371),(7,6372),(4,6373),(12,6374),(1,6377),(3,6378),(1,6379),(17,6380),(4,6381),(2,6384),(15,6385),(5,6388),(2,6389),(11,6392),(0,6395),(1,6396),(23,6397),(6,6400),(4,6404),(0,6406),(2,6407),(6,6408),(1,6409),(12,6410),(4,6413),(1,6415),(23,6416),(5,6418),(2,6420),(9,6421),(19,6423),(3,6427),(5,6429),(1,6432),(12,6433),(1,6434),(7,6435),(20,6439),(4,6440),(0,6442),(15,6443),(2,6446),(9,6447),(13,6449),(0,6452),(11,6453),(2,6456),(13,6458),(0,6460),(8,6461),(1,6464),(3,6465),(9,6466),(3,6471),(2,6472),(11,6474),(3,6476),(40,6478),(4,6482),(1,6484),(5,6485),(11,6487),(20,6490),(0,6495),(5,6496),(1,6499),(4,6500),(2,6502),(8,6503),(6,6505),(4,6506),(9,6507),(1,6511),(8,6512),(11,6513),(5,6517),(4,6519),(14,6520),(0,6522),(6,6523),(2,6525),(1,6526),(1,6527),(7,6528),(16,6532),(1,6534),(2,6535),(7,6536),(3,6537),(19,6539),(2,6541),(4,6543),(4,6545),(1,6546),(5,6547),(4,6549),(12,6551),(13,6553),(11,6556),(0,6558),(1,6559),(13,6560),(22,6562),(4,6565),(1,6567),(13,6568),(4,6571),(9,6572),(1,6574),(27,6575),(2,6582),(1,6583),(2,6584),(23,6585),(8,6593),(2,6594),(8,6595),(5,6597),(3,6600),(16,6601),(2,6606),(0,6607),(7,6608),(4,6611),(5,6613),(21,6616),(2,6616),(3,6617),(1,6618),(12,6619),(4,6620),(2,6622),(18,6623),(6,6628),(15,6630),(2,6635),(9,6636),(4,6639),(20,6640),(8,6645),(3,6646),(8,6648),(1,6649),(10,6649),(20,6653),(21,6659),(3,6662),(17,6664),(12,6668),(2,6672),(21,6673),(2,6676),(2,6678),(26,6679),(6,6681),(5,6683),(17,6684),(5,6689),(9,6691),(1,6695),(35,6696),(17,6704),(3,6709),(2,6710),(31,6711),(4,6719),(2,6722),(0,6724),(12,6725),(28,6726),(49,6732),(6,6744),(9,6747),(6,6749),(0,6752),(31,6753),(21,6764),(20,6772),(13,6774),(2,6780),(16,6781),(4,6784),(1,6785),(16,6786),(3,6789),(47,6790),(21,6806),(5,6813),(12,6814),(19,6817),(37,6821),(7,6832),(13,6835),(15,6840),(6,6844),(42,6847),(10,6857),(59,6859),(9,6867),(71,6870),(7,6885),(80,6887),(0,6912)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(39,6185),(29,6197),(13,6202),(35,6207),(17,6214),(3,6219),(22,6220),(18,6227),(8,6231),(16,6234),(1,6237),(7,6239),(18,6243),(9,6248),(2,6249),(21,6252)]
private def wheel2046At0Caps := absTableU 2 22896 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22896 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(1,6254),(20,6256),(14,6261),(0,6263),(25,6264),(24,6266),(2,6272),(1,6273),(11,6274),(12,6279),(5,6281),(21,6283),(12,6286),(0,6289),(5,6290),(16,6292)]
private def wheel2046At16Caps := absTableU 2 23170 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23170 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(2,6298),(6,6299),(7,6301),(8,6303),(2,6307),(24,6308),(1,6313),(5,6314),(33,6316),(4,6319),(17,6321),(2,6325),(2,6326),(21,6327),(22,6332),(8,6339)]
private def wheel2046At32Caps := absTableU 2 23355 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23355 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(0,6340),(1,6341),(12,6342),(1,6344),(3,6345),(11,6346),(20,6352),(5,6353),(4,6355),(3,6356),(4,6357),(2,6359),(1,6361),(3,6362),(5,6364),(14,6366)]
private def wheel2046At48Caps := absTableU 2 23535 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23535 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(7,6371),(7,6372),(4,6373),(12,6374),(1,6377),(3,6378),(1,6379),(17,6380),(4,6381),(2,6384),(15,6385),(5,6388),(2,6389),(11,6392),(0,6395),(1,6396)]
private def wheel2046At64Caps := absTableU 2 23640 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23640 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(23,6397),(6,6400),(4,6404),(0,6406),(2,6407),(6,6408),(1,6409),(12,6410),(4,6413),(1,6415),(23,6416),(5,6418),(2,6420),(9,6421),(19,6423),(3,6427)]
private def wheel2046At80Caps := absTableU 2 23748 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23748 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(5,6429),(1,6432),(12,6433),(1,6434),(7,6435),(20,6439),(4,6440),(0,6442),(15,6443),(2,6446),(9,6447),(13,6449),(0,6452),(11,6453),(2,6456),(13,6458)]
private def wheel2046At96Caps := absTableU 2 23884 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23884 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(0,6460),(8,6461),(1,6464),(3,6465),(9,6466),(3,6471),(2,6472),(11,6474),(3,6476),(40,6478),(4,6482),(1,6484),(5,6485),(11,6487),(20,6490),(0,6495)]
private def wheel2046At112Caps := absTableU 2 24015 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24015 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(5,6496),(1,6499),(4,6500),(2,6502),(8,6503),(6,6505),(4,6506),(9,6507),(1,6511),(8,6512),(11,6513),(5,6517),(4,6519),(14,6520),(0,6522),(6,6523)]
private def wheel2046At128Caps := absTableU 2 24152 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24152 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(2,6525),(1,6526),(1,6527),(7,6528),(16,6532),(1,6534),(2,6535),(7,6536),(3,6537),(19,6539),(2,6541),(4,6543),(4,6545),(1,6546),(5,6547),(4,6549)]
private def wheel2046At144Caps := absTableU 2 24256 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24256 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(12,6551),(13,6553),(11,6556),(0,6558),(1,6559),(13,6560),(22,6562),(4,6565),(1,6567),(13,6568),(4,6571),(9,6572),(1,6574),(27,6575),(2,6582),(1,6583)]
private def wheel2046At160Caps := absTableU 2 24351 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24351 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(2,6584),(23,6585),(8,6593),(2,6594),(8,6595),(5,6597),(3,6600),(16,6601),(2,6606),(0,6607),(7,6608),(4,6611),(5,6613),(21,6616),(2,6616),(3,6617)]
private def wheel2046At176Caps := absTableU 2 24501 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24501 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(1,6618),(12,6619),(4,6620),(2,6622),(18,6623),(6,6628),(15,6630),(2,6635),(9,6636),(4,6639),(20,6640),(8,6645),(3,6646),(8,6648),(1,6649),(10,6649)]
private def wheel2046At192Caps := absTableU 2 24628 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24628 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(20,6653),(21,6659),(3,6662),(17,6664),(12,6668),(2,6672),(21,6673),(2,6676),(2,6678),(26,6679),(6,6681),(5,6683),(17,6684),(5,6689),(9,6691),(1,6695)]
private def wheel2046At208Caps := absTableU 2 24767 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24767 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(35,6696),(17,6704),(3,6709),(2,6710),(31,6711),(4,6719),(2,6722),(0,6724),(12,6725),(28,6726),(49,6732),(6,6744),(9,6747),(6,6749),(0,6752),(31,6753)]
private def wheel2046At224Caps := absTableU 2 24952 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24952 wheel2046At224Qs (by decide +kernel)
private def wheel2046At240Qs : List (ℕ×ℕ) := [(21,6764),(20,6772),(13,6774),(2,6780),(16,6781),(4,6784),(1,6785),(16,6786),(3,6789),(47,6790),(21,6806),(5,6813),(12,6814),(19,6817),(37,6821),(7,6832)]
private def wheel2046At240Caps := absTableU 2 25203 wheel2046At240Qs
private theorem wheel2046At240 : p109.wheel.CapTable wheel2046At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25203 wheel2046At240Qs (by decide +kernel)
private def wheel2046At256Qs : List (ℕ×ℕ) := [(13,6835),(15,6840),(6,6844),(42,6847),(10,6857),(59,6859),(9,6867),(71,6870),(7,6885),(80,6887),(0,6912)]
private def wheel2046At256Caps := absTableU 2 25463 wheel2046At256Qs
private theorem wheel2046At256 : p109.wheel.CapTable wheel2046At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25463 wheel2046At256Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps,wheel2046At240Caps,wheel2046At256Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2046At256 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1231848246755000000 252778000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209LightWAt1904t2302Part8
end
section
namespace ClosedCusp.Panel209LightWAt1904t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At209To210Span6 Panel209WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(59,5792),(9,5807),(56,5808),(8,5823),(62,5825),(1,5841),(2,5842),(35,5843),(3,5856),(1,5857),(17,5858),(0,5861),(34,5862),(8,5867),(15,5871),(4,5874),(3,5877),(5,5879),(4,5882),(8,5884),(0,5887),(32,5888),(10,5890),(7,5893),(6,5895),(7,5896),(7,5898),(1,5900),(21,5902),(5,5907),(10,5909),(18,5914),(7,5915),(2,5919),(0,5921),(1,5922),(0,5923),(1,5924),(17,5925),(26,5930),(2,5935),(20,5936),(4,5938),(1,5939),(31,5940),(5,5944),(2,5947),(7,5949),(3,5950),(14,5952),(15,5957),(6,5960),(2,5962),(1,5963),(5,5964),(1,5966),(0,5967),(18,5968),(9,5973),(2,5974),(11,5976),(8,5980),(2,5982),(17,5983),(8,5985),(7,5986),(6,5987),(13,5988),(19,5990),(4,5996),(3,5997),(2,5999),(2,6000),(2,6001),(8,6002),(14,6003),(11,6007),(20,6014),(2,6016),(7,6018),(5,6022),(0,6023),(1,6024),(11,6025),(2,6026),(1,6027),(1,6028),(13,6029),(2,6031),(11,6033),(2,6035),(0,6036),(14,6037),(2,6039),(4,6040),(2,6042),(8,6043),(0,6046),(1,6047),(12,6048),(13,6050),(11,6053),(5,6054),(4,6057),(5,6059),(1,6062),(2,6064),(16,6065),(8,6067),(8,6069),(3,6070),(19,6072),(3,6074),(2,6076),(3,6077),(7,6079),(4,6081),(0,6083),(3,6084),(0,6085),(5,6086),(3,6088),(1,6090),(0,6091),(7,6092),(2,6095),(17,6096),(27,6099),(13,6101),(0,6104),(1,6105),(2,6106),(3,6107),(8,6108),(1,6110),(2,6111),(2,6112),(0,6113),(14,6114),(13,6116),(0,6120),(4,6121),(12,6124),(5,6126),(3,6128),(6,6130),(4,6131),(18,6133),(3,6134),(6,6136),(9,6138),(6,6141),(5,6144),(4,6145),(1,6147),(18,6149),(8,6151),(13,6153),(3,6158),(3,6160),(9,6163),(3,6165),(30,6167),(2,6171),(1,6172),(2,6173),(8,6174),(2,6178),(4,6179),(24,6180),(0,6183),(7,6184),(3,6186),(8,6187),(4,6189),(3,6193),(5,6194),(5,6196),(26,6197),(2,6201),(6,6202),(1,6205),(4,6206),(0,6207),(13,6209),(23,6212),(5,6215),(5,6216),(6,6218),(5,6220),(6,6223),(1,6224),(7,6225),(5,6227),(0,6229),(20,6229),(14,6234),(3,6236),(7,6239),(4,6243),(13,6244),(3,6248),(6,6249),(23,6250),(1,6254),(7,6256),(27,6258),(2,6263),(26,6265),(24,6268),(1,6273),(2,6274),(1,6275),(13,6276),(7,6280),(3,6282),(21,6283),(11,6286),(1,6288),(16,6290),(5,6296),(0,6298),(8,6299),(22,6301),(26,6309),(2,6315),(10,6316),(43,6318),(4,6324),(2,6326),(6,6327),(13,6329),(36,6332),(22,6343),(13,6348),(30,6353),(5,6358),(1,6361),(33,6362),(21,6373),(51,6376),(9,6388),(27,6392),(10,6398),(24,6400),(5,6410),(67,6412),(8,6426),(65,6427),(74,6444),(0,6464)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(59,5792),(9,5807),(56,5808),(8,5823),(62,5825),(1,5841),(2,5842),(35,5843),(3,5856),(1,5857),(17,5858),(0,5861),(34,5862),(8,5867),(15,5871),(4,5874)]
private def wheel2048At0Caps := absTableU 2 21351 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21351 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(3,5877),(5,5879),(4,5882),(8,5884),(0,5887),(32,5888),(10,5890),(7,5893),(6,5895),(7,5896),(7,5898),(1,5900),(21,5902),(5,5907),(10,5909),(18,5914)]
private def wheel2048At16Caps := absTableU 2 21681 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21681 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(7,5915),(2,5919),(0,5921),(1,5922),(0,5923),(1,5924),(17,5925),(26,5930),(2,5935),(20,5936),(4,5938),(1,5939),(31,5940),(5,5944),(2,5947),(7,5949)]
private def wheel2048At32Caps := absTableU 2 21841 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21841 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(3,5950),(14,5952),(15,5957),(6,5960),(2,5962),(1,5963),(5,5964),(1,5966),(0,5967),(18,5968),(9,5973),(2,5974),(11,5976),(8,5980),(2,5982),(17,5983)]
private def wheel2048At48Caps := absTableU 2 21983 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21983 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(8,5985),(7,5986),(6,5987),(13,5988),(19,5990),(4,5996),(3,5997),(2,5999),(2,6000),(2,6001),(8,6002),(14,6003),(11,6007),(20,6014),(2,6016),(7,6018)]
private def wheel2048At64Caps := absTableU 2 22113 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22113 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(5,6022),(0,6023),(1,6024),(11,6025),(2,6026),(1,6027),(1,6028),(13,6029),(2,6031),(11,6033),(2,6035),(0,6036),(14,6037),(2,6039),(4,6040),(2,6042)]
private def wheel2048At80Caps := absTableU 2 22257 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22257 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(8,6043),(0,6046),(1,6047),(12,6048),(13,6050),(11,6053),(5,6054),(4,6057),(5,6059),(1,6062),(2,6064),(16,6065),(8,6067),(8,6069),(3,6070),(19,6072)]
private def wheel2048At96Caps := absTableU 2 22344 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22344 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(3,6074),(2,6076),(3,6077),(7,6079),(4,6081),(0,6083),(3,6084),(0,6085),(5,6086),(3,6088),(1,6090),(0,6091),(7,6092),(2,6095),(17,6096),(27,6099)]
private def wheel2048At112Caps := absTableU 2 22476 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22476 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(13,6101),(0,6104),(1,6105),(2,6106),(3,6107),(8,6108),(1,6110),(2,6111),(2,6112),(0,6113),(14,6114),(13,6116),(0,6120),(4,6121),(12,6124),(5,6126)]
private def wheel2048At128Caps := absTableU 2 22576 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22576 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(3,6128),(6,6130),(4,6131),(18,6133),(3,6134),(6,6136),(9,6138),(6,6141),(5,6144),(4,6145),(1,6147),(18,6149),(8,6151),(13,6153),(3,6158),(3,6160)]
private def wheel2048At144Caps := absTableU 2 22672 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22672 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(9,6163),(3,6165),(30,6167),(2,6171),(1,6172),(2,6173),(8,6174),(2,6178),(4,6179),(24,6180),(0,6183),(7,6184),(3,6186),(8,6187),(4,6189),(3,6193)]
private def wheel2048At160Caps := absTableU 2 22798 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22798 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(5,6194),(5,6196),(26,6197),(2,6201),(6,6202),(1,6205),(4,6206),(0,6207),(13,6209),(23,6212),(5,6215),(5,6216),(6,6218),(5,6220),(6,6223),(1,6224)]
private def wheel2048At176Caps := absTableU 2 22924 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22924 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(7,6225),(5,6227),(0,6229),(20,6229),(14,6234),(3,6236),(7,6239),(4,6243),(13,6244),(3,6248),(6,6249),(23,6250),(1,6254),(7,6256),(27,6258),(2,6263)]
private def wheel2048At192Caps := absTableU 2 23053 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23053 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(26,6265),(24,6268),(1,6273),(2,6274),(1,6275),(13,6276),(7,6280),(3,6282),(21,6283),(11,6286),(1,6288),(16,6290),(5,6296),(0,6298),(8,6299),(22,6301)]
private def wheel2048At208Caps := absTableU 2 23211 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23211 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(26,6309),(2,6315),(10,6316),(43,6318),(4,6324),(2,6326),(6,6327),(13,6329),(36,6332),(22,6343),(13,6348),(30,6353),(5,6358),(1,6361),(33,6362),(21,6373)]
private def wheel2048At224Caps := absTableU 2 23388 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23388 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(51,6376),(9,6388),(27,6392),(10,6398),(24,6400),(5,6410),(67,6412),(8,6426),(65,6427),(74,6444),(0,6464)]
private def wheel2048At240Caps := absTableU 2 23671 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23671 wheel2048At240Qs (by decide +kernel)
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
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1228417633645000000 252210000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(68,5430),(9,5442),(49,5445),(4,5460),(28,5462),(4,5474),(0,5475),(46,5477),(6,5483),(4,5486),(20,5488),(11,5491),(8,5496),(25,5497),(4,5501),(1,5503),(3,5504),(7,5506),(6,5508),(18,5512),(22,5517),(4,5521),(6,5522),(1,5525),(2,5526),(0,5527),(19,5528),(24,5531),(2,5537),(5,5538),(8,5540),(4,5542),(7,5544),(27,5547),(0,5551),(1,5552),(1,5553),(11,5555),(2,5559),(12,5560),(4,5562),(1,5564),(2,5565),(1,5566),(2,5567),(16,5569),(14,5570),(6,5572),(18,5573),(1,5576),(1,5577),(1,5578),(4,5579),(5,5581),(13,5583),(2,5586),(7,5587),(8,5592),(14,5594),(4,5596),(9,5598),(1,5600),(3,5601),(1,5602),(2,5603),(1,5605),(6,5606),(0,5607),(1,5608),(0,5609),(14,5611),(1,5612),(1,5613),(1,5614),(20,5615),(2,5617),(5,5619),(1,5620),(14,5621),(0,5623),(6,5624),(4,5626),(1,5629),(10,5630),(6,5631),(5,5633),(1,5635),(1,5636),(2,5637),(2,5638),(19,5639),(0,5641),(1,5642),(3,5643),(1,5645),(5,5646),(14,5647),(2,5649),(3,5650),(4,5651),(1,5652),(13,5653),(11,5655),(2,5657),(1,5658),(9,5659),(4,5661),(2,5662),(0,5664),(7,5665),(6,5668),(4,5669),(0,5670),(3,5671),(25,5672),(3,5676),(4,5677),(1,5678),(3,5679),(1,5681),(15,5682),(22,5685),(3,5687),(13,5688),(1,5691),(1,5692),(1,5693),(3,5694),(2,5695),(1,5697),(7,5698),(1,5700),(0,5701),(0,5702),(4,5703),(7,5705),(7,5707),(2,5710),(8,5711),(4,5713),(4,5715),(2,5716),(1,5717),(0,5719),(19,5720),(6,5721),(1,5722),(3,5723),(4,5724),(3,5725),(13,5727),(2,5730),(2,5731),(26,5733),(4,5734),(10,5737),(1,5739),(2,5741),(5,5742),(3,5745),(7,5747),(7,5750),(3,5751),(20,5753),(0,5756),(2,5757),(8,5758),(2,5762),(16,5763),(3,5764),(5,5767),(4,5768),(8,5769),(2,5771),(8,5772),(0,5773),(14,5774),(4,5778),(5,5779),(37,5780),(0,5788),(10,5789),(14,5790),(1,5793),(4,5795),(0,5797),(4,5798),(2,5799),(3,5800),(3,5802),(7,5803),(16,5805),(23,5809),(9,5814),(2,5815),(3,5816),(1,5817),(11,5818),(11,5821),(1,5824),(20,5825),(0,5829),(8,5830),(6,5832),(1,5835),(6,5835),(14,5837),(10,5841),(29,5843),(1,5851),(8,5852),(5,5854),(8,5857),(5,5859),(5,5862),(14,5864),(15,5866),(7,5870),(11,5870),(12,5873),(13,5879),(0,5880),(16,5881),(1,5890),(9,5891),(33,5894),(7,5897),(14,5899),(2,5903),(3,5903),(3,5904),(1,5905),(10,5906),(43,5911),(10,5922),(11,5922),(2,5929),(4,5931),(2,5933),(18,5934),(13,5938),(5,5941),(61,5942),(6,5951),(10,5954),(1,5957),(1,5958),(40,5959),(4,5970),(4,5973),(35,5974),(20,5985),(6,5990),(15,5991),(3,5993),(47,5994),(33,6003),(20,6013),(13,6021),(68,6022),(32,6042),(35,6049),(0,6060)]
def C2050 := absTableU 2 19887 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1226125733230000000 251643000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19887 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(37,5083),(29,5090),(14,5097),(30,5100),(10,5107),(1,5111),(41,5112),(5,5119),(6,5121),(2,5124),(31,5125),(0,5134),(1,5135),(9,5136),(1,5139),(29,5140),(0,5145),(7,5146),(0,5147),(10,5148),(20,5152),(2,5157),(0,5158),(3,5159),(27,5160),(19,5163),(0,5167),(8,5168),(17,5171),(6,5178),(4,5181),(12,5182),(1,5183),(11,5184),(2,5187),(0,5188),(7,5189),(15,5190),(2,5196),(1,5197),(12,5198),(17,5199),(3,5202),(6,5205),(1,5207),(2,5208),(4,5209),(10,5210),(5,5212),(0,5214),(2,5215),(10,5216),(2,5217),(9,5218),(1,5221),(3,5222),(1,5223),(1,5224),(18,5225),(0,5228),(2,5229),(5,5230),(16,5231),(3,5233),(8,5234),(4,5236),(5,5237),(3,5238),(2,5239),(4,5240),(9,5242),(2,5245),(5,5246),(3,5248),(4,5249),(20,5251),(1,5253),(4,5254),(11,5256),(6,5258),(2,5260),(3,5262),(11,5263),(2,5266),(10,5268),(11,5269),(14,5272),(8,5274),(4,5276),(4,5277),(4,5278),(3,5279),(4,5280),(2,5282),(2,5283),(8,5285),(4,5287),(2,5290),(9,5291),(2,5293),(2,5294),(0,5295),(1,5296),(8,5297),(11,5299),(8,5301),(8,5303),(1,5306),(2,5307),(4,5308),(19,5309),(1,5312),(1,5313),(1,5314),(2,5315),(11,5317),(3,5318),(2,5319),(1,5321),(5,5322),(2,5323),(11,5324),(7,5325),(2,5328),(1,5329),(12,5330),(7,5335),(4,5336),(3,5337),(2,5338),(1,5339),(2,5340),(8,5342),(3,5343),(11,5345),(19,5346),(2,5353),(5,5355),(0,5356),(4,5357),(6,5359),(8,5362),(11,5363),(1,5365),(0,5366),(13,5367),(5,5369),(13,5370),(1,5372),(1,5373),(3,5374),(1,5375),(1,5376),(1,5377),(17,5378),(14,5381),(1,5384),(2,5385),(0,5386),(4,5387),(9,5389),(2,5391),(3,5393),(6,5395),(0,5397),(10,5398),(3,5399),(1,5401),(1,5402),(1,5403),(0,5404),(3,5405),(8,5406),(3,5409),(4,5410),(14,5411),(1,5412),(13,5413),(1,5417),(11,5418),(12,5420),(1,5425),(0,5426),(5,5427),(20,5428),(11,5431),(4,5432),(0,5433),(3,5434),(4,5435),(1,5437),(18,5438),(31,5440),(2,5446),(13,5447),(3,5450),(2,5451),(1,5452),(4,5453),(1,5456),(14,5457),(3,5460),(2,5461),(5,5464),(7,5465),(0,5468),(2,5469),(2,5471),(11,5473),(1,5477),(32,5479),(0,5481),(14,5481),(4,5485),(2,5487),(29,5488),(2,5494),(4,5496),(6,5497),(27,5498),(1,5503),(3,5504),(4,5506),(3,5507),(11,5509),(7,5514),(6,5514),(1,5518),(26,5519),(3,5524),(1,5525),(11,5526),(5,5529),(21,5530),(1,5533),(24,5534),(2,5542),(4,5543),(0,5545),(1,5545),(32,5546),(1,5553),(16,5555),(6,5561),(8,5562),(1,5564),(5,5565),(18,5568),(26,5570),(19,5575),(20,5579),(10,5585),(10,5589),(22,5594),(29,5599),(2,5608),(6,5611),(13,5612),(4,5615),(44,5616),(26,5625),(8,5632),(24,5635),(1,5640),(63,5641),(13,5656),(49,5659),(0,5673)]
def C2052 := absTableU 2 18518 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1221884708827000000 251079000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18518 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(50,4764),(8,4777),(50,4780),(6,4790),(20,4793),(19,4797),(13,4804),(9,4808),(26,4812),(2,4817),(4,4819),(17,4820),(28,4825),(7,4830),(17,4833),(9,4836),(13,4839),(3,4843),(5,4846),(8,4850),(7,4852),(2,4856),(6,4857),(10,4859),(5,4861),(3,4864),(12,4865),(0,4869),(2,4870),(14,4871),(0,4873),(1,4874),(2,4875),(14,4877),(6,4878),(2,4881),(4,4882),(0,4883),(5,4884),(8,4885),(1,4887),(3,4888),(5,4889),(16,4891),(3,4895),(4,4896),(0,4897),(5,4898),(13,4900),(0,4901),(13,4902),(6,4905),(13,4906),(2,4907),(7,4909),(0,4913),(18,4914),(5,4917),(4,4921),(12,4923),(5,4924),(1,4925),(7,4926),(6,4930),(2,4932),(2,4933),(17,4934),(9,4936),(2,4937),(2,4938),(0,4939),(1,4940),(7,4941),(3,4943),(11,4945),(1,4946),(5,4947),(0,4949),(1,4950),(6,4951),(17,4952),(2,4953),(16,4955),(0,4956),(4,4957),(4,4958),(6,4959),(2,4961),(1,4963),(3,4964),(28,4965),(4,4970),(1,4971),(0,4972),(1,4973),(3,4974),(8,4975),(7,4978),(5,4980),(11,4981),(0,4983),(9,4984),(3,4985),(5,4986),(8,4988),(7,4992),(6,4993),(9,4994),(7,4996),(23,5001),(5,5004),(6,5005),(8,5006),(6,5010),(4,5013),(4,5014),(12,5016),(14,5018),(10,5022),(3,5025),(5,5027),(14,5028),(2,5030),(4,5031),(1,5033),(6,5034),(3,5035),(14,5037),(4,5040),(1,5044),(1,5045),(2,5046),(1,5047),(11,5050),(2,5052),(0,5053),(11,5054),(16,5057),(5,5060),(16,5062),(7,5064),(0,5067),(12,5068),(0,5069),(2,5070),(4,5072),(0,5073),(7,5074),(6,5077),(2,5079),(13,5080),(22,5085),(4,5086),(19,5088),(0,5093),(14,5094),(1,5097),(12,5098),(1,5100),(3,5101),(1,5102),(2,5102),(9,5103),(9,5104),(12,5107),(4,5112),(13,5113),(18,5115),(19,5117),(7,5125),(9,5126),(7,5128),(2,5131),(0,5132),(14,5133),(1,5139),(27,5140),(10,5145),(0,5147),(13,5148),(17,5154),(2,5157),(4,5158),(5,5160),(7,5161),(34,5161),(8,5168),(4,5171),(12,5173),(3,5178),(7,5180),(14,5182),(17,5184),(5,5190),(6,5190),(13,5193),(30,5198),(12,5202),(2,5208),(4,5209),(16,5210),(19,5214),(13,5219),(3,5223),(39,5225),(23,5233),(15,5237),(7,5241),(3,5244),(6,5245),(16,5248),(41,5252),(43,5261),(13,5272),(39,5274),(18,5285),(59,5292),(0,5308)]
def C2054 := absTableU 2 17292 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1219311697976000000 250516000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17292 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(30,4462),(16,4474),(35,4480),(2,4486),(21,4488),(15,4494),(6,4497),(0,4501),(46,4502),(1,4510),(6,4511),(6,4514),(25,4516),(24,4522),(7,4525),(9,4527),(1,4530),(5,4531),(0,4534),(42,4535),(9,4544),(0,4547),(11,4548),(10,4550),(14,4551),(8,4555),(11,4559),(0,4562),(10,4563),(6,4567),(22,4568),(0,4572),(7,4573),(3,4575),(8,4578),(3,4580),(1,4581),(2,4582),(2,4583),(2,4584),(1,4586),(11,4587),(19,4589),(3,4594),(2,4595),(14,4597),(2,4598),(14,4599),(11,4603),(0,4605),(2,4606),(4,4607),(2,4609),(8,4610),(10,4613),(2,4617),(2,4619),(6,4620),(11,4621),(5,4622),(2,4624),(5,4625),(12,4627),(2,4628),(4,4630),(11,4632),(0,4634),(23,4635),(1,4641),(8,4642),(3,4644),(5,4646),(13,4649),(3,4652),(5,4653),(1,4654),(4,4655),(4,4657),(3,4658),(1,4660),(2,4662),(10,4663),(2,4664),(17,4665),(2,4666),(1,4668),(25,4669),(1,4672),(8,4673),(0,4675),(2,4676),(1,4678),(3,4679),(1,4680),(8,4681),(2,4683),(13,4684),(6,4688),(0,4690),(1,4691),(2,4692),(12,4693),(18,4698),(1,4700),(1,4701),(10,4702),(9,4704),(8,4705),(8,4706),(9,4708),(1,4710),(14,4711),(2,4713),(12,4714),(10,4717),(0,4719),(2,4720),(7,4721),(2,4722),(20,4723),(3,4730),(14,4732),(2,4733),(6,4734),(2,4737),(6,4738),(29,4741),(5,4745),(2,4748),(2,4750),(3,4751),(7,4752),(2,4754),(4,4755),(9,4759),(2,4761),(6,4762),(40,4764),(4,4771),(1,4773),(3,4774),(9,4776),(0,4778),(2,4779),(9,4781),(9,4782),(1,4785),(3,4786),(12,4787),(19,4790),(18,4794),(12,4797),(0,4802),(5,4802),(9,4804),(3,4806),(15,4808),(6,4814),(6,4815),(1,4816),(4,4817),(25,4817),(11,4825),(10,4828),(11,4829),(19,4832),(9,4836),(4,4839),(5,4840),(0,4842),(4,4842),(0,4845),(14,4846),(2,4852),(27,4853),(0,4863),(13,4863),(6,4866),(23,4870),(7,4877),(9,4878),(29,4879),(3,4888),(5,4889),(3,4891),(21,4892),(31,4897),(1,4904),(1,4904),(23,4905),(8,4909),(10,4914),(5,4916),(48,4917),(4,4932),(18,4934),(16,4936),(18,4940),(53,4946),(29,4956),(24,4963),(0,4970)]
def C2056 := absTableU 2 16128 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1215477326059000000 249954000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16128 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(31,4177),(11,4188),(27,4191),(11,4199),(20,4203),(1,4208),(0,4210),(3,4211),(21,4214),(0,4217),(1,4218),(15,4219),(5,4222),(9,4224),(6,4226),(7,4228),(4,4229),(7,4231),(4,4234),(16,4236),(4,4237),(0,4239),(26,4240),(1,4245),(0,4246),(8,4247),(7,4249),(4,4252),(12,4254),(9,4256),(5,4257),(13,4259),(8,4261),(0,4262),(7,4263),(0,4265),(4,4266),(6,4268),(20,4270),(7,4273),(6,4274),(10,4276),(3,4277),(5,4279),(11,4283),(4,4284),(8,4287),(8,4288),(2,4291),(3,4292),(1,4294),(3,4295),(24,4297),(0,4302),(2,4303),(3,4304),(7,4305),(14,4307),(5,4311),(11,4312),(1,4313),(1,4314),(2,4315),(3,4316),(12,4317),(8,4320),(6,4323),(2,4326),(1,4327),(5,4328),(7,4329),(4,4331),(1,4332),(2,4334),(0,4335),(16,4337),(2,4340),(29,4341),(2,4345),(0,4346),(8,4347),(1,4348),(2,4349),(3,4350),(8,4351),(4,4354),(0,4356),(8,4357),(8,4358),(1,4359),(6,4360),(4,4363),(10,4365),(4,4367),(4,4369),(1,4371),(2,4372),(3,4373),(0,4375),(14,4376),(2,4377),(6,4378),(13,4380),(8,4383),(1,4385),(1,4386),(3,4387),(5,4388),(12,4389),(6,4393),(6,4395),(5,4397),(1,4399),(1,4400),(2,4401),(13,4402),(3,4404),(6,4405),(3,4407),(2,4408),(17,4409),(2,4413),(1,4414),(3,4415),(3,4417),(10,4418),(10,4420),(3,4423),(5,4425),(2,4427),(5,4428),(12,4429),(12,4431),(1,4432),(5,4433),(18,4434),(4,4437),(5,4438),(1,4441),(11,4443),(0,4447),(19,4448),(11,4450),(2,4452),(2,4453),(2,4454),(15,4455),(0,4457),(10,4458),(2,4459),(14,4461),(2,4466),(7,4467),(5,4469),(1,4472),(1,4473),(5,4474),(4,4476),(2,4477),(0,4478),(1,4479),(29,4480),(1,4485),(11,4485),(9,4490),(6,4491),(4,4494),(5,4495),(6,4496),(4,4499),(2,4501),(2,4504),(32,4505),(4,4508),(1,4509),(3,4509),(6,4511),(6,4514),(1,4516),(26,4517),(19,4523),(7,4524),(6,4526),(4,4528),(2,4530),(6,4532),(6,4536),(3,4536),(4,4538),(15,4539),(16,4542),(42,4546),(6,4556),(3,4559),(15,4560),(28,4564),(6,4571),(29,4573),(4,4583),(7,4585),(21,4588),(8,4593),(0,4595),(17,4596),(37,4599),(9,4609),(2,4612),(22,4614),(26,4621),(47,4627),(1,4637),(50,4639),(0,4654)]
def C2058 := absTableU 2 15016 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1211271562325000000 249394000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15016 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(41,3913),(10,3923),(24,3926),(9,3934),(7,3937),(21,3941),(4,3944),(11,3946),(7,3950),(3,3953),(5,3955),(17,3956),(18,3958),(14,3963),(1,3965),(19,3966),(10,3972),(7,3975),(5,3976),(5,3978),(15,3981),(14,3984),(1,3987),(9,3988),(10,3991),(3,3995),(4,3996),(12,3997),(5,3999),(7,4001),(6,4003),(5,4005),(1,4006),(11,4007),(2,4010),(2,4012),(8,4014),(3,4017),(5,4019),(12,4020),(1,4024),(2,4025),(0,4026),(12,4027),(0,4028),(11,4029),(2,4031),(1,4032),(2,4033),(1,4034),(9,4035),(4,4036),(5,4039),(3,4040),(5,4041),(11,4042),(4,4044),(6,4045),(0,4046),(4,4047),(12,4048),(1,4050),(6,4051),(11,4053),(1,4056),(0,4057),(4,4058),(3,4059),(5,4062),(2,4063),(10,4064),(10,4065),(9,4067),(0,4068),(3,4069),(7,4071),(10,4073),(10,4074),(9,4076),(2,4077),(5,4079),(2,4080),(2,4081),(2,4082),(3,4084),(1,4085),(3,4086),(3,4087),(10,4088),(14,4092),(8,4093),(10,4094),(1,4098),(1,4099),(1,4100),(7,4101),(4,4104),(4,4105),(2,4106),(21,4109),(2,4114),(1,4115),(0,4116),(1,4117),(6,4118),(31,4119),(0,4126),(7,4127),(1,4129),(3,4130),(5,4132),(4,4133),(7,4134),(1,4136),(2,4137),(5,4139),(14,4140),(3,4144),(6,4147),(1,4148),(7,4149),(6,4152),(10,4153),(8,4154),(0,4158),(19,4159),(5,4162),(2,4163),(17,4165),(5,4169),(2,4170),(0,4171),(14,4172),(1,4173),(2,4174),(0,4175),(6,4176),(6,4177),(4,4178),(1,4181),(5,4182),(4,4184),(3,4186),(15,4187),(3,4190),(0,4191),(1,4192),(18,4193),(10,4196),(6,4201),(0,4203),(1,4204),(17,4205),(1,4208),(0,4210),(1,4211),(0,4212),(0,4213),(18,4214),(7,4217),(11,4220),(7,4221),(2,4224),(13,4225),(10,4228),(1,4230),(1,4231),(3,4232),(4,4233),(21,4235),(1,4238),(0,4239),(5,4240),(23,4241),(8,4247),(2,4249),(4,4251),(1,4252),(15,4253),(9,4256),(4,4257),(7,4258),(18,4261),(12,4264),(13,4269),(8,4271),(29,4272),(0,4277),(5,4278),(40,4280),(3,4292),(0,4294),(10,4295),(26,4299),(7,4305),(2,4307),(43,4308),(25,4318),(18,4326),(0,4331),(8,4332),(37,4335),(46,4345),(0,4355)]
def C2060 := absTableU 2 13995 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1207703809641000000 248836000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13995 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(40,3668),(21,3678),(13,3683),(12,3688),(13,3694),(14,3697),(6,3701),(11,3703),(1,3707),(11,3708),(29,3709),(0,3717),(10,3718),(4,3721),(7,3723),(13,3727),(3,3729),(1,3731),(16,3732),(6,3735),(2,3736),(7,3737),(9,3740),(5,3742),(5,3744),(17,3747),(2,3751),(14,3752),(2,3754),(5,3755),(2,3756),(8,3757),(18,3760),(6,3764),(3,3765),(2,3767),(0,3768),(13,3769),(0,3772),(23,3773),(1,3777),(2,3778),(3,3779),(1,3781),(1,3782),(12,3784),(3,3787),(1,3788),(8,3789),(1,3791),(3,3792),(3,3794),(1,3795),(1,3796),(6,3797),(5,3798),(4,3800),(2,3801),(9,3802),(3,3803),(2,3805),(1,3806),(2,3807),(4,3808),(14,3809),(0,3811),(0,3812),(5,3813),(4,3815),(5,3816),(0,3817),(2,3819),(1,3820),(6,3821),(5,3822),(6,3823),(6,3824),(2,3826),(4,3827),(2,3828),(9,3829),(9,3831),(4,3832),(3,3833),(0,3834),(0,3835),(12,3836),(4,3838),(0,3839),(2,3840),(7,3842),(7,3843),(14,3846),(2,3848),(1,3849),(1,3850),(3,3851),(1,3852),(6,3853),(5,3855),(1,3856),(6,3857),(5,3859),(10,3860),(2,3861),(0,3862),(2,3863),(1,3864),(19,3865),(1,3868),(13,3869),(0,3872),(4,3873),(1,3874),(4,3875),(1,3876),(21,3877),(1,3878),(3,3880),(2,3881),(2,3882),(1,3883),(16,3884),(4,3888),(16,3890),(12,3893),(2,3895),(13,3896),(2,3900),(2,3901),(4,3903),(9,3905),(0,3907),(1,3908),(14,3909),(2,3911),(5,3912),(2,3913),(15,3915),(15,3918),(6,3922),(2,3923),(4,3924),(4,3925),(4,3927),(7,3929),(7,3932),(0,3933),(0,3934),(9,3934),(2,3937),(27,3939),(0,3945),(2,3945),(5,3946),(0,3948),(4,3949),(4,3950),(4,3951),(1,3954),(5,3955),(7,3956),(28,3957),(12,3963),(6,3965),(16,3967),(1,3972),(8,3973),(6,3975),(4,3976),(17,3977),(18,3982),(15,3986),(12,3992),(5,3996),(7,3998),(8,3999),(0,4000),(22,4001),(9,4007),(19,4010),(11,4018),(9,4021),(29,4025),(2,4031),(9,4032),(39,4036),(2,4044),(8,4045),(20,4046),(12,4051),(42,4055),(43,4067),(0,4075)]
def C2062 := absTableU 2 13051 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1204968544450000000 248280000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13051 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Panel209WheelTails.admiss Panel209WheelTails.degree 210 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209LightWAt1904t2302Part9
end
end

-- SmoothPrices.MiddleAux.R209.Physical360
section
namespace ClosedCusp.Panel209Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209Panel1700.paid pe
  · exact Panel209Panel1704.paid pe
  · exact Panel209Panel1708.paid pe
  · exact Panel209Panel1712.paid pe
  · exact Panel209Panel1716.paid pe
  · exact Panel209Panel1720.paid pe
  · exact Panel209Panel1724.paid pe
  · exact Panel209Panel1728.paid pe
  · exact Panel209Panel1732.paid pe
  · exact Panel209Panel1736.paid pe
  · exact Panel209Panel1740.paid pe
  · exact Panel209Panel1744.paid pe
  · exact Panel209Panel1748.paid pe
  · exact Panel209Panel1752.paid pe
  · exact Panel209Panel1756.paid pe
  · exact Panel209Panel1760.paid pe
  · exact Panel209Panel1764.paid pe
  · exact Panel209Panel1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209Panel1772.paid pe
  · exact Panel209Panel1776.paid pe
  · exact Panel209Panel1780.paid pe
  · exact Panel209Panel1784.paid pe
  · exact Panel209Panel1788.paid pe
  · exact Panel209Panel1792.paid pe
  · exact Panel209Panel1796.paid pe
  · exact Panel209Panel1800.paid pe
  · exact Panel209Panel1804.paid pe
  · exact Panel209PureFixed1808.paid pe
  · exact Panel209Panel1812.paid pe
  · exact Panel209Panel1816.paid pe
  · exact Panel209PureFixed1820.paid pe
  · exact Panel209PureFixed1824.paid pe
  · exact Panel209Panel1828.paid pe
  · exact Panel209Panel1832.paid pe
  · exact Panel209PureFixed1836.paid pe
  · exact Panel209PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209PureFixed1844.paid pe
  · exact Panel209PureFixed1848.paid pe
  · exact Panel209PureFixed1852.paid pe
  · exact Panel209PureFixed1856.paid pe
  · exact Panel209PureFixed1860.paid pe
  · exact Panel209PureFixed1864.paid pe
  · exact Panel209PureFixed1868.paid pe
  · exact Panel209PureFixed1872.paid pe
  · exact Panel209PureFixed1876.paid pe
  · exact Panel209PureFixed1880.paid pe
  · exact Panel209PureFixed1884.paid pe
  · exact Panel209PureFixed1888.paid pe
  · exact Panel209PureFixed1892.paid pe
  · exact Panel209PureFixed1896.paid pe
  · exact Panel209PureFixed1900.paid pe
  · exact Panel209LightWAt1904t2302Part0.paid1904
  · exact Panel209LightWAt1904t2302Part0.paid1906
  · exact Panel209LightWAt1904t2302Part0.paid1908
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part0.paid1910
  · exact Panel209LightWAt1904t2302Part0.paid1912
  · exact Panel209LightWAt1904t2302Part0.paid1914
  · exact Panel209LightWAt1904t2302Part0.paid1916
  · exact Panel209LightWAt1904t2302Part0.paid1918
  · exact Panel209LightWAt1904t2302Part1.paid1920
  · exact Panel209LightWAt1904t2302Part1.paid1922
  · exact Panel209LightWAt1904t2302Part1.paid1924
  · exact Panel209LightWAt1904t2302Part1.paid1926
  · exact Panel209LightWAt1904t2302Part1.paid1928
  · exact Panel209LightWAt1904t2302Part1.paid1930
  · exact Panel209LightWAt1904t2302Part1.paid1932
  · exact Panel209LightWAt1904t2302Part1.paid1934
  · exact Panel209LightWAt1904t2302Part2.paid1936
  · exact Panel209LightWAt1904t2302Part2.paid1938
  · exact Panel209LightWAt1904t2302Part2.paid1940
  · exact Panel209LightWAt1904t2302Part2.paid1942
  · exact Panel209LightWAt1904t2302Part2.paid1944
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part2.paid1946
  · exact Panel209LightWAt1904t2302Part2.paid1948
  · exact Panel209LightWAt1904t2302Part2.paid1950
  · exact Panel209LightWAt1904t2302Part3.paid1952
  · exact Panel209LightWAt1904t2302Part3.paid1954
  · exact Panel209LightWAt1904t2302Part3.paid1956
  · exact Panel209LightWAt1904t2302Part3.paid1958
  · exact Panel209LightWAt1904t2302Part3.paid1960
  · exact Panel209LightWAt1904t2302Part3.paid1962
  · exact Panel209LightWAt1904t2302Part3.paid1964
  · exact Panel209LightWAt1904t2302Part3.paid1966
  · exact Panel209LightWAt1904t2302Part4.paid1968
  · exact Panel209LightWAt1904t2302Part4.paid1970
  · exact Panel209LightWAt1904t2302Part4.paid1972
  · exact Panel209LightWAt1904t2302Part4.paid1974
  · exact Panel209LightWAt1904t2302Part4.paid1976
  · exact Panel209LightWAt1904t2302Part4.paid1978
  · exact Panel209LightWAt1904t2302Part4.paid1980
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part4.paid1982
  · exact Panel209LightWAt1904t2302Part5.paid1984
  · exact Panel209LightWAt1904t2302Part5.paid1986
  · exact Panel209LightWAt1904t2302Part5.paid1988
  · exact Panel209LightWAt1904t2302Part5.paid1990
  · exact Panel209LightWAt1904t2302Part5.paid1992
  · exact Panel209LightWAt1904t2302Part5.paid1994
  · exact Panel209LightWAt1904t2302Part5.paid1996
  · exact Panel209LightWAt1904t2302Part5.paid1998
  · exact Panel209LightWAt1904t2302Part6.paid2000
  · exact Panel209LightWAt1904t2302Part6.paid2002
  · exact Panel209LightWAt1904t2302Part6.paid2004
  · exact Panel209LightWAt1904t2302Part6.paid2006
  · exact Panel209LightWAt1904t2302Part6.paid2008
  · exact Panel209LightWAt1904t2302Part6.paid2010
  · exact Panel209LightWAt1904t2302Part6.paid2012
  · exact Panel209LightWAt1904t2302Part6.paid2014
  · exact Panel209LightWAt1904t2302Part7.paid2016
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part7.paid2018
  · exact Panel209LightWAt1904t2302Part7.paid2020
  · exact Panel209LightWAt1904t2302Part7.paid2022
  · exact Panel209LightWAt1904t2302Part7.paid2024
  · exact Panel209LightWAt1904t2302Part7.paid2026
  · exact Panel209LightWAt1904t2302Part7.paid2028
  · exact Panel209LightWAt1904t2302Part7.paid2030
  · exact Panel209LightWAt1904t2302Part8.paid2032
  · exact Panel209LightWAt1904t2302Part8.paid2034
  · exact Panel209LightWAt1904t2302Part8.paid2036
  · exact Panel209LightWAt1904t2302Part8.paid2038
  · exact Panel209LightWAt1904t2302Part8.paid2040
  · exact Panel209LightWAt1904t2302Part8.paid2042
  · exact Panel209LightWAt1904t2302Part8.paid2044
  · exact Panel209LightWAt1904t2302Part8.paid2046
  · exact Panel209LightWAt1904t2302Part9.paid2048
  · exact Panel209LightWAt1904t2302Part9.paid2050
  · exact Panel209LightWAt1904t2302Part9.paid2052
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part9.paid2054
  · exact Panel209LightWAt1904t2302Part9.paid2056
  · exact Panel209LightWAt1904t2302Part9.paid2058
  · exact Panel209LightWAt1904t2302Part9.paid2060
  · exact Panel209LightWAt1904t2302Part9.paid2062
  · exact Panel209LightWAt1904t2302Part10.paid2064
  · exact Panel209LightWAt1904t2302Part10.paid2066
  · exact Panel209LightWAt1904t2302Part10.paid2068
  · exact Panel209LightWAt1904t2302Part10.paid2070
  · exact Panel209LightWAt1904t2302Part10.paid2072
  · exact Panel209LightWAt1904t2302Part10.paid2074
  · exact Panel209LightWAt1904t2302Part10.paid2076
  · exact Panel209LightWAt1904t2302Part10.paid2078
  · exact Panel209LightWAt1904t2302Part11.paid2080
  · exact Panel209LightWAt1904t2302Part11.paid2082
  · exact Panel209LightWAt1904t2302Part11.paid2084
  · exact Panel209LightWAt1904t2302Part11.paid2086
  · exact Panel209LightWAt1904t2302Part11.paid2088
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part11.paid2090
  · exact Panel209LightWAt1904t2302Part11.paid2092
  · exact Panel209LightWAt1904t2302Part11.paid2094
  · exact Panel209LightWAt1904t2302Part12.paid2096
  · exact Panel209LightWAt1904t2302Part12.paid2098
  · exact Panel209LightWAt1904t2302Part12.paid2100
  · exact Panel209LightWAt1904t2302Part12.paid2102
  · exact Panel209LightWAt1904t2302Part12.paid2104
  · exact Panel209LightWAt1904t2302Part12.paid2106
  · exact Panel209LightWAt1904t2302Part12.paid2108
  · exact Panel209LightWAt1904t2302Part12.paid2110
  · exact Panel209LightWAt1904t2302Part13.paid2112
  · exact Panel209LightWAt1904t2302Part13.paid2114
  · exact Panel209LightWAt1904t2302Part13.paid2116
  · exact Panel209LightWAt1904t2302Part13.paid2118
  · exact Panel209LightWAt1904t2302Part13.paid2120
  · exact Panel209LightWAt1904t2302Part13.paid2122
  · exact Panel209LightWAt1904t2302Part13.paid2124
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part13.paid2126
  · exact Panel209LightWAt1904t2302Part14.paid2128
  · exact Panel209LightWAt1904t2302Part14.paid2130
  · exact Panel209LightWAt1904t2302Part14.paid2132
  · exact Panel209LightWAt1904t2302Part14.paid2134
  · exact Panel209LightWAt1904t2302Part14.paid2136
  · exact Panel209LightWAt1904t2302Part14.paid2138
  · exact Panel209LightWAt1904t2302Part14.paid2140
  · exact Panel209LightWAt1904t2302Part14.paid2142
  · exact Panel209LightWAt1904t2302Part15.paid2144
  · exact Panel209LightWAt1904t2302Part15.paid2146
  · exact Panel209LightWAt1904t2302Part15.paid2148
  · exact Panel209LightWAt1904t2302Part15.paid2150
  · exact Panel209LightWAt1904t2302Part15.paid2152
  · exact Panel209LightWAt1904t2302Part15.paid2154
  · exact Panel209LightWAt1904t2302Part15.paid2156
  · exact Panel209LightWAt1904t2302Part15.paid2158
  · exact Panel209LightWAt1904t2302Part16.paid2160
end ClosedCusp.Panel209Funding
end

-- SmoothPrices.MiddleAux.R209.Physical540
section
namespace ClosedCusp.Panel209Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part16.paid2162
  · exact Panel209LightWAt1904t2302Part16.paid2164
  · exact Panel209LightWAt1904t2302Part16.paid2166
  · exact Panel209LightWAt1904t2302Part16.paid2168
  · exact Panel209LightWAt1904t2302Part16.paid2170
  · exact Panel209LightWAt1904t2302Part16.paid2172
  · exact Panel209LightWAt1904t2302Part16.paid2174
  · exact Panel209LightWAt1904t2302Part17.paid2176
  · exact Panel209LightWAt1904t2302Part17.paid2178
  · exact Panel209LightWAt1904t2302Part17.paid2180
  · exact Panel209LightWAt1904t2302Part17.paid2182
  · exact Panel209LightWAt1904t2302Part17.paid2184
  · exact Panel209LightWAt1904t2302Part17.paid2186
  · exact Panel209LightWAt1904t2302Part17.paid2188
  · exact Panel209LightWAt1904t2302Part17.paid2190
  · exact Panel209LightWAt1904t2302Part18.paid2192
  · exact Panel209LightWAt1904t2302Part18.paid2194
  · exact Panel209LightWAt1904t2302Part18.paid2196
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part18.paid2198
  · exact Panel209LightWAt1904t2302Part18.paid2200
  · exact Panel209LightWAt1904t2302Part18.paid2202
  · exact Panel209LightWAt1904t2302Part18.paid2204
  · exact Panel209LightWAt1904t2302Part18.paid2206
  · exact Panel209LightWAt1904t2302Part19.paid2208
  · exact Panel209LightWAt1904t2302Part19.paid2210
  · exact Panel209LightWAt1904t2302Part19.paid2212
  · exact Panel209LightWAt1904t2302Part19.paid2214
  · exact Panel209LightWAt1904t2302Part19.paid2216
  · exact Panel209LightWAt1904t2302Part19.paid2218
  · exact Panel209LightWAt1904t2302Part19.paid2220
  · exact Panel209LightWAt1904t2302Part19.paid2222
  · exact Panel209LightWAt1904t2302Part20.paid2224
  · exact Panel209LightWAt1904t2302Part20.paid2226
  · exact Panel209LightWAt1904t2302Part20.paid2228
  · exact Panel209LightWAt1904t2302Part20.paid2230
  · exact Panel209LightWAt1904t2302Part20.paid2232
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part20.paid2234
  · exact Panel209LightWAt1904t2302Part20.paid2236
  · exact Panel209LightWAt1904t2302Part20.paid2238
  · exact Panel209LightWAt1904t2302Part21.paid2240
  · exact Panel209LightWAt1904t2302Part21.paid2242
  · exact Panel209LightWAt1904t2302Part21.paid2244
  · exact Panel209LightWAt1904t2302Part21.paid2246
  · exact Panel209LightWAt1904t2302Part21.paid2248
  · exact Panel209LightWAt1904t2302Part21.paid2250
  · exact Panel209LightWAt1904t2302Part21.paid2252
  · exact Panel209LightWAt1904t2302Part21.paid2254
  · exact Panel209LightWAt1904t2302Part22.paid2256
  · exact Panel209LightWAt1904t2302Part22.paid2258
  · exact Panel209LightWAt1904t2302Part22.paid2260
  · exact Panel209LightWAt1904t2302Part22.paid2262
  · exact Panel209LightWAt1904t2302Part22.paid2264
  · exact Panel209LightWAt1904t2302Part22.paid2266
  · exact Panel209LightWAt1904t2302Part22.paid2268
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 611) :
    PrimeHeightJob Panel209.row Panel209.job (Panel209.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Panel209LightWAt1904t2302Part22.paid2270
  · exact Panel209LightWAt1904t2302Part23.paid2272
  · exact Panel209LightWAt1904t2302Part23.paid2274
  · exact Panel209LightWAt1904t2302Part23.paid2276
  · exact Panel209LightWAt1904t2302Part23.paid2278
  · exact Panel209LightWAt1904t2302Part23.paid2280
  · exact Panel209LightWAt1904t2302Part23.paid2282
  · exact Panel209LightWAt1904t2302Part23.paid2284
  · exact Panel209LightWAt1904t2302Part23.paid2286
  · exact Panel209LightWAt1904t2302Part24.paid2288
  · exact Panel209LightWAt1904t2302Part24.paid2290
  · exact Panel209LightWAt1904t2302Part24.paid2292
  · exact Panel209LightWAt1904t2302Part24.paid2294
  · exact Panel209LightWAt1904t2302Part24.paid2296
  · exact Panel209LightWAt1904t2302Part24.paid2298
  · exact Panel209LightWAt1904t2302Part24.paid2300
  · exact Panel209LightWAt1904t2302Part24.paid2302
end ClosedCusp.Panel209Funding
end

-- SmoothPrices.MiddleAux.R209.Complete
section
namespace ClosedCusp.Panel209Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Panel209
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
  Panel209.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding25.credit pe) (by decide +kernel) NativeFunding25.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (210:ℚ) at ht
  have e : 210=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Panel209Funding
namespace ClosedCusp.Panel209Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 209 210 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Panel209Funding
end
