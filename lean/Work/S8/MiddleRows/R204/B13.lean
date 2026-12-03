import S8.MiddleRows.Wheel1327
import S8.MiddleRows.R204.B00
import S8.MiddleRows.R204.B09
import S8.MiddleRows.R204.B10
import S8.MiddleRows.R204.B11
import S8.MiddleRows.R204.B12
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R204.Wheel01
section
section
namespace ClosedCusp.Aux204LightWAt1892t2302Part6
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At204To205Span6 Aux204WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 1988
def C1988 : List (ℕ×ℕ) := [(263744,31732),(266137,31904),(267891,32194),(270692,32406),(272754,32745),(275644,32994),(279193,33344),(283210,33773),(287604,34259),(292378,34791),(297400,35368),(298389,35602)]
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1322434359749000000 290370000000 766766380000000
theorem paid1988 : PrimeHeightJob row job step1988 := by
  have caps : p1327.wheel.CapTable C1988 := SumWheel293.capDivisor _ (by decide +kernel) C1988 [(125,408),(77,409),(125,409),(75,410),(131,410),(108,411),(63,412),(29,413),(14,414),(40,415),(67,416),(113,416)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1990
def C1990 : List (ℕ×ℕ) := [(246585,29750),(249106,29959),(250579,30265),(253320,30444),(255309,30777),(258151,31019),(261534,31364),(265416,31775),(268236,32247),(271524,32590),(275619,32989),(278441,33232)]
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1319811772877000000 289703000000 766178899000000
theorem paid1990 : PrimeHeightJob row job step1990 := by
  have caps : p1327.wheel.CapTable C1990 := SumWheel293.capDivisor _ (by decide +kernel) C1990 [(112,404),(21,405),(112,405),(39,406),(119,406),(91,407),(43,408),(9,409),(132,409),(112,410),(107,411),(412,624)] (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1992
private def C1992p0q : List (ℕ×ℕ) := [(75,27795),(141,27827),(110,27888),(166,27940),(155,28010),(165,28087),(206,28161),(202,28244),(192,28348),(232,28447),(32,28544),(86,28557),(107,28599),(10,28640),(101,28646),(0,28694)]
private def C1992p0 := absTableU 4 57257 C1992p0q
private theorem C1992p0Bound : p1327.wheel.CapTable C1992p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 57257 C1992p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1992p1q : List (ℕ×ℕ) := [(59,28752),(54,28773),(139,28806),(128,28864),(21,28914),(171,28927),(138,29011),(61,29070),(213,29095),(80,29192),(131,29233),(219,29296),(8,29399),(229,29405),(182,29506),(0,29583)]
private def C1992p1 := absTableU 4 59379 C1992p1q
private theorem C1992p1Bound : p1327.wheel.CapTable C1992p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 59379 C1992p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1992p2q : List (ℕ×ℕ) := [(297,29622),(49,29757),(260,29782),(208,29902),(102,29999),(347,30054),(31,30204),(354,30220),(178,30373),(230,30449),(389,30550),(488,30735),(447,30943),(239,31154),(0,31266)]
private def C1992p2 := absTableU 4 61324 C1992p2q
private theorem C1992p2Bound : p1327.wheel.CapTable C1992p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 61324 C1992p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C1992 : List (ℕ×ℕ) := (C1992p0++(C1992p1++C1992p2))
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1309455736093000000 289038000000 765592319000000
theorem paid1992 : PrimeHeightJob row job step1992 := by
  have caps : p1327.wheel.CapTable C1992 := (PhysicalCap.append C1992p0Bound (PhysicalCap.append C1992p1Bound C1992p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step1992 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1994
private def C1994p0q : List (ℕ×ℕ) := [(73,26049),(108,26084),(141,26136),(119,26196),(155,26249),(161,26324),(195,26401),(191,26479),(211,26572),(221,26669),(8,26773),(93,26779),(102,26819),(120,26865),(109,26916),(0,26971)]
private def C1994p0 := absTableU 4 53412 C1994p0q
private theorem C1994p0Bound : p1327.wheel.CapTable C1994p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 53412 C1994p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1994p1q : List (ℕ×ℕ) := [(116,26982),(134,27030),(162,27093),(142,27161),(23,27227),(182,27237),(118,27323),(65,27377),(194,27409),(87,27501),(104,27534),(219,27584),(42,27687),(208,27708),(212,27799),(0,27888)]
private def C1994p1 := absTableU 4 55452 C1994p1q
private theorem C1994p1Bound : p1327.wheel.CapTable C1994p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 55452 C1994p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1994p2q : List (ℕ×ℕ) := [(299,27915),(66,28052),(221,28087),(237,28185),(108,28296),(349,28344),(31,28507),(363,28524),(355,28682),(456,28840),(354,29046),(222,29202),(0,29310)]
private def C1994p2 := absTableU 4 57542 C1994p2q
private theorem C1994p2Bound : p1327.wheel.CapTable C1994p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 57542 C1994p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C1994 : List (ℕ×ℕ) := (C1994p0++(C1994p1++C1994p2))
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1307354873716000000 288375000000 765006636000000
theorem paid1994 : PrimeHeightJob row job step1994 := by
  have caps : p1327.wheel.CapTable C1994 := (PhysicalCap.append C1994p0Bound (PhysicalCap.append C1994p1Bound C1994p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step1994 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1996
private def C1996p0q : List (ℕ×ℕ) := [(49,24429),(59,24461),(104,24485),(117,24532),(131,24587),(151,24642),(157,24711),(176,24786),(176,24864),(206,24947),(160,25035),(47,25113),(47,25138),(100,25155),(87,25204),(0,25242)]
private def C1996p0 := absTableU 4 49857 C1996p0q
private theorem C1996p0Bound : p1327.wheel.CapTable C1996p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 49857 C1996p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1996p1q : List (ℕ×ℕ) := [(139,25287),(24,25347),(110,25357),(157,25413),(15,25481),(155,25488),(133,25559),(28,25629),(200,25644),(94,25722),(114,25766),(240,25821),(8,25924),(225,25929),(146,26042),(0,26110)]
private def C1996p1 := absTableU 4 51741 C1996p1q
private theorem C1996p1Bound : p1327.wheel.CapTable C1996p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 51741 C1996p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1996p2q : List (ℕ×ℕ) := [(277,26157),(22,26277),(271,26288),(169,26414),(141,26489),(300,26556),(364,26698),(138,26859),(251,26920),(359,27038),(411,27200),(206,27385),(0,27483)]
private def C1996p2 := absTableU 4 53642 C1996p2q
private theorem C1996p2Bound : p1327.wheel.CapTable C1996p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 53642 C1996p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C1996 : List (ℕ×ℕ) := (C1996p0++(C1996p1++C1996p2))
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1304960096354000000 287714000000 764421848000000
theorem paid1996 : PrimeHeightJob row job step1996 := by
  have caps : p1327.wheel.CapTable C1996 := (PhysicalCap.append C1996p0Bound (PhysicalCap.append C1996p1Bound C1996p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step1996 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 1998
private def C1998p0q : List (ℕ×ℕ) := [(106,22917),(110,22966),(150,23019),(148,23092),(197,23155),(206,23240),(216,23334),(214,23440),(18,23546),(112,23553),(96,23607),(29,23649),(130,23663),(89,23725),(45,23769),(0,23791)]
private def C1998p0 := absTableU 4 46579 C1998p0q
private theorem C1998p0Bound : p1327.wheel.CapTable C1998p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 46579 C1998p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1998p1q : List (ℕ×ℕ) := [(66,23858),(70,23893),(149,23924),(53,23990),(121,24016),(174,24066),(193,24152),(137,24238),(75,24297),(229,24334),(26,24438),(219,24456),(164,24552),(113,24625),(295,24674),(0,24811)]
private def C1998p1 := absTableU 4 48595 C1998p1q
private theorem C1998p1Bound : p1327.wheel.CapTable C1998p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 48595 C1998p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C1998p2q : List (ℕ×ℕ) := [(95,24947),(238,24989),(218,25098),(99,25201),(377,25244),(379,25415),(383,25585),(0,25758)]
private def C1998p2 := absTableU 4 50986 C1998p2q
private theorem C1998p2Bound : p1327.wheel.CapTable C1998p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 50986 C1998p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C1998 : List (ℕ×ℕ) := (C1998p0++(C1998p1++C1998p2))
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1302954587604000000 287055000000 763837953000000
theorem paid1998 : PrimeHeightJob row job step1998 := by
  have caps : p1327.wheel.CapTable C1998 := (PhysicalCap.append C1998p0Bound (PhysicalCap.append C1998p1Bound C1998p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step1998 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2000
private def C2000p0q : List (ℕ×ℕ) := [(62,21486),(92,21513),(118,21556),(79,21611),(127,21654),(134,21704),(150,21772),(131,21840),(170,21912),(182,21979),(44,22061),(76,22081),(63,22121),(29,22146),(91,22161),(0,22208)]
private def C2000p0 := absTableU 4 43440 C2000p0q
private theorem C2000p0Bound : p1327.wheel.CapTable C2000p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 43440 C2000p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2000p1q : List (ℕ×ℕ) := [(14,22248),(114,22254),(108,22308),(19,22357),(140,22366),(93,22430),(62,22473),(176,22499),(54,22577),(123,22600),(176,22664),(13,22742),(206,22753),(91,22848),(140,22891),(0,22949)]
private def C2000p1 := absTableU 4 45101 C2000p1q
private theorem C2000p1Bound : p1327.wheel.CapTable C2000p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 45101 C2000p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2000p2q : List (ℕ×ℕ) := [(40,23040),(277,23065),(38,23185),(274,23203),(142,23322),(161,23394),(272,23476),(311,23602),(341,23744),(363,23915),(177,24071),(0,24160)]
private def C2000p2 := absTableU 4 46846 C2000p2q
private theorem C2000p2Bound : p1327.wheel.CapTable C2000p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 46846 C2000p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2000 : List (ℕ×ℕ) := (C2000p0++(C2000p1++C2000p2))
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1300160387072000000 286398000000 763254950000000
theorem paid2000 : PrimeHeightJob row job step2000 := by
  have caps : p1327.wheel.CapTable C2000 := (PhysicalCap.append C2000p0Bound (PhysicalCap.append C2000p1Bound C2000p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2000 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2002
private def C2002p0q : List (ℕ×ℕ) := [(59,20147),(75,20181),(75,20213),(92,20247),(136,20287),(150,20349),(127,20420),(169,20482),(189,20554),(110,20644),(89,20694),(79,20739),(106,20777),(23,20828),(85,20837),(0,20876)]
private def C2002p0 := absTableU 4 40569 C2002p0q
private theorem C2002p0Bound : p1327.wheel.CapTable C2002p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 40569 C2002p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2002p1q : List (ℕ×ℕ) := [(19,20934),(99,20940),(114,20988),(12,21046),(133,21052),(121,21106),(23,21164),(140,21177),(98,21250),(58,21292),(163,21316),(48,21396),(122,21420),(171,21478),(25,21555),(0,21566)]
private def C2002p1 := absTableU 4 42259 C2002p1q
private theorem C2002p1Bound : p1327.wheel.CapTable C2002p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 42259 C2002p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2002p2q : List (ℕ×ℕ) := [(155,21642),(43,21707),(240,21730),(54,21843),(180,21867),(203,21955),(62,22041),(282,22074),(301,22207),(327,22341),(329,22488),(0,22637)]
private def C2002p2 := absTableU 4 43774 C2002p2q
private theorem C2002p2Bound : p1327.wheel.CapTable C2002p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 43774 C2002p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2002 : List (ℕ×ℕ) := (C2002p0++(C2002p1++C2002p2))
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1297408978538000000 285743000000 762672836000000
theorem paid2002 : PrimeHeightJob row job step2002 := by
  have caps : p1327.wheel.CapTable C2002 := (PhysicalCap.append C2002p0Bound (PhysicalCap.append C2002p1Bound C2002p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2002 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux204LightWAt1892t2302Part6
end
section
namespace ClosedCusp.Aux204LightWAt1892t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At204To205Span6 Aux204WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2004
private def C2004p0q : List (ℕ×ℕ) := [(51,18896),(67,18925),(70,18958),(71,18999),(110,19031),(120,19073),(110,19127),(143,19181),(150,19246),(160,19317),(33,19394),(62,19410),(69,19444),(78,19474),(87,19508),(0,19549)]
private def C2004p0 := absTableU 4 37863 C2004p0q
private theorem C2004p0Bound : p1327.wheel.CapTable C2004p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 37863 C2004p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2004p1q : List (ℕ×ℕ) := [(78,19558),(105,19592),(16,19641),(84,19650),(119,19691),(2,19745),(131,19748),(119,19805),(12,19855),(152,19864),(96,19936),(70,19981),(181,20012),(13,20096),(183,20107),(0,20188)]
private def C2004p1 := absTableU 4 39275 C2004p1q
private theorem C2004p1Bound : p1327.wheel.CapTable C2004p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 39275 C2004p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2004p2q : List (ℕ×ℕ) := [(65,20243),(248,20275),(12,20383),(206,20390),(172,20488),(99,20564),(293,20616),(299,20753),(311,20896),(244,21043),(152,21152),(0,21228)]
private def C2004p2 := absTableU 4 40776 C2004p2q
private theorem C2004p2Bound : p1327.wheel.CapTable C2004p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 40776 C2004p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2004 : List (ℕ×ℕ) := (C2004p0++(C2004p1++C2004p2))
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1294979017422000000 285090000000 762091610000000
theorem paid2004 : PrimeHeightJob row job step2004 := by
  have caps : p1327.wheel.CapTable C2004 := (PhysicalCap.append C2004p0Bound (PhysicalCap.append C2004p1Bound C2004p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2004 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2006
private def C2006p0q : List (ℕ×ℕ) := [(47,17719),(92,17737),(103,17777),(95,17820),(126,17869),(129,17924),(129,17989),(140,18054),(155,18117),(35,18187),(96,18197),(43,18242),(51,18269),(100,18291),(30,18339),(0,18358)]
private def C2006p0 := absTableU 4 35326 C2006p0q
private theorem C2006p0Bound : p1327.wheel.CapTable C2006p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 35326 C2006p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2006p1q : List (ℕ×ℕ) := [(88,18384),(31,18436),(90,18451),(110,18485),(143,18548),(89,18603),(53,18650),(170,18671),(18,18748),(131,18764),(120,18829),(47,18888),(156,18909),(40,18992),(126,19014),(0,19062)]
private def C2006p1 := absTableU 4 36784 C2006p1q
private theorem C2006p1Bound : p1327.wheel.CapTable C2006p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 36784 C2006p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2006p2q : List (ℕ×ℕ) := [(29,19140),(230,19158),(49,19259),(160,19283),(177,19366),(15,19449),(262,19457),(280,19577),(289,19704),(134,19826),(0,19892)]
private def C2006p2 := absTableU 4 38386 C2006p2q
private theorem C2006p2Bound : p1327.wheel.CapTable C2006p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 38386 C2006p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2006 : List (ℕ×ℕ) := (C2006p0++(C2006p1++C2006p2))
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1292214626393000000 284439000000 761511268000000
theorem paid2006 : PrimeHeightJob row job step2006 := by
  have caps : p1327.wheel.CapTable C2006 := (PhysicalCap.append C2006p0Bound (PhysicalCap.append C2006p1Bound C2006p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2006 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2008
private def C2008p0q : List (ℕ×ℕ) := [(61,16620),(87,16653),(53,16698),(86,16727),(103,16764),(115,16816),(93,16864),(124,16920),(143,16975),(56,17038),(62,17067),(33,17094),(22,17109),(60,17123),(80,17153),(0,17189)]
private def C2008p0 := absTableU 4 33007 C2008p0q
private theorem C2008p0Bound : p1327.wheel.CapTable C2008p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 33007 C2008p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2008p1q : List (ℕ×ℕ) := [(91,17227),(113,17268),(87,17318),(25,17360),(113,17374),(72,17430),(44,17461),(154,17486),(28,17549),(124,17564),(121,17626),(28,17686),(186,17705),(58,17782),(148,17808),(0,17876)]
private def C2008p1 := absTableU 4 34284 C2008p1q
private theorem C2008p1Bound : p1327.wheel.CapTable C2008p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 34284 C2008p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2008p2q : List (ℕ×ℕ) := [(69,17941),(200,17979),(40,18081),(158,18095),(131,18162),(129,18223),(255,18287),(260,18410),(263,18534),(0,18655)]
private def C2008p2 := absTableU 4 35832 C2008p2q
private theorem C2008p2Bound : p1327.wheel.CapTable C2008p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 35832 C2008p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2008 : List (ℕ×ℕ) := (C2008p0++(C2008p1++C2008p2))
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1289760566535000000 283790000000 760931810000000
theorem paid2008 : PrimeHeightJob row job step2008 := by
  have caps : p1327.wheel.CapTable C2008 := (PhysicalCap.append C2008p0Bound (PhysicalCap.append C2008p1Bound C2008p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2008 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2010
private def C2010p0q : List (ℕ×ℕ) := [(50,15594),(55,15620),(90,15646),(91,15690),(97,15736),(112,15782),(102,15833),(109,15884),(134,15936),(21,15997),(55,16013),(62,16037),(59,16064),(61,16098),(18,16126),(0,16135)]
private def C2010p0 := absTableU 4 30801 C2010p0q
private theorem C2010p0Bound : p1327.wheel.CapTable C2010p0 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 30801 C2010p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2010p1q : List (ℕ×ℕ) := [(84,16161),(31,16195),(73,16209),(94,16242),(20,16289),(92,16298),(103,16343),(18,16391),(136,16401),(66,16463),(75,16494),(157,16529),(15,16601),(154,16607),(104,16683),(0,16733)]
private def C2010p1 := absTableU 4 31988 C2010p1q
private theorem C2010p1Bound : p1327.wheel.CapTable C2010p1 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 31988 C2010p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
private def C2010p2q : List (ℕ×ℕ) := [(192,16770),(190,16856),(78,16958),(152,16990),(133,17060),(97,17124),(246,17173),(200,17278),(243,17375),(0,17493)]
private def C2010p2 := absTableU 4 33309 C2010p2q
private theorem C2010p2Bound : p1327.wheel.CapTable C2010p2 := QuotientTable.certify_fast p1327 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1327 33309 C2010p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1327 (by decide +kernel)
def C2010 : List (ℕ×ℕ) := (C2010p0++(C2010p1++C2010p2))
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1287660964880000000 283143000000 760353233000000
theorem paid2010 : PrimeHeightJob row job step2010 := by
  have caps : p1327.wheel.CapTable C2010 := (PhysicalCap.append C2010p0Bound (PhysicalCap.append C2010p1Bound C2010p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2010 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2012
private def C2012p0q : List (ℕ×ℕ) := [(109,14560),(124,14582),(181,14610),(196,14652),(216,14702),(211,14750),(225,14806),(283,14858),(111,14918),(133,14947),(21,14981),(130,14987),(147,15016),(14,15054),(166,15057),(0,15091)]
private def C2012p0 := absTableU 2 57493 C2012p0q
private theorem C2012p0Bound : p1327.wheel.CapTable C2012p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 57493 C2012p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2012p1q : List (ℕ×ℕ) := [(185,15132),(164,15172),(39,15211),(230,15223),(108,15275),(116,15302),(230,15333),(60,15390),(202,15398),(201,15449),(65,15498),(284,15516),(112,15579),(213,15605),(287,15655),(0,15722)]
private def C2012p1 := absTableU 2 59922 C2012p1q
private theorem C2012p1Bound : p1327.wheel.CapTable C2012p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 59922 C2012p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2012p2q : List (ℕ×ℕ) := [(395,15737),(44,15825),(387,15842),(173,15927),(232,15974),(396,16037),(449,16125),(452,16228),(0,16335)]
private def C2012p2 := absTableU 2 62502 C2012p2q
private theorem C2012p2Bound : p1327.wheel.CapTable C2012p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 62502 C2012p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2012 : List (ℕ×ℕ) := (C2012p0++(C2012p1++C2012p2))
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1279204593687000000 282497000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1327.wheel.CapTable C2012 := (PhysicalCap.append C2012p0Bound (PhysicalCap.append C2012p1Bound C2012p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
private def C2014p0q : List (ℕ×ℕ) := [(175,13656),(168,13699),(180,13743),(165,13786),(195,13831),(185,13875),(212,13925),(182,13971),(62,14017),(46,14027),(129,14037),(91,14067),(48,14088),(167,14099),(73,14136),(0,14153)]
private def C2014p0 := absTableU 2 53701 C2014p0q
private theorem C2014p0Bound : p1327.wheel.CapTable C2014p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 53701 C2014p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2014p1q : List (ℕ×ℕ) := [(191,14178),(4,14227),(200,14229),(134,14275),(78,14312),(227,14328),(55,14383),(189,14396),(237,14439),(22,14491),(284,14502),(128,14569),(144,14597),(321,14632),(8,14708),(0,14712)]
private def C2014p1 := absTableU 2 55909 C2014p1q
private theorem C2014p1Bound : p1327.wheel.CapTable C2014p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 55909 C2014p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2014p2q : List (ℕ×ℕ) := [(167,14791),(215,14828),(295,14875),(95,14940),(434,14965),(453,15064),(358,15174),(210,15263),(0,15314)]
private def C2014p2 := absTableU 2 58456 C2014p2q
private theorem C2014p2Bound : p1327.wheel.CapTable C2014p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 58456 C2014p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2014 : List (ℕ×ℕ) := (C2014p0++(C2014p1++C2014p2))
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1276539891438000000 281854000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1327.wheel.CapTable C2014 := (PhysicalCap.append C2014p0Bound (PhysicalCap.append C2014p1Bound C2014p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2014 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2016
private def C2016p0q : List (ℕ×ℕ) := [(107,12806),(164,12832),(169,12867),(202,12908),(202,12957),(226,13009),(239,13056),(99,13118),(114,13141),(43,13171),(87,13180),(132,13202),(38,13239),(105,13246),(152,13271),(0,13309)]
private def C2016p0 := absTableU 2 50125 C2016p0q
private theorem C2016p0Bound : p1327.wheel.CapTable C2016p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 50125 C2016p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2016p1q : List (ℕ×ℕ) := [(139,13346),(60,13382),(197,13396),(83,13447),(170,13464),(202,13497),(62,13549),(275,13561),(71,13627),(198,13647),(178,13696),(104,13744),(283,13766),(7,13842),(295,13846),(0,13910)]
private def C2016p1 := absTableU 2 52402 C2016p1q
private theorem C2016p1Bound : p1327.wheel.CapTable C2016p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 52402 C2016p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2016p2q : List (ℕ×ℕ) := [(168,13952),(296,13992),(80,14055),(436,14076),(362,14171),(385,14263),(0,14356)]
private def C2016p2 := absTableU 2 54900 C2016p2q
private theorem C2016p2Bound : p1327.wheel.CapTable C2016p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 54900 C2016p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2016 : List (ℕ×ℕ) := (C2016p0++(C2016p1++C2016p2))
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1273530417630000000 281213000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1327.wheel.CapTable C2016 := (PhysicalCap.append C2016p0Bound (PhysicalCap.append C2016p1Bound C2016p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
private def C2018p0q : List (ℕ×ℕ) := [(113,12019),(143,12039),(151,12080),(172,12115),(190,12152),(203,12201),(234,12247),(89,12303),(133,12327),(30,12355),(77,12362),(127,12381),(37,12419),(104,12425),(134,12452),(0,12485)]
private def C2018p0 := absTableU 2 46773 C2018p0q
private theorem C2018p0Bound : p1327.wheel.CapTable C2018p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 46773 C2018p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2018p1q : List (ℕ×ℕ) := [(130,12492),(165,12521),(14,12559),(197,12564),(143,12607),(80,12637),(263,12659),(27,12717),(243,12728),(172,12785),(148,12821),(305,12856),(52,12925),(381,12939),(80,13030),(0,13049)]
private def C2018p1 := absTableU 2 48751 C2018p1q
private theorem C2018p1Bound : p1327.wheel.CapTable C2018p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 48751 C2018p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2018p2q : List (ℕ×ℕ) := [(170,13129),(232,13175),(399,13234),(486,13327),(53,13444),(0,13461)]
private def C2018p2 := absTableU 2 51502 C2018p2q
private theorem C2018p2Bound : p1327.wheel.CapTable C2018p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 51502 C2018p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2018 : List (ℕ×ℕ) := (C2018p0++(C2018p1++C2018p2))
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1271588964085000000 280574000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1327.wheel.CapTable C2018 := (PhysicalCap.append C2018p0Bound (PhysicalCap.append C2018p1Bound C2018p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2018 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux204LightWAt1892t2302Part7
end
section
namespace ClosedCusp.Aux204LightWAt1892t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At204To205Span6 Aux204WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(95,11267),(152,11284),(127,11319),(141,11356),(154,11393),(152,11428),(182,11469),(203,11509),(18,11553),(91,11560),(108,11585),(109,11608),(135,11636),(137,11666),(113,11698),(0,11728)]
private def C2020p0 := absTableU 2 43651 C2020p0q
private theorem C2020p0Bound : p1327.wheel.CapTable C2020p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 43651 C2020p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(164,11737),(97,11774),(78,11795),(206,11818),(14,11863),(169,11867),(132,11914),(56,11948),(212,11965),(62,12014),(165,12027),(196,12068),(48,12114),(278,12127),(51,12190),(0,12206)]
private def C2020p1 := absTableU 2 45618 C2020p1q
private theorem C2020p1Bound : p1327.wheel.CapTable C2020p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 45618 C2020p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2020p2q : List (ℕ×ℕ) := [(222,12253),(88,12305),(303,12327),(294,12401),(372,12475),(266,12559),(0,12618)]
private def C2020p2 := absTableU 2 47764 C2020p2q
private theorem C2020p2Bound : p1327.wheel.CapTable C2020p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 47764 C2020p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := (C2020p0++(C2020p1++C2020p2))
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1268094323187000000 279936000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1327.wheel.CapTable C2020 := (PhysicalCap.append C2020p0Bound (PhysicalCap.append C2020p1Bound C2020p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(135,10569),(136,10601),(147,10634),(95,10673),(166,10699),(170,10736),(171,10777),(97,10823),(87,10842),(8,10866),(82,10869),(91,10889),(20,10913),(94,10919),(104,10938),(0,10967)]
private def C2022p0 := absTableU 2 40773 C2022p0q
private theorem C2022p0Bound : p1327.wheel.CapTable C2022p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 40773 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(130,10969),(119,10996),(19,11025),(142,11032),(99,11069),(55,11092),(182,11105),(50,11147),(142,11159),(176,11194),(30,11235),(223,11243),(112,11298),(129,11318),(227,11356),(0,11412)]
private def C2022p1 := absTableU 2 42406 C2022p1q
private theorem C2022p1Bound : p1327.wheel.CapTable C2022p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 42406 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2022p2q : List (ℕ×ℕ) := [(109,11476),(203,11505),(185,11549),(65,11595),(306,11610),(384,11682),(234,11774),(0,11830)]
private def C2022p2 := absTableU 2 44525 C2022p2q
private theorem C2022p2Bound : p1327.wheel.CapTable C2022p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 44525 C2022p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := (C2022p0++(C2022p1++C2022p2))
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1265304081008000000 279301000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1327.wheel.CapTable C2022 := (PhysicalCap.append C2022p0Bound (PhysicalCap.append C2022p1Bound C2022p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(63,9911),(72,9927),(114,9944),(110,9972),(112,10003),(146,10032),(166,10062),(172,10100),(86,10138),(98,10158),(14,10187),(73,10189),(127,10209),(5,10235),(103,10237),(0,10269)]
private def C2024p0 := absTableU 2 38040 C2024p0q
private theorem C2024p0Bound : p1327.wheel.CapTable C2024p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 38040 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(4,10296),(122,10298),(104,10334),(33,10360),(155,10368),(86,10403),(101,10421),(182,10445),(211,10492),(105,10540),(123,10568),(205,10596),(18,10651),(250,10656),(76,10716),(0,10734)]
private def C2024p1 := absTableU 2 39658 C2024p1q
private theorem C2024p1Bound : p1327.wheel.CapTable C2024p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 39658 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2024p2q : List (ℕ×ℕ) := [(200,10780),(60,10828),(248,10845),(275,10911),(320,10974),(190,11051),(0,11097)]
private def C2024p2 := absTableU 2 41643 C2024p2q
private theorem C2024p2Bound : p1327.wheel.CapTable C2024p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 41643 C2024p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := (C2024p0++(C2024p1++C2024p2))
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1262207753992000000 278667000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1327.wheel.CapTable C2024 := (PhysicalCap.append C2024p0Bound (PhysicalCap.append C2024p1Bound C2024p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(118,9297),(100,9326),(124,9353),(119,9383),(112,9417),(152,9443),(151,9477),(65,9517),(69,9532),(22,9550),(40,9558),(84,9569),(57,9586),(34,9600),(99,9608),(0,9634)]
private def C2026p0 := absTableU 2 35525 C2026p0q
private theorem C2026p0Bound : p1327.wheel.CapTable C2026p0 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 35525 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(59,9647),(124,9660),(16,9689),(111,9695),(143,9720),(24,9749),(136,9755),(96,9790),(73,9817),(192,9834),(198,9881),(102,9931),(104,9956),(179,9982),(38,10030),(0,10038)]
private def C2026p1 := absTableU 2 36940 C2026p1q
private theorem C2026p1Bound : p1327.wheel.CapTable C2026p1 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 36940 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
private def C2026p2q : List (ℕ×ℕ) := [(62,10096),(208,10108),(183,10158),(131,10207),(263,10235),(284,10301),(115,10374),(0,10402)]
private def C2026p2 := absTableU 2 38818 C2026p2q
private theorem C2026p2Bound : p1327.wheel.CapTable C2026p2 := QuotientTable.certify_fast p1327 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1327 38818 C2026p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1327 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := (C2026p0++(C2026p1++C2026p2))
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1259369043230000000 278036000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1327.wheel.CapTable C2026 := (PhysicalCap.append C2026p0Bound (PhysicalCap.append C2026p1Bound C2026p2Bound))
  exact RowWheel.cap_paid (domain:=p1327.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2026 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(100,8726),(124,8755),(113,8781),(111,8814),(133,8849),(146,8881),(114,8911),(44,8946),(19,8958),(81,8966),(61,8981),(24,9000),(96,9005),(53,9027),(52,9041),(0,9052)]
private def C2028p0 := absTableU 2 33203 C2028p0q
private theorem C2028p0Bound : p113.wheel.CapTable C2028p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33203 C2028p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(57,9081),(74,9089),(120,9108),(4,9143),(140,9145),(98,9175),(43,9199),(154,9211),(67,9250),(109,9261),(168,9292),(50,9327),(182,9339),(56,9387),(140,9407),(0,9438)]
private def C2028p1 := absTableU 2 34592 C2028p1q
private theorem C2028p1Bound : p113.wheel.CapTable C2028p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34592 C2028p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2028p2q : List (ℕ×ℕ) := [(53,9482),(256,9496),(25,9562),(196,9570),(293,9617),(296,9688),(0,9752)]
private def C2028p2 := absTableU 2 36267 C2028p2q
private theorem C2028p2Bound : p113.wheel.CapTable C2028p2 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 36267 C2028p2q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := (C2028p0++(C2028p1++C2028p2))
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1257134696285000000 277406000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p113.wheel.CapTable C2028 := (PhysicalCap.append C2028p0Bound (PhysicalCap.append C2028p1Bound C2028p2Bound))
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(132,8183),(99,8211),(154,8246),(144,8281),(137,8323),(126,8356),(39,8388),(54,8396),(92,8409),(5,8436),(82,8439),(123,8459),(124,8483),(67,8517),(47,8537),(0,8549)]
private def C2030p0 := absTableU 2 30998 C2030p0q
private theorem C2030p0Bound : p113.wheel.CapTable C2030p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30998 C2030p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(37,8577),(99,8588),(124,8617),(29,8648),(181,8651),(73,8691),(125,8708),(184,8738),(34,8783),(194,8794),(49,8852),(167,8863),(122,8897),(87,8937),(255,8957),(0,9019)]
private def C2030p1 := absTableU 2 32575 C2030p1q
private theorem C2030p1Bound : p113.wheel.CapTable C2030p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32575 C2030p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2030p2q : List (ℕ×ℕ) := [(269,9085),(0,9152)]
private def C2030p2 := absTableU 2 34623 C2030p2q
private theorem C2030p2Bound : p113.wheel.CapTable C2030p2 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34623 C2030p2q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := (C2030p0++(C2030p1++C2030p2))
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1253787644246000000 276778000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p113.wheel.CapTable C2030 := (PhysicalCap.append C2030p0Bound (PhysicalCap.append C2030p1Bound C2030p2Bound))
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab .leaf .leaf) job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
def qs2032 : List (ℕ×ℕ) := [(54,7674),(31,7690),(29,7697),(24,7705),(34,7710),(2,7720),(24,7721),(26,7725),(40,7732),(9,7738),(0,7742),(13,7743),(30,7747),(22,7758),(22,7763),(10,7765),(16,7766),(22,7770),(3,7781),(5,7783),(5,7784),(13,7785),(5,7789),(15,7790),(28,7795),(4,7799),(11,7801),(15,7803),(6,7806),(11,7808),(1,7812),(33,7813),(4,7824),(8,7825),(0,7826),(32,7827),(13,7834),(18,7835),(12,7840),(6,7842),(2,7845),(0,7847),(59,7848),(1,7858),(0,7859),(1,7861),(16,7862),(11,7864),(9,7868),(7,7870),(7,7873),(13,7876),(7,7879),(1,7880),(29,7881),(2,7887),(7,7888),(0,7891),(7,7892),(11,7894),(3,7897),(16,7899),(0,7902),(1,7903),(12,7904),(11,7905),(13,7909),(9,7913),(1,7916),(5,7917),(9,7918),(13,7921),(2,7925),(0,7926),(19,7927),(3,7928),(28,7929),(3,7933),(3,7935),(3,7936),(6,7937),(4,7938),(14,7939),(6,7943),(25,7945),(1,7947),(6,7948),(2,7952),(5,7954),(15,7955),(5,7960),(3,7963),(21,7965),(3,7967),(3,7968),(2,7970),(3,7971),(8,7973),(16,7975),(6,7979),(0,7981),(1,7982),(12,7983),(1,7986),(9,7987),(9,7989),(11,7993),(2,7995),(16,7996),(7,7999),(2,8000),(1,8002),(7,8003),(3,8006),(7,8007),(2,8011),(5,8013),(17,8014),(4,8016),(9,8017),(2,8019),(1,8020),(9,8021),(1,8023),(11,8024),(5,8026),(0,8028),(28,8029),(0,8033),(4,8034),(5,8036),(2,8037),(0,8038),(17,8039),(4,8042),(2,8043),(0,8044),(1,8045),(5,8046),(5,8048),(0,8049),(7,8050),(2,8052),(6,8053),(31,8056),(12,8059),(13,8061),(14,8064),(3,8065),(1,8067),(9,8069),(1,8071),(0,8074),(1,8075),(59,8076),(6,8087),(2,8090),(10,8091),(7,8097),(12,8099),(1,8104),(7,8105),(1,8107),(2,8108),(9,8109),(4,8110),(0,8113),(5,8114),(4,8115),(5,8116),(17,8119),(15,8121),(1,8124),(0,8125),(17,8126),(8,8130),(4,8133),(10,8135),(3,8136),(0,8137),(2,8138),(1,8140),(5,8141),(3,8142),(8,8144),(4,8146),(10,8148),(7,8150),(13,8151),(34,8152),(7,8158),(6,8160),(1,8161),(2,8162),(16,8163),(4,8168),(32,8170),(6,8177),(0,8179),(1,8180),(32,8181),(12,8182),(7,8184),(10,8187),(7,8188),(2,8190),(1,8192),(33,8194),(7,8198),(6,8201),(12,8203),(1,8206),(5,8208),(43,8209),(11,8218),(6,8222),(10,8226),(17,8228),(0,8232),(9,8233),(1,8236),(19,8237),(1,8245),(48,8246),(3,8256),(16,8257),(4,8262),(2,8264),(3,8265),(5,8265),(9,8268),(13,8271),(9,8272),(40,8275),(2,8285),(10,8287),(3,8289),(18,8290),(1,8296),(9,8297),(1,8301),(11,8302),(20,8305),(23,8310),(0,8315),(12,8316),(14,8320),(7,8324),(17,8327),(7,8332),(8,8333),(14,8336),(29,8338),(0,8343),(34,8343),(2,8352),(2,8354),(36,8356),(24,8365),(11,8372),(13,8374),(11,8376),(28,8380),(37,8387),(9,8398),(0,8398),(1,8399),(2,8400),(3,8401),(65,8405),(16,8419),(1,8422),(28,8425),(16,8435),(14,8438),(13,8441),(29,8445),(21,8455),(20,8459),(59,8463),(1,8475),(21,8477),(62,8481),(7,8494),(12,8497),(69,8502),(35,8518),(37,8526),(67,8538),(89,8559),(16,8579),(0,8581)]
private def wheel2032At0Qs : List (ℕ×ℕ) := [(54,7674),(31,7690),(29,7697),(24,7705),(34,7710),(2,7720),(24,7721),(26,7725),(40,7732),(9,7738),(0,7742),(13,7743),(30,7747),(22,7758),(22,7763),(10,7765)]
private def wheel2032At0Caps := absTableU 2 28896 wheel2032At0Qs
private theorem wheel2032At0 : p109.wheel.CapTable wheel2032At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28896 wheel2032At0Qs (by decide +kernel)
private def wheel2032At16Qs : List (ℕ×ℕ) := [(16,7766),(22,7770),(3,7781),(5,7783),(5,7784),(13,7785),(5,7789),(15,7790),(28,7795),(4,7799),(11,7801),(15,7803),(6,7806),(11,7808),(1,7812),(33,7813)]
private def wheel2032At16Caps := absTableU 2 29282 wheel2032At16Qs
private theorem wheel2032At16 : p109.wheel.CapTable wheel2032At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29282 wheel2032At16Qs (by decide +kernel)
private def wheel2032At32Qs : List (ℕ×ℕ) := [(4,7824),(8,7825),(0,7826),(32,7827),(13,7834),(18,7835),(12,7840),(6,7842),(2,7845),(0,7847),(59,7848),(1,7858),(0,7859),(1,7861),(16,7862),(11,7864)]
private def wheel2032At32Caps := absTableU 2 29491 wheel2032At32Qs
private theorem wheel2032At32 : p109.wheel.CapTable wheel2032At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29491 wheel2032At32Qs (by decide +kernel)
private def wheel2032At48Qs : List (ℕ×ℕ) := [(9,7868),(7,7870),(7,7873),(13,7876),(7,7879),(1,7880),(29,7881),(2,7887),(7,7888),(0,7891),(7,7892),(11,7894),(3,7897),(16,7899),(0,7902),(1,7903)]
private def wheel2032At48Caps := absTableU 2 29690 wheel2032At48Qs
private theorem wheel2032At48 : p109.wheel.CapTable wheel2032At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29690 wheel2032At48Qs (by decide +kernel)
private def wheel2032At64Qs : List (ℕ×ℕ) := [(12,7904),(11,7905),(13,7909),(9,7913),(1,7916),(5,7917),(9,7918),(13,7921),(2,7925),(0,7926),(19,7927),(3,7928),(28,7929),(3,7933),(3,7935),(3,7936)]
private def wheel2032At64Caps := absTableU 2 29826 wheel2032At64Qs
private theorem wheel2032At64 : p109.wheel.CapTable wheel2032At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29826 wheel2032At64Qs (by decide +kernel)
private def wheel2032At80Qs : List (ℕ×ℕ) := [(6,7937),(4,7938),(14,7939),(6,7943),(25,7945),(1,7947),(6,7948),(2,7952),(5,7954),(15,7955),(5,7960),(3,7963),(21,7965),(3,7967),(3,7968),(2,7970)]
private def wheel2032At80Caps := absTableU 2 29976 wheel2032At80Qs
private theorem wheel2032At80 : p109.wheel.CapTable wheel2032At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29976 wheel2032At80Qs (by decide +kernel)
private def wheel2032At96Qs : List (ℕ×ℕ) := [(3,7971),(8,7973),(16,7975),(6,7979),(0,7981),(1,7982),(12,7983),(1,7986),(9,7987),(9,7989),(11,7993),(2,7995),(16,7996),(7,7999),(2,8000),(1,8002)]
private def wheel2032At96Caps := absTableU 2 30113 wheel2032At96Qs
private theorem wheel2032At96 : p109.wheel.CapTable wheel2032At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30113 wheel2032At96Qs (by decide +kernel)
private def wheel2032At112Qs : List (ℕ×ℕ) := [(7,8003),(3,8006),(7,8007),(2,8011),(5,8013),(17,8014),(4,8016),(9,8017),(2,8019),(1,8020),(9,8021),(1,8023),(11,8024),(5,8026),(0,8028),(28,8029)]
private def wheel2032At112Caps := absTableU 2 30233 wheel2032At112Qs
private theorem wheel2032At112 : p109.wheel.CapTable wheel2032At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30233 wheel2032At112Qs (by decide +kernel)
private def wheel2032At128Qs : List (ℕ×ℕ) := [(0,8033),(4,8034),(5,8036),(2,8037),(0,8038),(17,8039),(4,8042),(2,8043),(0,8044),(1,8045),(5,8046),(5,8048),(0,8049),(7,8050),(2,8052),(6,8053)]
private def wheel2032At128Caps := absTableU 2 30360 wheel2032At128Qs
private theorem wheel2032At128 : p109.wheel.CapTable wheel2032At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30360 wheel2032At128Qs (by decide +kernel)
private def wheel2032At144Qs : List (ℕ×ℕ) := [(31,8056),(12,8059),(13,8061),(14,8064),(3,8065),(1,8067),(9,8069),(1,8071),(0,8074),(1,8075),(59,8076),(6,8087),(2,8090),(10,8091),(7,8097),(12,8099)]
private def wheel2032At144Caps := absTableU 2 30436 wheel2032At144Qs
private theorem wheel2032At144 : p109.wheel.CapTable wheel2032At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30436 wheel2032At144Qs (by decide +kernel)
private def wheel2032At160Qs : List (ℕ×ℕ) := [(1,8104),(7,8105),(1,8107),(2,8108),(9,8109),(4,8110),(0,8113),(5,8114),(4,8115),(5,8116),(17,8119),(15,8121),(1,8124),(0,8125),(17,8126),(8,8130)]
private def wheel2032At160Caps := absTableU 2 30633 wheel2032At160Qs
private theorem wheel2032At160 : p109.wheel.CapTable wheel2032At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30633 wheel2032At160Qs (by decide +kernel)
private def wheel2032At176Qs : List (ℕ×ℕ) := [(4,8133),(10,8135),(3,8136),(0,8137),(2,8138),(1,8140),(5,8141),(3,8142),(8,8144),(4,8146),(10,8148),(7,8150),(13,8151),(34,8152),(7,8158),(6,8160)]
private def wheel2032At176Caps := absTableU 2 30745 wheel2032At176Qs
private theorem wheel2032At176 : p109.wheel.CapTable wheel2032At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30745 wheel2032At176Qs (by decide +kernel)
private def wheel2032At192Qs : List (ℕ×ℕ) := [(1,8161),(2,8162),(16,8163),(4,8168),(32,8170),(6,8177),(0,8179),(1,8180),(32,8181),(12,8182),(7,8184),(10,8187),(7,8188),(2,8190),(1,8192),(33,8194)]
private def wheel2032At192Caps := absTableU 2 30878 wheel2032At192Qs
private theorem wheel2032At192 : p109.wheel.CapTable wheel2032At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30878 wheel2032At192Qs (by decide +kernel)
private def wheel2032At208Qs : List (ℕ×ℕ) := [(7,8198),(6,8201),(12,8203),(1,8206),(5,8208),(43,8209),(11,8218),(6,8222),(10,8226),(17,8228),(0,8232),(9,8233),(1,8236),(19,8237),(1,8245),(48,8246)]
private def wheel2032At208Caps := absTableU 2 31060 wheel2032At208Qs
private theorem wheel2032At208 : p109.wheel.CapTable wheel2032At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31060 wheel2032At208Qs (by decide +kernel)
private def wheel2032At224Qs : List (ℕ×ℕ) := [(3,8256),(16,8257),(4,8262),(2,8264),(3,8265),(5,8265),(9,8268),(13,8271),(9,8272),(40,8275),(2,8285),(10,8287),(3,8289),(18,8290),(1,8296),(9,8297)]
private def wheel2032At224Caps := absTableU 2 31272 wheel2032At224Qs
private theorem wheel2032At224 : p109.wheel.CapTable wheel2032At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31272 wheel2032At224Qs (by decide +kernel)
private def wheel2032At240Qs : List (ℕ×ℕ) := [(1,8301),(11,8302),(20,8305),(23,8310),(0,8315),(12,8316),(14,8320),(7,8324),(17,8327),(7,8332),(8,8333),(14,8336),(29,8338),(0,8343),(34,8343),(2,8352)]
private def wheel2032At240Caps := absTableU 2 31435 wheel2032At240Qs
private theorem wheel2032At240 : p109.wheel.CapTable wheel2032At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31435 wheel2032At240Qs (by decide +kernel)
private def wheel2032At256Qs : List (ℕ×ℕ) := [(2,8354),(36,8356),(24,8365),(11,8372),(13,8374),(11,8376),(28,8380),(37,8387),(9,8398),(0,8398),(1,8399),(2,8400),(3,8401),(65,8405),(16,8419),(1,8422)]
private def wheel2032At256Caps := absTableU 2 31650 wheel2032At256Qs
private theorem wheel2032At256 : p109.wheel.CapTable wheel2032At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31650 wheel2032At256Qs (by decide +kernel)
private def wheel2032At272Qs : List (ℕ×ℕ) := [(28,8425),(16,8435),(14,8438),(13,8441),(29,8445),(21,8455),(20,8459),(59,8463),(1,8475),(21,8477),(62,8481),(7,8494),(12,8497),(69,8502),(35,8518),(37,8526)]
private def wheel2032At272Caps := absTableU 2 31925 wheel2032At272Qs
private theorem wheel2032At272 : p109.wheel.CapTable wheel2032At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31925 wheel2032At272Qs (by decide +kernel)
private def wheel2032At288Qs : List (ℕ×ℕ) := [(67,8538),(89,8559),(16,8579),(0,8581)]
private def wheel2032At288Caps := absTableU 2 32385 wheel2032At288Qs
private theorem wheel2032At288 : p109.wheel.CapTable wheel2032At288Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 32385 wheel2032At288Qs (by decide +kernel)
def C2032 : List (ℕ×ℕ) := [wheel2032At0Caps,wheel2032At16Caps,wheel2032At32Caps,wheel2032At48Caps,wheel2032At64Caps,wheel2032At80Caps,wheel2032At96Caps,wheel2032At112Caps,wheel2032At128Caps,wheel2032At144Caps,wheel2032At160Caps,wheel2032At176Caps,wheel2032At192Caps,wheel2032At208Caps,wheel2032At224Caps,wheel2032At240Caps,wheel2032At256Caps,wheel2032At272Caps,wheel2032At288Caps].flatten
private theorem caps2032 : p109.wheel.CapTable C2032 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2032At240 item hit
  · exact wheel2032At256 item hit
  · exact wheel2032At272 item hit
  · exact wheel2032At288 item hit
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1246458664411000000 276153000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p109.wheel.CapTable C2032 := caps2032
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
def qs2034 : List (ℕ×ℕ) := [(44,7202),(53,7212),(3,7224),(36,7225),(11,7237),(13,7241),(13,7244),(29,7248),(12,7253),(23,7254),(23,7259),(1,7265),(18,7266),(27,7273),(6,7277),(7,7279),(33,7281),(6,7287),(14,7291),(13,7294),(2,7296),(26,7298),(19,7303),(12,7309),(8,7311),(7,7314),(1,7318),(4,7319),(15,7320),(16,7324),(6,7330),(25,7331),(8,7336),(3,7338),(6,7340),(19,7341),(7,7349),(0,7352),(16,7353),(0,7359),(13,7360),(25,7362),(6,7364),(0,7365),(22,7366),(3,7368),(22,7370),(6,7374),(11,7375),(8,7376),(11,7380),(2,7384),(8,7386),(1,7387),(9,7388),(2,7391),(11,7392),(7,7394),(23,7399),(11,7403),(0,7407),(12,7408),(10,7409),(26,7410),(1,7416),(1,7418),(1,7419),(11,7420),(1,7425),(16,7426),(1,7430),(20,7431),(3,7434),(0,7435),(11,7436),(26,7439),(8,7441),(9,7443),(13,7445),(4,7447),(12,7449),(8,7452),(3,7453),(14,7455),(5,7458),(10,7461),(9,7463),(3,7466),(3,7467),(17,7468),(0,7471),(13,7472),(3,7476),(1,7478),(6,7479),(20,7483),(14,7484),(16,7488),(0,7493),(1,7494),(12,7495),(22,7496),(12,7499),(0,7502),(0,7503),(2,7504),(0,7505),(1,7507),(8,7508),(2,7510),(38,7511),(3,7521),(11,7522),(1,7524),(5,7525),(8,7527),(13,7530),(9,7534),(2,7536),(5,7537),(3,7538),(11,7540),(8,7542),(8,7545),(10,7546),(3,7548),(2,7549),(5,7550),(8,7551),(4,7552),(5,7554),(19,7556),(6,7560),(2,7562),(16,7563),(9,7569),(2,7571),(4,7572),(10,7573),(1,7576),(16,7577),(1,7581),(1,7582),(10,7584),(3,7586),(3,7588),(23,7590),(2,7594),(4,7595),(6,7598),(4,7602),(11,7603),(2,7605),(12,7606),(17,7608),(16,7612),(2,7616),(11,7617),(11,7618),(0,7619),(4,7621),(12,7622),(1,7626),(9,7627),(8,7630),(4,7633),(4,7635),(4,7637),(5,7640),(3,7643),(27,7644),(20,7648),(11,7653),(2,7655),(3,7656),(3,7658),(1,7659),(6,7660),(1,7662),(56,7663),(7,7671),(6,7673),(2,7675),(13,7676),(2,7679),(2,7680),(8,7682),(27,7684),(4,7692),(0,7694),(9,7695),(27,7696),(8,7701),(8,7705),(3,7707),(11,7708),(18,7710),(7,7715),(1,7718),(5,7719),(36,7720),(2,7726),(2,7727),(4,7729),(2,7730),(5,7730),(2,7733),(32,7734),(6,7737),(2,7739),(13,7741),(8,7746),(11,7749),(4,7752),(31,7755),(19,7763),(15,7764),(14,7768),(8,7770),(3,7773),(0,7777),(0,7777),(49,7778),(39,7792),(3,7800),(19,7801),(20,7804),(1,7810),(5,7811),(2,7813),(3,7815),(11,7816),(27,7823),(1,7826),(23,7827),(26,7833),(5,7836),(28,7838),(7,7845),(34,7849),(19,7854),(2,7857),(29,7859),(8,7867),(14,7869),(8,7874),(24,7877),(47,7884),(13,7897),(38,7900),(17,7908),(26,7913),(0,7921),(13,7921),(81,7925),(44,7940),(13,7946),(38,7954),(14,7966),(3,7967),(79,7968),(46,7993),(50,8003),(98,8017),(0,8040)]
private def wheel2034At0Qs : List (ℕ×ℕ) := [(44,7202),(53,7212),(3,7224),(36,7225),(11,7237),(13,7241),(13,7244),(29,7248),(12,7253),(23,7254),(23,7259),(1,7265),(18,7266),(27,7273),(6,7277),(7,7279)]
private def wheel2034At0Caps := absTableU 2 26958 wheel2034At0Qs
private theorem wheel2034At0 : p109.wheel.CapTable wheel2034At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26958 wheel2034At0Qs (by decide +kernel)
private def wheel2034At16Qs : List (ℕ×ℕ) := [(33,7281),(6,7287),(14,7291),(13,7294),(2,7296),(26,7298),(19,7303),(12,7309),(8,7311),(7,7314),(1,7318),(4,7319),(15,7320),(16,7324),(6,7330),(25,7331)]
private def wheel2034At16Caps := absTableU 2 27293 wheel2034At16Qs
private theorem wheel2034At16 : p109.wheel.CapTable wheel2034At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27293 wheel2034At16Qs (by decide +kernel)
private def wheel2034At32Qs : List (ℕ×ℕ) := [(8,7336),(3,7338),(6,7340),(19,7341),(7,7349),(0,7352),(16,7353),(0,7359),(13,7360),(25,7362),(6,7364),(0,7365),(22,7366),(3,7368),(22,7370),(6,7374)]
private def wheel2034At32Caps := absTableU 2 27516 wheel2034At32Qs
private theorem wheel2034At32 : p109.wheel.CapTable wheel2034At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27516 wheel2034At32Qs (by decide +kernel)
private def wheel2034At48Qs : List (ℕ×ℕ) := [(11,7375),(8,7376),(11,7380),(2,7384),(8,7386),(1,7387),(9,7388),(2,7391),(11,7392),(7,7394),(23,7399),(11,7403),(0,7407),(12,7408),(10,7409),(26,7410)]
private def wheel2034At48Caps := absTableU 2 27688 wheel2034At48Qs
private theorem wheel2034At48 : p109.wheel.CapTable wheel2034At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27688 wheel2034At48Qs (by decide +kernel)
private def wheel2034At64Qs : List (ℕ×ℕ) := [(1,7416),(1,7418),(1,7419),(11,7420),(1,7425),(16,7426),(1,7430),(20,7431),(3,7434),(0,7435),(11,7436),(26,7439),(8,7441),(9,7443),(13,7445),(4,7447)]
private def wheel2034At64Caps := absTableU 2 27856 wheel2034At64Qs
private theorem wheel2034At64 : p109.wheel.CapTable wheel2034At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27856 wheel2034At64Qs (by decide +kernel)
private def wheel2034At80Qs : List (ℕ×ℕ) := [(12,7449),(8,7452),(3,7453),(14,7455),(5,7458),(10,7461),(9,7463),(3,7466),(3,7467),(17,7468),(0,7471),(13,7472),(3,7476),(1,7478),(6,7479),(20,7483)]
private def wheel2034At80Caps := absTableU 2 27998 wheel2034At80Qs
private theorem wheel2034At80 : p109.wheel.CapTable wheel2034At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27998 wheel2034At80Qs (by decide +kernel)
private def wheel2034At96Qs : List (ℕ×ℕ) := [(14,7484),(16,7488),(0,7493),(1,7494),(12,7495),(22,7496),(12,7499),(0,7502),(0,7503),(2,7504),(0,7505),(1,7507),(8,7508),(2,7510),(38,7511),(3,7521)]
private def wheel2034At96Caps := absTableU 2 28141 wheel2034At96Qs
private theorem wheel2034At96 : p109.wheel.CapTable wheel2034At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28141 wheel2034At96Qs (by decide +kernel)
private def wheel2034At112Qs : List (ℕ×ℕ) := [(11,7522),(1,7524),(5,7525),(8,7527),(13,7530),(9,7534),(2,7536),(5,7537),(3,7538),(11,7540),(8,7542),(8,7545),(10,7546),(3,7548),(2,7549),(5,7550)]
private def wheel2034At112Caps := absTableU 2 28288 wheel2034At112Qs
private theorem wheel2034At112 : p109.wheel.CapTable wheel2034At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28288 wheel2034At112Qs (by decide +kernel)
private def wheel2034At128Qs : List (ℕ×ℕ) := [(8,7551),(4,7552),(5,7554),(19,7556),(6,7560),(2,7562),(16,7563),(9,7569),(2,7571),(4,7572),(10,7573),(1,7576),(16,7577),(1,7581),(1,7582),(10,7584)]
private def wheel2034At128Caps := absTableU 2 28408 wheel2034At128Qs
private theorem wheel2034At128 : p109.wheel.CapTable wheel2034At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28408 wheel2034At128Qs (by decide +kernel)
private def wheel2034At144Qs : List (ℕ×ℕ) := [(3,7586),(3,7588),(23,7590),(2,7594),(4,7595),(6,7598),(4,7602),(11,7603),(2,7605),(12,7606),(17,7608),(16,7612),(2,7616),(11,7617),(11,7618),(0,7619)]
private def wheel2034At144Caps := absTableU 2 28538 wheel2034At144Qs
private theorem wheel2034At144 : p109.wheel.CapTable wheel2034At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28538 wheel2034At144Qs (by decide +kernel)
private def wheel2034At160Qs : List (ℕ×ℕ) := [(4,7621),(12,7622),(1,7626),(9,7627),(8,7630),(4,7633),(4,7635),(4,7637),(5,7640),(3,7643),(27,7644),(20,7648),(11,7653),(2,7655),(3,7656),(3,7658)]
private def wheel2034At160Caps := absTableU 2 28681 wheel2034At160Qs
private theorem wheel2034At160 : p109.wheel.CapTable wheel2034At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28681 wheel2034At160Qs (by decide +kernel)
private def wheel2034At176Qs : List (ℕ×ℕ) := [(1,7659),(6,7660),(1,7662),(56,7663),(7,7671),(6,7673),(2,7675),(13,7676),(2,7679),(2,7680),(8,7682),(27,7684),(4,7692),(0,7694),(9,7695),(27,7696)]
private def wheel2034At176Caps := absTableU 2 28817 wheel2034At176Qs
private theorem wheel2034At176 : p109.wheel.CapTable wheel2034At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28817 wheel2034At176Qs (by decide +kernel)
private def wheel2034At192Qs : List (ℕ×ℕ) := [(8,7701),(8,7705),(3,7707),(11,7708),(18,7710),(7,7715),(1,7718),(5,7719),(36,7720),(2,7726),(2,7727),(4,7729),(2,7730),(5,7730),(2,7733),(32,7734)]
private def wheel2034At192Caps := absTableU 2 29004 wheel2034At192Qs
private theorem wheel2034At192 : p109.wheel.CapTable wheel2034At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29004 wheel2034At192Qs (by decide +kernel)
private def wheel2034At208Qs : List (ℕ×ℕ) := [(6,7737),(2,7739),(13,7741),(8,7746),(11,7749),(4,7752),(31,7755),(19,7763),(15,7764),(14,7768),(8,7770),(3,7773),(0,7777),(0,7777),(49,7778),(39,7792)]
private def wheel2034At208Caps := absTableU 2 29166 wheel2034At208Qs
private theorem wheel2034At208 : p109.wheel.CapTable wheel2034At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29166 wheel2034At208Qs (by decide +kernel)
private def wheel2034At224Qs : List (ℕ×ℕ) := [(3,7800),(19,7801),(20,7804),(1,7810),(5,7811),(2,7813),(3,7815),(11,7816),(27,7823),(1,7826),(23,7827),(26,7833),(5,7836),(28,7838),(7,7845),(34,7849)]
private def wheel2034At224Caps := absTableU 2 29404 wheel2034At224Qs
private theorem wheel2034At224 : p109.wheel.CapTable wheel2034At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29404 wheel2034At224Qs (by decide +kernel)
private def wheel2034At240Qs : List (ℕ×ℕ) := [(19,7854),(2,7857),(29,7859),(8,7867),(14,7869),(8,7874),(24,7877),(47,7884),(13,7897),(38,7900),(17,7908),(26,7913),(0,7921),(13,7921),(81,7925),(44,7940)]
private def wheel2034At240Caps := absTableU 2 29635 wheel2034At240Qs
private theorem wheel2034At240 : p109.wheel.CapTable wheel2034At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29635 wheel2034At240Qs (by decide +kernel)
private def wheel2034At256Qs : List (ℕ×ℕ) := [(13,7946),(38,7954),(14,7966),(3,7967),(79,7968),(46,7993),(50,8003),(98,8017),(0,8040)]
private def wheel2034At256Caps := absTableU 2 30034 wheel2034At256Qs
private theorem wheel2034At256 : p109.wheel.CapTable wheel2034At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30034 wheel2034At256Qs (by decide +kernel)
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
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1243981733159000000 275529000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p109.wheel.CapTable C2034 := caps2034
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux204LightWAt1892t2302Part8
end
section
namespace ClosedCusp.Aux204LightWAt1892t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow24Curve13Over10At204To205Span6 Aux204WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2036
def qs2036 : List (ℕ×ℕ) := [(65,6761),(5,6778),(57,6781),(4,6795),(12,6796),(34,6800),(10,6811),(25,6814),(16,6820),(2,6825),(13,6826),(4,6830),(22,6831),(3,6838),(8,6840),(11,6841),(1,6846),(10,6847),(3,6850),(2,6851),(29,6853),(5,6858),(2,6859),(6,6860),(25,6861),(22,6864),(9,6866),(4,6869),(34,6872),(11,6878),(2,6880),(6,6881),(28,6883),(8,6888),(19,6891),(3,6896),(1,6898),(2,6900),(14,6902),(11,6905),(5,6909),(2,6912),(8,6913),(21,6917),(28,6920),(11,6924),(18,6926),(7,6930),(5,6931),(0,6933),(10,6934),(5,6937),(2,6939),(8,6940),(8,6941),(6,6945),(31,6946),(9,6953),(3,6956),(0,6958),(11,6959),(4,6961),(1,6962),(5,6963),(14,6965),(1,6966),(14,6967),(12,6971),(19,6974),(18,6977),(2,6979),(21,6981),(4,6986),(1,6988),(47,6989),(0,6997),(14,6998),(1,7001),(0,7002),(10,7003),(3,7004),(5,7005),(7,7008),(12,7010),(6,7015),(12,7019),(1,7021),(37,7022),(4,7032),(8,7034),(2,7036),(12,7037),(10,7039),(2,7041),(5,7042),(9,7046),(14,7048),(6,7052),(12,7054),(1,7056),(6,7057),(0,7059),(8,7060),(17,7063),(11,7067),(12,7071),(1,7074),(4,7075),(0,7076),(6,7077),(22,7079),(2,7083),(16,7084),(4,7085),(9,7086),(9,7088),(13,7091),(24,7096),(1,7097),(2,7098),(0,7100),(13,7101),(15,7105),(18,7109),(12,7114),(6,7117),(1,7119),(3,7120),(1,7122),(27,7123),(7,7126),(2,7129),(23,7131),(13,7138),(2,7139),(3,7140),(6,7141),(0,7143),(6,7144),(3,7147),(4,7149),(23,7151),(14,7157),(5,7161),(6,7164),(4,7165),(6,7167),(20,7169),(1,7174),(12,7175),(23,7178),(10,7184),(5,7185),(11,7189),(2,7190),(2,7191),(3,7192),(2,7193),(23,7194),(32,7201),(5,7205),(4,7207),(0,7209),(4,7211),(9,7214),(20,7216),(2,7217),(8,7218),(1,7221),(15,7222),(4,7227),(3,7229),(5,7230),(11,7232),(3,7234),(1,7237),(12,7238),(24,7242),(42,7248),(0,7254),(15,7255),(4,7256),(7,7258),(13,7260),(3,7263),(14,7265),(5,7270),(2,7273),(16,7275),(20,7277),(35,7280),(31,7287),(3,7296),(0,7296),(22,7297),(14,7302),(12,7306),(16,7310),(2,7313),(12,7314),(1,7320),(60,7320),(13,7333),(3,7338),(7,7340),(2,7342),(5,7343),(14,7346),(5,7351),(27,7354),(30,7361),(46,7365),(26,7373),(12,7376),(2,7381),(6,7382),(0,7385),(68,7386),(12,7404),(49,7409),(3,7416),(22,7419),(12,7428),(8,7432),(81,7432),(63,7446),(13,7462),(12,7465),(10,7470),(79,7470),(79,7491),(11,7513),(90,7518),(0,7540)]
private def wheel2036At0Qs : List (ℕ×ℕ) := [(65,6761),(5,6778),(57,6781),(4,6795),(12,6796),(34,6800),(10,6811),(25,6814),(16,6820),(2,6825),(13,6826),(4,6830),(22,6831),(3,6838),(8,6840),(11,6841)]
private def wheel2036At0Caps := absTableU 2 25191 wheel2036At0Qs
private theorem wheel2036At0 : p109.wheel.CapTable wheel2036At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25191 wheel2036At0Qs (by decide +kernel)
private def wheel2036At16Qs : List (ℕ×ℕ) := [(1,6846),(10,6847),(3,6850),(2,6851),(29,6853),(5,6858),(2,6859),(6,6860),(25,6861),(22,6864),(9,6866),(4,6869),(34,6872),(11,6878),(2,6880),(6,6881)]
private def wheel2036At16Caps := absTableU 2 25498 wheel2036At16Qs
private theorem wheel2036At16 : p109.wheel.CapTable wheel2036At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25498 wheel2036At16Qs (by decide +kernel)
private def wheel2036At32Qs : List (ℕ×ℕ) := [(28,6883),(8,6888),(19,6891),(3,6896),(1,6898),(2,6900),(14,6902),(11,6905),(5,6909),(2,6912),(8,6913),(21,6917),(28,6920),(11,6924),(18,6926),(7,6930)]
private def wheel2036At32Caps := absTableU 2 25685 wheel2036At32Qs
private theorem wheel2036At32 : p109.wheel.CapTable wheel2036At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25685 wheel2036At32Qs (by decide +kernel)
private def wheel2036At48Qs : List (ℕ×ℕ) := [(5,6931),(0,6933),(10,6934),(5,6937),(2,6939),(8,6940),(8,6941),(6,6945),(31,6946),(9,6953),(3,6956),(0,6958),(11,6959),(4,6961),(1,6962),(5,6963)]
private def wheel2036At48Caps := absTableU 2 25887 wheel2036At48Qs
private theorem wheel2036At48 : p109.wheel.CapTable wheel2036At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25887 wheel2036At48Qs (by decide +kernel)
private def wheel2036At64Qs : List (ℕ×ℕ) := [(14,6965),(1,6966),(14,6967),(12,6971),(19,6974),(18,6977),(2,6979),(21,6981),(4,6986),(1,6988),(47,6989),(0,6997),(14,6998),(1,7001),(0,7002),(10,7003)]
private def wheel2036At64Caps := absTableU 2 26011 wheel2036At64Qs
private theorem wheel2036At64 : p109.wheel.CapTable wheel2036At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26011 wheel2036At64Qs (by decide +kernel)
private def wheel2036At80Qs : List (ℕ×ℕ) := [(3,7004),(5,7005),(7,7008),(12,7010),(6,7015),(12,7019),(1,7021),(37,7022),(4,7032),(8,7034),(2,7036),(12,7037),(10,7039),(2,7041),(5,7042),(9,7046)]
private def wheel2036At80Caps := absTableU 2 26205 wheel2036At80Qs
private theorem wheel2036At80 : p109.wheel.CapTable wheel2036At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26205 wheel2036At80Qs (by decide +kernel)
private def wheel2036At96Qs : List (ℕ×ℕ) := [(14,7048),(6,7052),(12,7054),(1,7056),(6,7057),(0,7059),(8,7060),(17,7063),(11,7067),(12,7071),(1,7074),(4,7075),(0,7076),(6,7077),(22,7079),(2,7083)]
private def wheel2036At96Caps := absTableU 2 26356 wheel2036At96Qs
private theorem wheel2036At96 : p109.wheel.CapTable wheel2036At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26356 wheel2036At96Qs (by decide +kernel)
private def wheel2036At112Qs : List (ℕ×ℕ) := [(16,7084),(4,7085),(9,7086),(9,7088),(13,7091),(24,7096),(1,7097),(2,7098),(0,7100),(13,7101),(15,7105),(18,7109),(12,7114),(6,7117),(1,7119),(3,7120)]
private def wheel2036At112Caps := absTableU 2 26494 wheel2036At112Qs
private theorem wheel2036At112 : p109.wheel.CapTable wheel2036At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26494 wheel2036At112Qs (by decide +kernel)
private def wheel2036At128Qs : List (ℕ×ℕ) := [(1,7122),(27,7123),(7,7126),(2,7129),(23,7131),(13,7138),(2,7139),(3,7140),(6,7141),(0,7143),(6,7144),(3,7147),(4,7149),(23,7151),(14,7157),(5,7161)]
private def wheel2036At128Caps := absTableU 2 26656 wheel2036At128Qs
private theorem wheel2036At128 : p109.wheel.CapTable wheel2036At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26656 wheel2036At128Qs (by decide +kernel)
private def wheel2036At144Qs : List (ℕ×ℕ) := [(6,7164),(4,7165),(6,7167),(20,7169),(1,7174),(12,7175),(23,7178),(10,7184),(5,7185),(11,7189),(2,7190),(2,7191),(3,7192),(2,7193),(23,7194),(32,7201)]
private def wheel2036At144Caps := absTableU 2 26811 wheel2036At144Qs
private theorem wheel2036At144 : p109.wheel.CapTable wheel2036At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26811 wheel2036At144Qs (by decide +kernel)
private def wheel2036At160Qs : List (ℕ×ℕ) := [(5,7205),(4,7207),(0,7209),(4,7211),(9,7214),(20,7216),(2,7217),(8,7218),(1,7221),(15,7222),(4,7227),(3,7229),(5,7230),(11,7232),(3,7234),(1,7237)]
private def wheel2036At160Caps := absTableU 2 26989 wheel2036At160Qs
private theorem wheel2036At160 : p109.wheel.CapTable wheel2036At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26989 wheel2036At160Qs (by decide +kernel)
private def wheel2036At176Qs : List (ℕ×ℕ) := [(12,7238),(24,7242),(42,7248),(0,7254),(15,7255),(4,7256),(7,7258),(13,7260),(3,7263),(14,7265),(5,7270),(2,7273),(16,7275),(20,7277),(35,7280),(31,7287)]
private def wheel2036At176Caps := absTableU 2 27100 wheel2036At176Qs
private theorem wheel2036At176 : p109.wheel.CapTable wheel2036At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27100 wheel2036At176Qs (by decide +kernel)
private def wheel2036At192Qs : List (ℕ×ℕ) := [(3,7296),(0,7296),(22,7297),(14,7302),(12,7306),(16,7310),(2,7313),(12,7314),(1,7320),(60,7320),(13,7333),(3,7338),(7,7340),(2,7342),(5,7343),(14,7346)]
private def wheel2036At192Caps := absTableU 2 27359 wheel2036At192Qs
private theorem wheel2036At192 : p109.wheel.CapTable wheel2036At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27359 wheel2036At192Qs (by decide +kernel)
private def wheel2036At208Qs : List (ℕ×ℕ) := [(5,7351),(27,7354),(30,7361),(46,7365),(26,7373),(12,7376),(2,7381),(6,7382),(0,7385),(68,7386),(12,7404),(49,7409),(3,7416),(22,7419),(12,7428),(8,7432)]
private def wheel2036At208Caps := absTableU 2 27561 wheel2036At208Qs
private theorem wheel2036At208 : p109.wheel.CapTable wheel2036At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27561 wheel2036At208Qs (by decide +kernel)
private def wheel2036At224Qs : List (ℕ×ℕ) := [(81,7432),(63,7446),(13,7462),(12,7465),(10,7470),(79,7470),(79,7491),(11,7513),(90,7518),(0,7540)]
private def wheel2036At224Caps := absTableU 2 27905 wheel2036At224Qs
private theorem wheel2036At224 : p109.wheel.CapTable wheel2036At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27905 wheel2036At224Qs (by decide +kernel)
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
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1241698363001000000 274907000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p109.wheel.CapTable C2036 := caps2036
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(80,6338),(62,6357),(5,6375),(5,6377),(52,6379),(0,6392),(11,6393),(22,6396),(18,6399),(8,6408),(5,6410),(11,6412),(34,6415),(9,6421),(5,6423),(13,6425),(5,6427),(18,6431),(9,6434),(25,6439),(8,6442),(12,6445),(7,6448),(26,6449),(2,6456),(14,6458),(14,6461),(4,6466),(11,6468),(11,6474),(7,6476),(24,6479),(2,6480),(8,6481),(4,6482),(7,6484),(32,6487),(4,6495),(6,6498),(1,6501),(18,6502),(25,6506),(11,6513),(0,6517),(9,6518),(14,6520),(7,6522),(2,6525),(1,6526),(1,6527),(4,6528),(19,6530),(1,6534),(14,6535),(12,6539),(9,6540),(2,6543),(8,6544),(1,6547),(3,6548),(1,6549),(2,6550),(12,6551),(11,6553),(1,6555),(11,6556),(2,6558),(13,6560),(1,6562),(25,6563),(1,6567),(12,6568),(0,6570),(4,6571),(4,6572),(6,6573),(9,6575),(2,6577),(13,6578),(0,6581),(2,6582),(4,6583),(8,6585),(9,6588),(1,6591),(2,6592),(20,6593),(2,6597),(0,6598),(1,6599),(3,6600),(2,6601),(11,6602),(5,6605),(7,6608),(6,6611),(1,6614),(23,6615),(6,6616),(14,6618),(7,6620),(6,6623),(9,6625),(1,6627),(5,6628),(2,6629),(8,6631),(4,6632),(8,6635),(3,6638),(9,6639),(0,6641),(14,6642),(8,6645),(2,6646),(0,6647),(14,6648),(6,6650),(9,6653),(6,6655),(1,6657),(13,6658),(9,6661),(0,6662),(11,6663),(4,6665),(8,6666),(2,6669),(4,6671),(14,6672),(5,6674),(4,6675),(7,6677),(35,6680),(15,6683),(1,6687),(3,6688),(4,6690),(18,6692),(1,6697),(6,6699),(15,6700),(3,6703),(3,6704),(11,6706),(31,6709),(0,6715),(7,6717),(2,6720),(2,6722),(19,6724),(0,6726),(16,6727),(3,6730),(3,6731),(1,6733),(3,6734),(16,6736),(7,6737),(6,6740),(8,6741),(5,6744),(0,6746),(9,6747),(7,6749),(14,6753),(14,6758),(1,6763),(0,6764),(4,6765),(2,6768),(8,6768),(14,6770),(9,6773),(1,6774),(0,6775),(17,6776),(17,6782),(4,6785),(22,6787),(0,6791),(0,6792),(13,6793),(5,6797),(0,6798),(7,6799),(9,6802),(14,6805),(2,6809),(1,6811),(10,6811),(9,6814),(1,6815),(22,6817),(5,6822),(8,6824),(2,6827),(15,6828),(0,6832),(0,6832),(1,6833),(14,6834),(3,6838),(8,6840),(16,6841),(4,6848),(2,6849),(3,6850),(0,6851),(1,6852),(17,6853),(9,6856),(7,6857),(35,6859),(1,6864),(21,6865),(1,6867),(1,6868),(4,6869),(27,6869),(23,6875),(16,6880),(5,6884),(2,6886),(9,6887),(29,6887),(8,6895),(32,6901),(0,6911),(3,6912),(2,6913),(75,6915),(5,6927),(25,6929),(0,6935),(13,6936),(11,6940),(12,6943),(10,6946),(56,6948),(20,6964),(5,6967),(20,6969),(0,6973),(40,6974),(20,6980),(64,6985),(9,7000),(8,7002),(25,7004),(58,7011),(58,7028),(25,7046),(84,7053),(0,7076)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(80,6338),(62,6357),(5,6375),(5,6377),(52,6379),(0,6392),(11,6393),(22,6396),(18,6399),(8,6408),(5,6410),(11,6412),(34,6415),(9,6421),(5,6423),(13,6425)]
private def wheel2038At0Caps := absTableU 2 23524 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23524 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(5,6427),(18,6431),(9,6434),(25,6439),(8,6442),(12,6445),(7,6448),(26,6449),(2,6456),(14,6458),(14,6461),(4,6466),(11,6468),(11,6474),(7,6476),(24,6479)]
private def wheel2038At16Caps := absTableU 2 23880 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23880 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(2,6480),(8,6481),(4,6482),(7,6484),(32,6487),(4,6495),(6,6498),(1,6501),(18,6502),(25,6506),(11,6513),(0,6517),(9,6518),(14,6520),(7,6522),(2,6525)]
private def wheel2038At32Caps := absTableU 2 24093 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24093 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(1,6526),(1,6527),(4,6528),(19,6530),(1,6534),(14,6535),(12,6539),(9,6540),(2,6543),(8,6544),(1,6547),(3,6548),(1,6549),(2,6550),(12,6551),(11,6553)]
private def wheel2038At48Caps := absTableU 2 24259 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24259 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(1,6555),(11,6556),(2,6558),(13,6560),(1,6562),(25,6563),(1,6567),(12,6568),(0,6570),(4,6571),(4,6572),(6,6573),(9,6575),(2,6577),(13,6578),(0,6581)]
private def wheel2038At64Caps := absTableU 2 24376 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24376 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(2,6582),(4,6583),(8,6585),(9,6588),(1,6591),(2,6592),(20,6593),(2,6597),(0,6598),(1,6599),(3,6600),(2,6601),(11,6602),(5,6605),(7,6608),(6,6611)]
private def wheel2038At80Caps := absTableU 2 24496 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24496 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(1,6614),(23,6615),(6,6616),(14,6618),(7,6620),(6,6623),(9,6625),(1,6627),(5,6628),(2,6629),(8,6631),(4,6632),(8,6635),(3,6638),(9,6639),(0,6641)]
private def wheel2038At96Caps := absTableU 2 24595 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24595 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(14,6642),(8,6645),(2,6646),(0,6647),(14,6648),(6,6650),(9,6653),(6,6655),(1,6657),(13,6658),(9,6661),(0,6662),(11,6663),(4,6665),(8,6666),(2,6669)]
private def wheel2038At112Caps := absTableU 2 24717 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24717 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(4,6671),(14,6672),(5,6674),(4,6675),(7,6677),(35,6680),(15,6683),(1,6687),(3,6688),(4,6690),(18,6692),(1,6697),(6,6699),(15,6700),(3,6703),(3,6704)]
private def wheel2038At128Caps := absTableU 2 24840 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24840 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(11,6706),(31,6709),(0,6715),(7,6717),(2,6720),(2,6722),(19,6724),(0,6726),(16,6727),(3,6730),(3,6731),(1,6733),(3,6734),(16,6736),(7,6737),(6,6740)]
private def wheel2038At144Caps := absTableU 2 24994 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24994 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(8,6741),(5,6744),(0,6746),(9,6747),(7,6749),(14,6753),(14,6758),(1,6763),(0,6764),(4,6765),(2,6768),(8,6768),(14,6770),(9,6773),(1,6774),(0,6775)]
private def wheel2038At160Caps := absTableU 2 25137 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25137 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(17,6776),(17,6782),(4,6785),(22,6787),(0,6791),(0,6792),(13,6793),(5,6797),(0,6798),(7,6799),(9,6802),(14,6805),(2,6809),(1,6811),(10,6811),(9,6814)]
private def wheel2038At176Caps := absTableU 2 25249 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25249 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(1,6815),(22,6817),(5,6822),(8,6824),(2,6827),(15,6828),(0,6832),(0,6832),(1,6833),(14,6834),(3,6838),(8,6840),(16,6841),(4,6848),(2,6849),(3,6850)]
private def wheel2038At192Caps := absTableU 2 25395 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25395 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(0,6851),(1,6852),(17,6853),(9,6856),(7,6857),(35,6859),(1,6864),(21,6865),(1,6867),(1,6868),(4,6869),(27,6869),(23,6875),(16,6880),(5,6884),(2,6886)]
private def wheel2038At208Caps := absTableU 2 25515 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25515 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(9,6887),(29,6887),(8,6895),(32,6901),(0,6911),(3,6912),(2,6913),(75,6915),(5,6927),(25,6929),(0,6935),(13,6936),(11,6940),(12,6943),(10,6946),(56,6948)]
private def wheel2038At224Caps := absTableU 2 25701 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25701 wheel2038At224Qs (by decide +kernel)
private def wheel2038At240Qs : List (ℕ×ℕ) := [(20,6964),(5,6967),(20,6969),(0,6973),(40,6974),(20,6980),(64,6985),(9,7000),(8,7002),(25,7004),(58,7011),(58,7028),(25,7046),(84,7053),(0,7076)]
private def wheel2038At240Caps := absTableU 2 26007 wheel2038At240Qs
private theorem wheel2038At240 : p109.wheel.CapTable wheel2038At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26007 wheel2038At240Qs (by decide +kernel)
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
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1237792786391000000 274286000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(58,5948),(10,5965),(48,5969),(15,5982),(28,5984),(39,5988),(5,5998),(19,6000),(21,6004),(22,6014),(5,6017),(36,6021),(15,6030),(10,6034),(13,6037),(3,6038),(4,6040),(33,6042),(4,6051),(14,6052),(2,6054),(13,6056),(18,6062),(2,6066),(8,6067),(39,6069),(14,6077),(1,6082),(0,6083),(4,6084),(2,6086),(2,6087),(3,6088),(10,6090),(38,6095),(9,6100),(2,6101),(10,6103),(5,6104),(12,6107),(7,6110),(15,6113),(4,6116),(8,6117),(0,6120),(2,6121),(14,6123),(6,6126),(14,6129),(18,6133),(3,6134),(4,6136),(4,6137),(4,6139),(1,6140),(0,6141),(20,6142),(20,6150),(4,6152),(1,6153),(10,6154),(0,6156),(4,6158),(10,6161),(1,6164),(18,6165),(15,6168),(2,6171),(1,6172),(2,6173),(1,6174),(6,6175),(2,6178),(30,6179),(7,6184),(8,6186),(3,6188),(2,6189),(9,6191),(1,6195),(5,6196),(20,6197),(5,6200),(2,6201),(1,6202),(4,6203),(1,6205),(4,6206),(7,6207),(0,6210),(29,6211),(5,6215),(0,6216),(4,6217),(2,6218),(3,6219),(5,6220),(6,6223),(6,6224),(2,6226),(6,6227),(4,6229),(6,6230),(1,6231),(18,6232),(2,6235),(1,6236),(1,6237),(4,6239),(1,6241),(0,6242),(16,6243),(1,6247),(9,6248),(0,6249),(3,6250),(19,6253),(1,6254),(8,6256),(9,6259),(4,6260),(38,6262),(0,6266),(13,6267),(9,6270),(4,6272),(2,6274),(1,6275),(4,6276),(1,6278),(12,6279),(1,6281),(3,6282),(21,6283),(13,6286),(2,6290),(5,6291),(4,6294),(11,6295),(0,6299),(5,6300),(2,6301),(9,6302),(6,6305),(26,6308),(2,6314),(3,6315),(34,6317),(14,6320),(2,6322),(0,6323),(1,6324),(24,6325),(2,6331),(4,6332),(0,6333),(5,6334),(5,6335),(9,6336),(36,6340),(21,6351),(10,6353),(3,6356),(0,6357),(3,6358),(0,6359),(4,6360),(3,6363),(7,6365),(4,6367),(6,6370),(20,6371),(9,6374),(10,6376),(22,6380),(2,6384),(12,6385),(8,6387),(3,6389),(13,6393),(9,6397),(10,6398),(9,6399),(15,6404),(6,6409),(0,6411),(30,6412),(4,6417),(10,6417),(15,6421),(38,6425),(5,6434),(1,6437),(49,6438),(7,6448),(10,6449),(3,6451),(0,6453),(0,6454),(27,6454),(14,6461),(28,6466),(0,6476),(2,6477),(45,6478),(19,6484),(1,6490),(8,6492),(16,6495),(9,6499),(50,6503),(2,6516),(25,6517),(16,6522),(5,6529),(8,6532),(15,6533),(34,6537),(42,6544),(16,6555),(40,6559),(17,6566),(1,6570),(78,6572),(20,6594),(26,6598),(29,6607),(78,6616),(0,6632)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(58,5948),(10,5965),(48,5969),(15,5982),(28,5984),(39,5988),(5,5998),(19,6000),(21,6004),(22,6014),(5,6017),(36,6021),(15,6030),(10,6034),(13,6037),(3,6038)]
private def wheel2040At0Caps := absTableU 2 21973 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21973 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(4,6040),(33,6042),(4,6051),(14,6052),(2,6054),(13,6056),(18,6062),(2,6066),(8,6067),(39,6069),(14,6077),(1,6082),(0,6083),(4,6084),(2,6086),(2,6087)]
private def wheel2040At16Caps := absTableU 2 22336 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22336 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(3,6088),(10,6090),(38,6095),(9,6100),(2,6101),(10,6103),(5,6104),(12,6107),(7,6110),(15,6113),(4,6116),(8,6117),(0,6120),(2,6121),(14,6123),(6,6126)]
private def wheel2040At32Caps := absTableU 2 22512 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22512 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(14,6129),(18,6133),(3,6134),(4,6136),(4,6137),(4,6139),(1,6140),(0,6141),(20,6142),(20,6150),(4,6152),(1,6153),(10,6154),(0,6156),(4,6158),(10,6161)]
private def wheel2040At48Caps := absTableU 2 22673 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22673 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(1,6164),(18,6165),(15,6168),(2,6171),(1,6172),(2,6173),(1,6174),(6,6175),(2,6178),(30,6179),(7,6184),(8,6186),(3,6188),(2,6189),(9,6191),(1,6195)]
private def wheel2040At64Caps := absTableU 2 22806 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22806 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(5,6196),(20,6197),(5,6200),(2,6201),(1,6202),(4,6203),(1,6205),(4,6206),(7,6207),(0,6210),(29,6211),(5,6215),(0,6216),(4,6217),(2,6218),(3,6219)]
private def wheel2040At80Caps := absTableU 2 22930 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22930 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(5,6220),(6,6223),(6,6224),(2,6226),(6,6227),(4,6229),(6,6230),(1,6231),(18,6232),(2,6235),(1,6236),(1,6237),(4,6239),(1,6241),(0,6242),(16,6243)]
private def wheel2040At96Caps := absTableU 2 23038 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23038 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(1,6247),(9,6248),(0,6249),(3,6250),(19,6253),(1,6254),(8,6256),(9,6259),(4,6260),(38,6262),(0,6266),(13,6267),(9,6270),(4,6272),(2,6274),(1,6275)]
private def wheel2040At112Caps := absTableU 2 23133 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23133 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(4,6276),(1,6278),(12,6279),(1,6281),(3,6282),(21,6283),(13,6286),(2,6290),(5,6291),(4,6294),(11,6295),(0,6299),(5,6300),(2,6301),(9,6302),(6,6305)]
private def wheel2040At128Caps := absTableU 2 23270 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23270 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(26,6308),(2,6314),(3,6315),(34,6317),(14,6320),(2,6322),(0,6323),(1,6324),(24,6325),(2,6331),(4,6332),(0,6333),(5,6334),(5,6335),(9,6336),(36,6340)]
private def wheel2040At144Caps := absTableU 2 23385 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23385 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(21,6351),(10,6353),(3,6356),(0,6357),(3,6358),(0,6359),(4,6360),(3,6363),(7,6365),(4,6367),(6,6370),(20,6371),(9,6374),(10,6376),(22,6380),(2,6384)]
private def wheel2040At160Caps := absTableU 2 23568 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23568 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(12,6385),(8,6387),(3,6389),(13,6393),(9,6397),(10,6398),(9,6399),(15,6404),(6,6409),(0,6411),(30,6412),(4,6417),(10,6417),(15,6421),(38,6425),(5,6434)]
private def wheel2040At176Caps := absTableU 2 23708 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23708 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(1,6437),(49,6438),(7,6448),(10,6449),(3,6451),(0,6453),(0,6454),(27,6454),(14,6461),(28,6466),(0,6476),(2,6477),(45,6478),(19,6484),(1,6490),(8,6492)]
private def wheel2040At192Caps := absTableU 2 23911 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23911 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(16,6495),(9,6499),(50,6503),(2,6516),(25,6517),(16,6522),(5,6529),(8,6532),(15,6533),(34,6537),(42,6544),(16,6555),(40,6559),(17,6566),(1,6570),(78,6572)]
private def wheel2040At208Caps := absTableU 2 24141 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24141 wheel2040At208Qs (by decide +kernel)
private def wheel2040At224Qs : List (ℕ×ℕ) := [(20,6594),(26,6598),(29,6607),(78,6616),(0,6632)]
private def wheel2040At224Caps := absTableU 2 24531 wheel2040At224Qs
private theorem wheel2040At224 : p109.wheel.CapTable wheel2040At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24531 wheel2040At224Qs (by decide +kernel)
def C2040 : List (ℕ×ℕ) := [wheel2040At0Caps,wheel2040At16Caps,wheel2040At32Caps,wheel2040At48Caps,wheel2040At64Caps,wheel2040At80Caps,wheel2040At96Caps,wheel2040At112Caps,wheel2040At128Caps,wheel2040At144Caps,wheel2040At160Caps,wheel2040At176Caps,wheel2040At192Caps,wheel2040At208Caps,wheel2040At224Caps].flatten
private theorem caps2040 : p109.wheel.CapTable C2040 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1235025699996000000 273668000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(35,5576),(5,5588),(27,5592),(28,5598),(0,5606),(1,5607),(21,5608),(4,5613),(17,5614),(8,5616),(15,5619),(6,5622),(4,5624),(1,5627),(18,5628),(4,5632),(3,5633),(25,5635),(0,5639),(5,5640),(1,5643),(20,5644),(6,5647),(18,5649),(5,5652),(7,5654),(4,5655),(14,5657),(18,5659),(9,5666),(16,5669),(8,5671),(8,5673),(1,5675),(10,5676),(12,5680),(24,5683),(13,5684),(1,5687),(1,5688),(5,5689),(12,5691),(11,5696),(10,5702),(1,5705),(4,5706),(6,5708),(4,5709),(4,5711),(5,5712),(19,5716),(8,5717),(8,5719),(0,5721),(4,5722),(7,5724),(3,5725),(3,5726),(1,5728),(26,5729),(2,5730),(2,5731),(9,5734),(1,5735),(2,5737),(9,5738),(7,5743),(7,5746),(1,5747),(1,5748),(11,5749),(8,5751),(3,5752),(1,5754),(5,5756),(0,5757),(20,5758),(2,5760),(10,5762),(20,5763),(0,5767),(10,5768),(0,5770),(13,5771),(2,5774),(11,5775),(12,5776),(1,5778),(8,5779),(15,5783),(10,5785),(0,5787),(2,5788),(2,5789),(4,5791),(12,5792),(5,5797),(7,5798),(4,5799),(9,5801),(1,5803),(10,5804),(1,5805),(2,5806),(16,5807),(1,5810),(0,5811),(6,5812),(3,5813),(2,5814),(22,5816),(8,5820),(0,5822),(13,5823),(5,5826),(4,5829),(3,5830),(10,5831),(10,5835),(11,5837),(8,5840),(1,5841),(2,5842),(5,5843),(8,5846),(5,5848),(8,5851),(3,5853),(7,5855),(14,5858),(2,5860),(2,5861),(24,5863),(7,5864),(1,5867),(0,5868),(5,5869),(0,5871),(13,5872),(0,5873),(1,5874),(2,5876),(9,5877),(1,5882),(12,5883),(31,5888),(8,5889),(2,5892),(0,5893),(6,5894),(10,5895),(12,5897),(1,5901),(1,5903),(11,5904),(6,5906),(5,5907),(3,5909),(2,5911),(1,5912),(20,5913),(1,5915),(6,5917),(2,5920),(7,5922),(14,5926),(6,5930),(1,5931),(15,5932),(1,5934),(28,5935),(1,5939),(20,5940),(5,5942),(3,5943),(0,5944),(2,5944),(0,5945),(1,5946),(2,5947),(29,5949),(2,5958),(21,5959),(4,5964),(2,5966),(0,5967),(11,5968),(16,5970),(2,5974),(9,5976),(1,5979),(21,5980),(16,5984),(7,5986),(10,5987),(16,5989),(6,5991),(9,5993),(4,5997),(22,5999),(6,6004),(2,6006),(6,6007),(4,6011),(20,6014),(2,6016),(14,6018),(13,6024),(12,6026),(10,6030),(14,6033),(26,6036),(11,6043),(18,6048),(4,6051),(2,6052),(4,6053),(12,6054),(0,6057),(4,6058),(48,6060),(2,6072),(28,6073),(6,6080),(5,6081),(3,6084),(6,6085),(5,6088),(0,6091),(11,6092),(71,6097),(7,6110),(2,6111),(2,6112),(30,6113),(4,6121),(21,6124),(52,6130),(6,6141),(10,6144),(0,6147),(41,6148),(29,6156),(28,6168),(8,6173),(33,6177),(0,6182),(72,6183),(9,6202),(62,6206),(0,6220)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(35,5576),(5,5588),(27,5592),(28,5598),(0,5606),(1,5607),(21,5608),(4,5613),(17,5614),(8,5616),(15,5619),(6,5622),(4,5624),(1,5627),(18,5628),(4,5632)]
private def wheel2042At0Caps := absTableU 2 20481 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20481 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(3,5633),(25,5635),(0,5639),(5,5640),(1,5643),(20,5644),(6,5647),(18,5649),(5,5652),(7,5654),(4,5655),(14,5657),(18,5659),(9,5666),(16,5669),(8,5671)]
private def wheel2042At16Caps := absTableU 2 20691 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20691 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(8,5673),(1,5675),(10,5676),(12,5680),(24,5683),(13,5684),(1,5687),(1,5688),(5,5689),(12,5691),(11,5696),(10,5702),(1,5705),(4,5706),(6,5708),(4,5709)]
private def wheel2042At32Caps := absTableU 2 20866 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20866 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(4,5711),(5,5712),(19,5716),(8,5717),(8,5719),(0,5721),(4,5722),(7,5724),(3,5725),(3,5726),(1,5728),(26,5729),(2,5730),(2,5731),(9,5734),(1,5735)]
private def wheel2042At48Caps := absTableU 2 21005 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21005 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(2,5737),(9,5738),(7,5743),(7,5746),(1,5747),(1,5748),(11,5749),(8,5751),(3,5752),(1,5754),(5,5756),(0,5757),(20,5758),(2,5760),(10,5762),(20,5763)]
private def wheel2042At64Caps := absTableU 2 21123 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21123 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(0,5767),(10,5768),(0,5770),(13,5771),(2,5774),(11,5775),(12,5776),(1,5778),(8,5779),(15,5783),(10,5785),(0,5787),(2,5788),(2,5789),(4,5791),(12,5792)]
private def wheel2042At80Caps := absTableU 2 21246 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21246 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(5,5797),(7,5798),(4,5799),(9,5801),(1,5803),(10,5804),(1,5805),(2,5806),(16,5807),(1,5810),(0,5811),(6,5812),(3,5813),(2,5814),(22,5816),(8,5820)]
private def wheel2042At96Caps := absTableU 2 21364 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21364 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(0,5822),(13,5823),(5,5826),(4,5829),(3,5830),(10,5831),(10,5835),(11,5837),(8,5840),(1,5841),(2,5842),(5,5843),(8,5846),(5,5848),(8,5851),(3,5853)]
private def wheel2042At112Caps := absTableU 2 21477 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21477 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(7,5855),(14,5858),(2,5860),(2,5861),(24,5863),(7,5864),(1,5867),(0,5868),(5,5869),(0,5871),(13,5872),(0,5873),(1,5874),(2,5876),(9,5877),(1,5882)]
private def wheel2042At128Caps := absTableU 2 21589 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21589 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(12,5883),(31,5888),(8,5889),(2,5892),(0,5893),(6,5894),(10,5895),(12,5897),(1,5901),(1,5903),(11,5904),(6,5906),(5,5907),(3,5909),(2,5911),(1,5912)]
private def wheel2042At144Caps := absTableU 2 21693 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21693 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(20,5913),(1,5915),(6,5917),(2,5920),(7,5922),(14,5926),(6,5930),(1,5931),(15,5932),(1,5934),(28,5935),(1,5939),(20,5940),(5,5942),(3,5943),(0,5944)]
private def wheel2042At160Caps := absTableU 2 21820 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21820 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(2,5944),(0,5945),(1,5946),(2,5947),(29,5949),(2,5958),(21,5959),(4,5964),(2,5966),(0,5967),(11,5968),(16,5970),(2,5974),(9,5976),(1,5979),(21,5980)]
private def wheel2042At176Caps := absTableU 2 21966 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21966 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(16,5984),(7,5986),(10,5987),(16,5989),(6,5991),(9,5993),(4,5997),(22,5999),(6,6004),(2,6006),(6,6007),(4,6011),(20,6014),(2,6016),(14,6018),(13,6024)]
private def wheel2042At192Caps := absTableU 2 22105 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22105 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(12,6026),(10,6030),(14,6033),(26,6036),(11,6043),(18,6048),(4,6051),(2,6052),(4,6053),(12,6054),(0,6057),(4,6058),(48,6060),(2,6072),(28,6073),(6,6080)]
private def wheel2042At208Caps := absTableU 2 22278 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22278 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(5,6081),(3,6084),(6,6085),(5,6088),(0,6091),(11,6092),(71,6097),(7,6110),(2,6111),(2,6112),(30,6113),(4,6121),(21,6124),(52,6130),(6,6141),(10,6144)]
private def wheel2042At224Caps := absTableU 2 22495 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22495 wheel2042At224Qs (by decide +kernel)
private def wheel2042At240Qs : List (ℕ×ℕ) := [(0,6147),(41,6148),(29,6156),(28,6168),(8,6173),(33,6177),(0,6182),(72,6183),(9,6202),(62,6206),(0,6220)]
private def wheel2042At240Caps := absTableU 2 22746 wheel2042At240Qs
private theorem wheel2042At240 : p109.wheel.CapTable wheel2042At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22746 wheel2042At240Qs (by decide +kernel)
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
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1230991916945000000 273051000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(51,5237),(31,5252),(29,5257),(15,5267),(50,5270),(4,5280),(5,5282),(16,5285),(18,5291),(29,5297),(8,5303),(1,5306),(27,5307),(1,5312),(33,5313),(21,5323),(5,5326),(1,5330),(3,5331),(19,5333),(11,5337),(8,5342),(3,5343),(17,5345),(8,5348),(7,5351),(6,5355),(6,5357),(4,5360),(12,5362),(10,5364),(11,5367),(8,5368),(14,5371),(1,5373),(29,5374),(0,5382),(11,5383),(5,5384),(1,5387),(12,5388),(1,5391),(11,5392),(11,5397),(2,5399),(2,5400),(1,5402),(15,5403),(3,5409),(4,5410),(16,5411),(9,5413),(3,5415),(1,5417),(9,5418),(1,5419),(0,5420),(1,5421),(4,5423),(4,5424),(1,5425),(6,5426),(20,5428),(11,5431),(5,5432),(3,5434),(4,5435),(20,5437),(22,5440),(6,5443),(1,5445),(4,5446),(3,5448),(11,5449),(2,5451),(1,5452),(6,5453),(18,5457),(1,5461),(8,5463),(6,5465),(2,5469),(2,5471),(5,5473),(4,5474),(0,5475),(1,5477),(33,5479),(10,5481),(0,5483),(2,5484),(2,5485),(1,5486),(2,5487),(3,5488),(16,5490),(3,5491),(4,5492),(0,5494),(13,5495),(5,5498),(16,5499),(4,5501),(10,5503),(8,5507),(0,5511),(1,5512),(13,5513),(2,5516),(3,5517),(18,5519),(4,5521),(2,5522),(3,5524),(4,5525),(0,5527),(11,5528),(1,5529),(26,5530),(3,5536),(2,5537),(4,5538),(5,5539),(3,5541),(2,5542),(7,5543),(32,5546),(13,5553),(2,5559),(17,5560),(1,5564),(2,5565),(1,5566),(0,5567),(18,5568),(3,5570),(17,5571),(18,5573),(1,5576),(1,5577),(4,5578),(14,5580),(2,5584),(6,5585),(3,5587),(1,5589),(0,5590),(17,5591),(12,5595),(8,5599),(5,5600),(1,5602),(11,5603),(0,5607),(1,5608),(0,5609),(18,5611),(1,5614),(4,5615),(18,5616),(3,5619),(3,5620),(5,5621),(14,5622),(1,5625),(21,5626),(8,5632),(6,5635),(2,5638),(25,5639),(0,5644),(7,5645),(14,5647),(2,5649),(8,5650),(0,5652),(0,5653),(30,5653),(9,5659),(8,5661),(2,5665),(4,5666),(5,5668),(27,5669),(12,5674),(17,5677),(6,5683),(30,5684),(5,5688),(9,5690),(3,5692),(8,5694),(2,5698),(2,5699),(1,5700),(18,5700),(33,5708),(11,5720),(25,5721),(3,5725),(1,5727),(7,5728),(25,5729),(13,5734),(12,5735),(39,5739),(6,5754),(9,5755),(2,5757),(8,5758),(37,5762),(30,5771),(35,5777),(10,5783),(2,5786),(18,5787),(34,5792),(66,5803),(14,5818),(52,5823),(0,5836)]
def C2044 := absTableU 2 19149 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1229118103455000000 272437000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p97.wheel.CapTable C2044 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19149 qs2044 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(32,4909),(18,4920),(15,4924),(9,4930),(33,4933),(2,4938),(0,4939),(30,4940),(5,4948),(6,4951),(43,4952),(11,4958),(8,4961),(35,4965),(2,4972),(5,4974),(6,4976),(5,4978),(9,4979),(30,4982),(3,4988),(2,4989),(9,4991),(14,4993),(9,4995),(23,5001),(5,5004),(11,5005),(0,5007),(29,5008),(8,5017),(4,5020),(3,5021),(1,5022),(8,5023),(24,5025),(9,5030),(6,5034),(1,5035),(16,5036),(6,5040),(4,5045),(1,5047),(0,5050),(10,5051),(2,5052),(0,5053),(10,5054),(0,5056),(14,5057),(1,5059),(22,5060),(3,5064),(3,5065),(0,5067),(15,5068),(0,5071),(8,5072),(2,5075),(7,5076),(0,5078),(2,5079),(9,5080),(1,5083),(1,5084),(24,5085),(4,5087),(0,5088),(2,5089),(3,5090),(9,5091),(5,5093),(1,5095),(9,5096),(4,5098),(7,5099),(1,5100),(8,5101),(14,5103),(4,5106),(1,5107),(5,5108),(2,5110),(6,5111),(2,5113),(24,5114),(4,5115),(3,5117),(3,5119),(1,5120),(1,5121),(4,5122),(10,5124),(9,5126),(2,5128),(1,5129),(9,5130),(1,5135),(9,5136),(1,5139),(17,5140),(2,5142),(8,5143),(8,5145),(0,5147),(4,5148),(3,5149),(1,5151),(2,5152),(0,5154),(7,5155),(11,5156),(0,5158),(3,5159),(13,5160),(16,5161),(16,5164),(0,5167),(6,5168),(2,5170),(5,5172),(4,5174),(0,5175),(1,5176),(2,5177),(24,5178),(1,5183),(2,5184),(26,5185),(0,5192),(5,5193),(2,5195),(2,5196),(16,5197),(15,5200),(1,5202),(8,5203),(1,5207),(2,5208),(21,5209),(20,5214),(1,5219),(4,5220),(5,5221),(1,5223),(4,5224),(12,5226),(33,5227),(2,5234),(2,5235),(7,5235),(5,5237),(6,5238),(2,5240),(2,5241),(4,5243),(3,5244),(8,5245),(8,5248),(3,5251),(16,5252),(16,5253),(6,5257),(2,5259),(1,5261),(13,5262),(0,5265),(2,5265),(0,5267),(33,5268),(20,5273),(1,5278),(11,5278),(1,5281),(5,5282),(8,5285),(0,5287),(3,5289),(2,5290),(9,5291),(5,5293),(5,5295),(40,5299),(6,5308),(2,5310),(9,5311),(10,5312),(14,5315),(3,5318),(4,5319),(25,5322),(1,5326),(10,5326),(15,5332),(14,5336),(16,5341),(13,5346),(13,5347),(10,5352),(0,5356),(20,5357),(0,5363),(61,5364),(14,5378),(4,5380),(0,5382),(13,5383),(8,5385),(17,5389),(35,5397),(3,5407),(5,5408),(15,5410),(21,5412),(39,5418),(13,5429),(18,5430),(28,5434),(62,5440),(2,5456),(59,5457),(0,5480)]
def C2046 := absTableU 2 17847 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1224885519762000000 271824000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p97.wheel.CapTable C2046 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17847 qs2046 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(32,4605),(4,4618),(46,4620),(5,4628),(40,4631),(5,4642),(6,4643),(29,4646),(2,4654),(13,4656),(14,4661),(2,4664),(17,4665),(2,4666),(1,4668),(25,4669),(3,4672),(10,4674),(7,4678),(8,4681),(5,4683),(15,4686),(4,4689),(2,4692),(8,4693),(0,4696),(21,4697),(3,4700),(3,4702),(25,4703),(10,4706),(7,4709),(1,4710),(29,4711),(0,4716),(10,4717),(3,4719),(7,4721),(8,4722),(1,4724),(1,4726),(12,4728),(16,4731),(5,4733),(1,4735),(1,4736),(9,4737),(0,4741),(1,4742),(6,4743),(22,4744),(2,4747),(9,4748),(10,4752),(0,4755),(3,4757),(1,4759),(7,4760),(2,4761),(2,4762),(8,4763),(14,4764),(2,4767),(1,4768),(20,4769),(1,4773),(2,4774),(10,4775),(0,4778),(1,4779),(0,4780),(9,4781),(7,4782),(1,4784),(5,4785),(2,4787),(20,4789),(4,4790),(1,4792),(1,4793),(5,4794),(14,4796),(4,4798),(6,4801),(2,4802),(2,4803),(11,4804),(3,4807),(1,4810),(5,4811),(1,4812),(3,4813),(13,4814),(6,4816),(2,4817),(4,4819),(6,4820),(3,4822),(1,4823),(7,4824),(3,4826),(4,4827),(16,4828),(5,4830),(1,4832),(0,4833),(16,4834),(2,4836),(6,4838),(4,4839),(6,4840),(1,4842),(2,4843),(2,4845),(2,4847),(12,4848),(2,4853),(1,4855),(2,4856),(5,4857),(0,4858),(11,4859),(1,4862),(2,4863),(10,4864),(4,4866),(4,4868),(2,4871),(11,4872),(0,4873),(1,4874),(2,4875),(17,4877),(2,4879),(8,4880),(0,4883),(5,4884),(5,4885),(2,4886),(8,4887),(2,4890),(7,4891),(2,4893),(9,4894),(4,4896),(0,4897),(1,4898),(3,4899),(13,4900),(6,4901),(5,4903),(1,4904),(6,4905),(13,4906),(8,4907),(0,4911),(1,4912),(1,4914),(6,4915),(1,4916),(7,4916),(2,4917),(1,4919),(3,4920),(22,4922),(5,4926),(1,4929),(4,4930),(0,4931),(0,4932),(2,4932),(2,4933),(27,4934),(2,4937),(2,4938),(0,4939),(1,4940),(10,4941),(0,4944),(13,4945),(2,4947),(3,4948),(8,4950),(25,4952),(12,4956),(4,4957),(12,4958),(1,4962),(5,4963),(2,4965),(0,4966),(6,4967),(5,4968),(25,4970),(14,4975),(14,4979),(4,4983),(20,4983),(3,4988),(4,4989),(14,4992),(6,4994),(10,4995),(2,5001),(26,5002),(11,5005),(3,5007),(13,5010),(12,5015),(13,5017),(9,5021),(4,5024),(0,5025),(1,5026),(21,5026),(32,5030),(4,5040),(9,5043),(1,5047),(15,5050),(11,5054),(1,5057),(9,5058),(53,5059),(3,5072),(15,5073),(0,5078),(40,5079),(41,5087),(14,5098),(8,5101),(49,5103),(57,5115),(0,5128)]
def C2048 := absTableU 2 16680 qs2048
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1221122363605000000 271213000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p97.wheel.CapTable C2048 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16680 qs2048 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(37,4322),(7,4334),(48,4338),(0,4346),(17,4347),(23,4351),(15,4358),(1,4362),(23,4363),(3,4370),(25,4372),(6,4378),(7,4380),(5,4382),(8,4383),(7,4385),(18,4388),(6,4393),(6,4395),(9,4397),(20,4401),(3,4405),(2,4406),(6,4407),(9,4409),(12,4411),(3,4415),(3,4417),(1,4418),(27,4419),(1,4426),(8,4427),(10,4429),(1,4430),(20,4431),(2,4434),(15,4435),(7,4437),(2,4440),(1,4441),(4,4443),(1,4445),(5,4446),(34,4448),(2,4453),(9,4454),(8,4456),(1,4457),(10,4458),(6,4460),(2,4462),(9,4463),(1,4467),(5,4468),(5,4469),(18,4472),(1,4479),(1,4480),(1,4481),(19,4482),(2,4483),(4,4484),(6,4485),(0,4488),(3,4489),(12,4490),(1,4492),(1,4493),(15,4494),(3,4497),(2,4500),(0,4501),(4,4502),(32,4505),(6,4508),(1,4509),(1,4510),(1,4511),(1,4512),(7,4513),(1,4515),(1,4516),(8,4517),(11,4519),(20,4521),(4,4523),(7,4524),(1,4526),(4,4527),(4,4528),(2,4530),(3,4532),(0,4533),(8,4534),(12,4536),(5,4540),(5,4541),(4,4542),(11,4543),(5,4546),(35,4549),(0,4555),(7,4556),(4,4559),(7,4561),(5,4563),(1,4564),(9,4566),(10,4568),(2,4569),(9,4570),(7,4573),(0,4575),(1,4576),(0,4577),(14,4578),(2,4582),(4,4583),(0,4585),(25,4586),(0,4591),(1,4592),(4,4593),(3,4594),(0,4595),(1,4596),(18,4597),(21,4600),(3,4605),(3,4605),(4,4607),(2,4609),(6,4610),(3,4612),(9,4614),(13,4618),(9,4622),(8,4622),(5,4625),(12,4627),(13,4628),(5,4633),(14,4634),(9,4637),(13,4641),(1,4645),(4,4648),(10,4649),(2,4650),(11,4652),(0,4655),(3,4656),(8,4657),(1,4660),(10,4662),(2,4664),(2,4664),(20,4665),(18,4668),(5,4671),(2,4672),(10,4672),(3,4675),(16,4678),(9,4683),(6,4687),(19,4688),(1,4695),(3,4696),(26,4698),(6,4703),(9,4704),(35,4705),(23,4712),(0,4716),(25,4717),(1,4723),(7,4724),(8,4728),(3,4729),(31,4731),(40,4739),(9,4748),(1,4752),(13,4753),(24,4759),(14,4764),(53,4767),(1,4782),(15,4782),(34,4787),(53,4795),(0,4811)]
def C2050 := absTableU 2 15574 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1218276428897000000 270604000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15574 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux204WheelTails.admiss Aux204WheelTails.degree 205 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux204LightWAt1892t2302Part9
end
end

-- SmoothPrices.MiddleAux.R204.Physical360
section
namespace ClosedCusp.Aux204Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204Receipt1700.paid pe
  · exact Aux204Receipt1704.paid pe
  · exact Aux204Receipt1708.paid pe
  · exact Aux204Receipt1712.paid pe
  · exact Aux204Receipt1716.paid pe
  · exact Aux204Receipt1720.paid pe
  · exact Aux204Receipt1724.paid pe
  · exact Aux204Receipt1728.paid pe
  · exact Aux204Receipt1732.paid pe
  · exact Aux204Receipt1736.paid pe
  · exact Aux204Receipt1740.paid pe
  · exact Aux204Receipt1744.paid pe
  · exact Aux204Receipt1748.paid pe
  · exact Aux204Receipt1752.paid pe
  · exact Aux204Receipt1756.paid pe
  · exact Aux204Receipt1760.paid pe
  · exact Aux204Receipt1764.paid pe
  · exact Aux204Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204Receipt1772.paid pe
  · exact Aux204Receipt1776.paid pe
  · exact Aux204Receipt1780.paid pe
  · exact Aux204PureFixed1784.paid pe
  · exact Aux204PureFixed1788.paid pe
  · exact Aux204PureFixed1792.paid pe
  · exact Aux204PureFixed1796.paid pe
  · exact Aux204PureFixed1800.paid pe
  · exact Aux204PureFixed1804.paid pe
  · exact Aux204PureFixed1808.paid pe
  · exact Aux204PureFixed1812.paid pe
  · exact Aux204PureFixed1816.paid pe
  · exact Aux204PureFixed1820.paid pe
  · exact Aux204PureFixed1824.paid pe
  · exact Aux204PureFixed1828.paid pe
  · exact Aux204PureFixed1832.paid pe
  · exact Aux204PureFixed1836.paid pe
  · exact Aux204PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204PureFixed1844.paid pe
  · exact Aux204PureFixed1848.paid pe
  · exact Aux204PureFixed1852.paid pe
  · exact Aux204PureFixed1856.paid pe
  · exact Aux204PureFixed1860.paid pe
  · exact Aux204PureFixed1864.paid pe
  · exact Aux204PureFixed1868.paid pe
  · exact Aux204PureFixed1872.paid pe
  · exact Aux204PureFixed1876.paid pe
  · exact Aux204PureFixed1880.paid pe
  · exact Aux204PureFixed1884.paid pe
  · exact Aux204PureFixed1888.paid pe
  · exact Aux204LightWAt1892t2302Part0.paid1892
  · exact Aux204LightWAt1892t2302Part0.paid1894
  · exact Aux204LightWAt1892t2302Part0.paid1896
  · exact Aux204LightWAt1892t2302Part0.paid1898
  · exact Aux204LightWAt1892t2302Part0.paid1900
  · exact Aux204LightWAt1892t2302Part0.paid1902
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part0.paid1904
  · exact Aux204LightWAt1892t2302Part0.paid1906
  · exact Aux204LightWAt1892t2302Part1.paid1908
  · exact Aux204LightWAt1892t2302Part1.paid1910
  · exact Aux204LightWAt1892t2302Part1.paid1912
  · exact Aux204LightWAt1892t2302Part1.paid1914
  · exact Aux204LightWAt1892t2302Part1.paid1916
  · exact Aux204LightWAt1892t2302Part1.paid1918
  · exact Aux204LightWAt1892t2302Part1.paid1920
  · exact Aux204LightWAt1892t2302Part1.paid1922
  · exact Aux204LightWAt1892t2302Part2.paid1924
  · exact Aux204LightWAt1892t2302Part2.paid1926
  · exact Aux204LightWAt1892t2302Part2.paid1928
  · exact Aux204LightWAt1892t2302Part2.paid1930
  · exact Aux204LightWAt1892t2302Part2.paid1932
  · exact Aux204LightWAt1892t2302Part2.paid1934
  · exact Aux204LightWAt1892t2302Part2.paid1936
  · exact Aux204LightWAt1892t2302Part2.paid1938
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part3.paid1940
  · exact Aux204LightWAt1892t2302Part3.paid1942
  · exact Aux204LightWAt1892t2302Part3.paid1944
  · exact Aux204LightWAt1892t2302Part3.paid1946
  · exact Aux204LightWAt1892t2302Part3.paid1948
  · exact Aux204LightWAt1892t2302Part3.paid1950
  · exact Aux204LightWAt1892t2302Part3.paid1952
  · exact Aux204LightWAt1892t2302Part3.paid1954
  · exact Aux204LightWAt1892t2302Part4.paid1956
  · exact Aux204LightWAt1892t2302Part4.paid1958
  · exact Aux204LightWAt1892t2302Part4.paid1960
  · exact Aux204LightWAt1892t2302Part4.paid1962
  · exact Aux204LightWAt1892t2302Part4.paid1964
  · exact Aux204LightWAt1892t2302Part4.paid1966
  · exact Aux204LightWAt1892t2302Part4.paid1968
  · exact Aux204LightWAt1892t2302Part4.paid1970
  · exact Aux204LightWAt1892t2302Part5.paid1972
  · exact Aux204LightWAt1892t2302Part5.paid1974
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part5.paid1976
  · exact Aux204LightWAt1892t2302Part5.paid1978
  · exact Aux204LightWAt1892t2302Part5.paid1980
  · exact Aux204LightWAt1892t2302Part5.paid1982
  · exact Aux204LightWAt1892t2302Part5.paid1984
  · exact Aux204LightWAt1892t2302Part5.paid1986
  · exact Aux204LightWAt1892t2302Part6.paid1988
  · exact Aux204LightWAt1892t2302Part6.paid1990
  · exact Aux204LightWAt1892t2302Part6.paid1992
  · exact Aux204LightWAt1892t2302Part6.paid1994
  · exact Aux204LightWAt1892t2302Part6.paid1996
  · exact Aux204LightWAt1892t2302Part6.paid1998
  · exact Aux204LightWAt1892t2302Part6.paid2000
  · exact Aux204LightWAt1892t2302Part6.paid2002
  · exact Aux204LightWAt1892t2302Part7.paid2004
  · exact Aux204LightWAt1892t2302Part7.paid2006
  · exact Aux204LightWAt1892t2302Part7.paid2008
  · exact Aux204LightWAt1892t2302Part7.paid2010
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part7.paid2012
  · exact Aux204LightWAt1892t2302Part7.paid2014
  · exact Aux204LightWAt1892t2302Part7.paid2016
  · exact Aux204LightWAt1892t2302Part7.paid2018
  · exact Aux204LightWAt1892t2302Part8.paid2020
  · exact Aux204LightWAt1892t2302Part8.paid2022
  · exact Aux204LightWAt1892t2302Part8.paid2024
  · exact Aux204LightWAt1892t2302Part8.paid2026
  · exact Aux204LightWAt1892t2302Part8.paid2028
  · exact Aux204LightWAt1892t2302Part8.paid2030
  · exact Aux204LightWAt1892t2302Part8.paid2032
  · exact Aux204LightWAt1892t2302Part8.paid2034
  · exact Aux204LightWAt1892t2302Part9.paid2036
  · exact Aux204LightWAt1892t2302Part9.paid2038
  · exact Aux204LightWAt1892t2302Part9.paid2040
  · exact Aux204LightWAt1892t2302Part9.paid2042
  · exact Aux204LightWAt1892t2302Part9.paid2044
  · exact Aux204LightWAt1892t2302Part9.paid2046
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part9.paid2048
  · exact Aux204LightWAt1892t2302Part9.paid2050
  · exact Aux204LightWAt1892t2302Part10.paid2052
  · exact Aux204LightWAt1892t2302Part10.paid2054
  · exact Aux204LightWAt1892t2302Part10.paid2056
  · exact Aux204LightWAt1892t2302Part10.paid2058
  · exact Aux204LightWAt1892t2302Part10.paid2060
  · exact Aux204LightWAt1892t2302Part10.paid2062
  · exact Aux204LightWAt1892t2302Part10.paid2064
  · exact Aux204LightWAt1892t2302Part10.paid2066
  · exact Aux204LightWAt1892t2302Part11.paid2068
  · exact Aux204LightWAt1892t2302Part11.paid2070
  · exact Aux204LightWAt1892t2302Part11.paid2072
  · exact Aux204LightWAt1892t2302Part11.paid2074
  · exact Aux204LightWAt1892t2302Part11.paid2076
  · exact Aux204LightWAt1892t2302Part11.paid2078
  · exact Aux204LightWAt1892t2302Part11.paid2080
  · exact Aux204LightWAt1892t2302Part11.paid2082
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part12.paid2084
  · exact Aux204LightWAt1892t2302Part12.paid2086
  · exact Aux204LightWAt1892t2302Part12.paid2088
  · exact Aux204LightWAt1892t2302Part12.paid2090
  · exact Aux204LightWAt1892t2302Part12.paid2092
  · exact Aux204LightWAt1892t2302Part12.paid2094
  · exact Aux204LightWAt1892t2302Part12.paid2096
  · exact Aux204LightWAt1892t2302Part12.paid2098
  · exact Aux204LightWAt1892t2302Part13.paid2100
  · exact Aux204LightWAt1892t2302Part13.paid2102
  · exact Aux204LightWAt1892t2302Part13.paid2104
  · exact Aux204LightWAt1892t2302Part13.paid2106
  · exact Aux204LightWAt1892t2302Part13.paid2108
  · exact Aux204LightWAt1892t2302Part13.paid2110
  · exact Aux204LightWAt1892t2302Part13.paid2112
  · exact Aux204LightWAt1892t2302Part13.paid2114
  · exact Aux204LightWAt1892t2302Part14.paid2116
  · exact Aux204LightWAt1892t2302Part14.paid2118
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part14.paid2120
  · exact Aux204LightWAt1892t2302Part14.paid2122
  · exact Aux204LightWAt1892t2302Part14.paid2124
  · exact Aux204LightWAt1892t2302Part14.paid2126
  · exact Aux204LightWAt1892t2302Part14.paid2128
  · exact Aux204LightWAt1892t2302Part14.paid2130
  · exact Aux204LightWAt1892t2302Part15.paid2132
  · exact Aux204LightWAt1892t2302Part15.paid2134
  · exact Aux204LightWAt1892t2302Part15.paid2136
  · exact Aux204LightWAt1892t2302Part15.paid2138
  · exact Aux204LightWAt1892t2302Part15.paid2140
  · exact Aux204LightWAt1892t2302Part15.paid2142
  · exact Aux204LightWAt1892t2302Part15.paid2144
  · exact Aux204LightWAt1892t2302Part15.paid2146
  · exact Aux204LightWAt1892t2302Part16.paid2148
  · exact Aux204LightWAt1892t2302Part16.paid2150
  · exact Aux204LightWAt1892t2302Part16.paid2152
  · exact Aux204LightWAt1892t2302Part16.paid2154
end ClosedCusp.Aux204Funding
end

-- SmoothPrices.MiddleAux.R204.Physical540
section
namespace ClosedCusp.Aux204Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part16.paid2156
  · exact Aux204LightWAt1892t2302Part16.paid2158
  · exact Aux204LightWAt1892t2302Part16.paid2160
  · exact Aux204LightWAt1892t2302Part16.paid2162
  · exact Aux204LightWAt1892t2302Part17.paid2164
  · exact Aux204LightWAt1892t2302Part17.paid2166
  · exact Aux204LightWAt1892t2302Part17.paid2168
  · exact Aux204LightWAt1892t2302Part17.paid2170
  · exact Aux204LightWAt1892t2302Part17.paid2172
  · exact Aux204LightWAt1892t2302Part17.paid2174
  · exact Aux204LightWAt1892t2302Part17.paid2176
  · exact Aux204LightWAt1892t2302Part17.paid2178
  · exact Aux204LightWAt1892t2302Part18.paid2180
  · exact Aux204LightWAt1892t2302Part18.paid2182
  · exact Aux204LightWAt1892t2302Part18.paid2184
  · exact Aux204LightWAt1892t2302Part18.paid2186
  · exact Aux204LightWAt1892t2302Part18.paid2188
  · exact Aux204LightWAt1892t2302Part18.paid2190
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part18.paid2192
  · exact Aux204LightWAt1892t2302Part18.paid2194
  · exact Aux204LightWAt1892t2302Part19.paid2196
  · exact Aux204LightWAt1892t2302Part19.paid2198
  · exact Aux204LightWAt1892t2302Part19.paid2200
  · exact Aux204LightWAt1892t2302Part19.paid2202
  · exact Aux204LightWAt1892t2302Part19.paid2204
  · exact Aux204LightWAt1892t2302Part19.paid2206
  · exact Aux204LightWAt1892t2302Part19.paid2208
  · exact Aux204LightWAt1892t2302Part19.paid2210
  · exact Aux204LightWAt1892t2302Part20.paid2212
  · exact Aux204LightWAt1892t2302Part20.paid2214
  · exact Aux204LightWAt1892t2302Part20.paid2216
  · exact Aux204LightWAt1892t2302Part20.paid2218
  · exact Aux204LightWAt1892t2302Part20.paid2220
  · exact Aux204LightWAt1892t2302Part20.paid2222
  · exact Aux204LightWAt1892t2302Part20.paid2224
  · exact Aux204LightWAt1892t2302Part20.paid2226
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part21.paid2228
  · exact Aux204LightWAt1892t2302Part21.paid2230
  · exact Aux204LightWAt1892t2302Part21.paid2232
  · exact Aux204LightWAt1892t2302Part21.paid2234
  · exact Aux204LightWAt1892t2302Part21.paid2236
  · exact Aux204LightWAt1892t2302Part21.paid2238
  · exact Aux204LightWAt1892t2302Part21.paid2240
  · exact Aux204LightWAt1892t2302Part21.paid2242
  · exact Aux204LightWAt1892t2302Part22.paid2244
  · exact Aux204LightWAt1892t2302Part22.paid2246
  · exact Aux204LightWAt1892t2302Part22.paid2248
  · exact Aux204LightWAt1892t2302Part22.paid2250
  · exact Aux204LightWAt1892t2302Part22.paid2252
  · exact Aux204LightWAt1892t2302Part22.paid2254
  · exact Aux204LightWAt1892t2302Part22.paid2256
  · exact Aux204LightWAt1892t2302Part22.paid2258
  · exact Aux204LightWAt1892t2302Part23.paid2260
  · exact Aux204LightWAt1892t2302Part23.paid2262
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part23.paid2264
  · exact Aux204LightWAt1892t2302Part23.paid2266
  · exact Aux204LightWAt1892t2302Part23.paid2268
  · exact Aux204LightWAt1892t2302Part23.paid2270
  · exact Aux204LightWAt1892t2302Part23.paid2272
  · exact Aux204LightWAt1892t2302Part23.paid2274
  · exact Aux204LightWAt1892t2302Part24.paid2276
  · exact Aux204LightWAt1892t2302Part24.paid2278
  · exact Aux204LightWAt1892t2302Part24.paid2280
  · exact Aux204LightWAt1892t2302Part24.paid2282
  · exact Aux204LightWAt1892t2302Part24.paid2284
  · exact Aux204LightWAt1892t2302Part24.paid2286
  · exact Aux204LightWAt1892t2302Part24.paid2288
  · exact Aux204LightWAt1892t2302Part24.paid2290
  · exact Aux204LightWAt1892t2302Part25.paid2292
  · exact Aux204LightWAt1892t2302Part25.paid2294
  · exact Aux204LightWAt1892t2302Part25.paid2296
  · exact Aux204LightWAt1892t2302Part25.paid2298
theorem block612 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 612 ≤ i) (hi : i < 614) :
    PrimeHeightJob Aux204.row Aux204.job (Aux204.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux204LightWAt1892t2302Part25.paid2300
  · exact Aux204LightWAt1892t2302Part25.paid2302
end ClosedCusp.Aux204Funding
end

-- SmoothPrices.MiddleAux.R204.Complete
section
namespace ClosedCusp.Aux204Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux204
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=614 := by decide +kernel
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
  Aux204.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding24.credit pe) (by decide +kernel) NativeFunding24.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (207:ℚ) at ht
  have e : 207=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux204Funding
namespace ClosedCusp.Aux204Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 204 205 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux204Funding
end
