import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U8To293
import Wheel.ShortShelves.U4
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1321921576403000000 237947000000 763254950000000
private def c2000g0Quotes : List (ℕ×ℕ) := [(64,43578),(64,43633),(30,43695),(37,43723),(17,43757),(46,43774),(1,43822),(51,43826),(7,43868),(14,43874),(36,43884),(0,43910)]
private def c2000g0 := absTableU 8 45946 c2000g0Quotes
private theorem c2000g0OK : p281.wheel.CapTable c2000g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45946 c2000g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g1 := [(371264,43925),(371472,43961),(371576,43981),(371912,44040),(372312,44106)]
private theorem c2000g1OK : p281.wheel.CapTable c2000g1 :=
  recover97 c2000g1 [(371264,43473),(371472,43509),(371576,43528),(371912,43586),(372312,43652)] [(430,624),(24,430),(37,430),(64,430),(90,430)] (by decide +kernel) (by decide +kernel)
private def c2000g2Quotes : List (ℕ×ℕ) := [(18,44137),(0,44159),(42,44160),(10,44202),(21,44215),(3,44222),(15,44228),(30,44244),(36,44267),(5,44294),(4,44299),(4,44306),(15,44313),(6,44329),(20,44335),(0,44355)]
private def c2000g2 := absTableU 8 46579 c2000g2Quotes
private theorem c2000g2OK : p281.wheel.CapTable c2000g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 46579 c2000g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g3Quotes : List (ℕ×ℕ) := [(40,44358),(10,44390),(5,44403),(2,44408),(2,44412),(34,44417),(14,44440),(22,44453),(9,44477),(0,44482),(19,44484),(8,44500),(40,44513),(5,44546),(11,44550),(0,44561)]
private def c2000g3 := absTableU 8 46825 c2000g3Quotes
private theorem c2000g3OK : p281.wheel.CapTable c2000g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 46825 c2000g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g4Quotes : List (ℕ×ℕ) := [(19,44570),(24,44582),(2,44599),(0,44604)]
private def c2000g4 := absTableU 8 47070 c2000g4Quotes
private theorem c2000g4OK : p281.wheel.CapTable c2000g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47070 c2000g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g5 := [(377480,44611),(377672,44651),(377816,44675),(378152,44734),(378224,44746)]
private theorem c2000g5OK : p281.wheel.CapTable c2000g5 :=
  recover97 c2000g5 [(377480,44153),(377672,44192),(377816,44216),(378152,44275),(378224,44287)] [(0,431),(29,431),(47,431),(70,431),(76,431)] (by decide +kernel) (by decide +kernel)
private def c2000g6Quotes : List (ℕ×ℕ) := [(1,44794),(3,44796),(2,44799),(22,44803),(9,44826),(18,44836),(15,44859),(4,44877),(12,44883),(1,44898),(16,44901),(6,44916),(4,44923),(10,44931),(10,44942),(0,44946)]
private def c2000g6 := absTableU 8 47331 c2000g6Quotes
private theorem c2000g6OK : p281.wheel.CapTable c2000g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47331 c2000g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g7Quotes : List (ℕ×ℕ) := [(8,44960),(3,44967),(20,44972),(8,44988),(18,45001),(11,45016),(3,45023),(14,45029),(2,45043),(15,45047),(3,45063),(22,45067),(2,45085),(1,45086),(8,45089),(0,45095)]
private def c2000g7 := absTableU 8 47496 c2000g7Quotes
private theorem c2000g7OK : p281.wheel.CapTable c2000g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47496 c2000g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g8Quotes : List (ℕ×ℕ) := [(29,45110),(0,45132),(1,45134),(10,45138),(10,45147),(9,45161),(11,45167),(4,45175),(6,45184),(5,45190),(15,45195),(2,45209),(1,45213),(0,45216),(6,45218),(0,45225)]
private def c2000g8 := absTableU 8 47661 c2000g8Quotes
private theorem c2000g8OK : p281.wheel.CapTable c2000g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47661 c2000g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g9Quotes : List (ℕ×ℕ) := [(3,45237),(18,45243),(2,45256),(0,45259)]
private def c2000g9 := absTableU 8 47808 c2000g9Quotes
private theorem c2000g9OK : p281.wheel.CapTable c2000g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47808 c2000g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g10 := [(383504,45266),(383576,45273),(383704,45301),(383808,45319),(383880,45331),(384176,45383),(384232,45394),(384320,45409),(384440,45428),(384520,45442),(384632,45460)]
private theorem c2000g10OK : p281.wheel.CapTable c2000g10 :=
  recover97 c2000g10 [(383504,44801),(383576,44808),(383704,44836),(383808,44853),(383880,44865),(384176,44917),(384232,44928),(384320,44943),(384440,44962),(384520,44976),(384632,44994)] [(432,624),(2,432),(23,432),(35,432),(45,432),(66,432),(70,432),(77,432),(84,432),(88,432),(94,432)] (by decide +kernel) (by decide +kernel)
private def c2000g11Quotes : List (ℕ×ℕ) := [(3,45478),(16,45483),(1,45497),(2,45500),(9,45505),(16,45514),(5,45523),(7,45529),(21,45537),(30,45551),(8,45580),(14,45587),(10,45599),(20,45608),(3,45623),(0,45630)]
private def c2000g11 := absTableU 8 48094 c2000g11Quotes
private theorem c2000g11OK : p281.wheel.CapTable c2000g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48094 c2000g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g12Quotes : List (ℕ×ℕ) := [(12,45632),(3,45646),(17,45654),(4,45670),(3,45673),(14,45676),(7,45687),(7,45699),(2,45708),(24,45712),(3,45725),(7,45729),(2,45740),(2,45742),(11,45745),(0,45759)]
private def c2000g12 := absTableU 8 48275 c2000g12Quotes
private theorem c2000g12OK : p281.wheel.CapTable c2000g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48275 c2000g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g13Quotes : List (ℕ×ℕ) := [(16,45769),(2,45786),(5,45789),(3,45791),(5,45798),(13,45800),(4,45812),(6,45818),(10,45828),(22,45836),(6,45844),(0,45851),(7,45853),(2,45862),(9,45868),(0,45881)]
private def c2000g13 := absTableU 8 48418 c2000g13Quotes
private theorem c2000g13OK : p281.wheel.CapTable c2000g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48418 c2000g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g14Quotes : List (ℕ×ℕ) := [(11,45887),(0,45902),(21,45903),(2,45918),(7,45920),(0,45926),(0,45928)]
private def c2000g14 := absTableU 8 48557 c2000g14Quotes
private theorem c2000g14OK : p281.wheel.CapTable c2000g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48557 c2000g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g15 := [(389560,45947),(389616,45953),(389672,45965),(389696,45970),(389952,46016),(390128,46047)]
private theorem c2000g15OK : p281.wheel.CapTable c2000g15 :=
  recover97 c2000g15 [(389560,45474),(389616,45480),(389672,45492),(389696,45497),(389952,45543),(390128,45574)] [(433,624),(1,433),(13,433),(18,433),(49,433),(58,433)] (by decide +kernel) (by decide +kernel)
private def c2000g16Quotes : List (ℕ×ℕ) := [(8,46100),(15,46110),(11,46125),(13,46137),(3,46151),(39,46157),(11,46189),(3,46197),(7,46201),(30,46207),(5,46239),(4,46244),(0,46254),(4,46256),(23,46264),(0,46276)]
private def c2000g16 := absTableU 8 48808 c2000g16Quotes
private theorem c2000g16OK : p281.wheel.CapTable c2000g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48808 c2000g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g17Quotes : List (ℕ×ℕ) := [(0,46290),(17,46292),(7,46305),(10,46307),(27,46317),(20,46344),(7,46365),(1,46371),(2,46374),(12,46375),(42,46395),(1,46426),(12,46429),(33,46440),(2,46461),(0,46467)]
private def c2000g17 := absTableU 8 49014 c2000g17Quotes
private theorem c2000g17OK : p281.wheel.CapTable c2000g17 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49014 c2000g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g18Quotes : List (ℕ×ℕ) := [(32,46496),(32,46522),(5,46548),(19,46556),(16,46566),(14,46584),(7,46602),(13,46608),(0,46623)]
private def c2000g18 := absTableU 8 49246 c2000g18Quotes
private theorem c2000g18OK : p281.wheel.CapTable c2000g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49246 c2000g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g19 := [(395672,46635),(396000,46670),(396216,46710),(396320,46726),(396432,46746),(396552,46766),(396592,46774)]
private theorem c2000g19OK : p281.wheel.CapTable c2000g19 :=
  recover97 c2000g19 [(395672,46154),(396000,46189),(396216,46229),(396320,46245),(396432,46265),(396552,46285),(396592,46293)] [(434,624),(23,434),(50,434),(54,434),(63,434),(72,434),(75,434)] (by decide +kernel) (by decide +kernel)
private def c2000g20Quotes : List (ℕ×ℕ) := [(4,46817),(24,46826),(10,46846),(29,46853),(30,46885),(4,46912),(15,46923),(46,46934),(1,46971),(23,46974),(26,46993),(30,47019),(15,47049),(15,47060),(24,47079),(0,47101)]
private def c2000g20 := absTableU 8 49611 c2000g20Quotes
private theorem c2000g20OK : p281.wheel.CapTable c2000g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49611 c2000g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g21Quotes : List (ℕ×ℕ) := [(4,47113),(31,47119),(26,47138),(11,47167),(9,47178),(44,47192),(28,47219),(3,47247),(24,47250),(22,47277),(21,47295),(0,47315)]
private def c2000g21 := absTableU 8 49936 c2000g21Quotes
private theorem c2000g21OK : p281.wheel.CapTable c2000g21 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49936 c2000g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g22 := [(401984,47334),(402224,47348),(402512,47401),(402672,47429),(402816,47456),(403088,47500)]
private theorem c2000g22OK : p281.wheel.CapTable c2000g22 :=
  recover97 c2000g22 [(401984,46846),(402224,46860),(402512,46912),(402672,46940),(402816,46967),(403088,47012)] [(435,624),(9,435),(47,435),(56,435),(67,435),(86,435)] (by decide +kernel) (by decide +kernel)
private def c2000g23Quotes : List (ℕ×ℕ) := [(55,47540),(19,47583),(13,47600),(17,47612),(10,47628),(51,47645),(97,47684),(99,47761),(8,47843),(89,47855),(0,47929)]
private def c2000g23 := absTableU 8 50419 c2000g23Quotes
private theorem c2000g23OK : p281.wheel.CapTable c2000g23 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50419 c2000g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g24 := [(408536,48032),(408776,48078),(408920,48112)]
private theorem c2000g24OK : p281.wheel.CapTable c2000g24 :=
  recover97 c2000g24 [(408536,47536),(408776,47582),(408920,47616)] [(1,436),(35,436),(51,436)] (by decide +kernel) (by decide +kernel)
private def c2000g25Quotes : List (ℕ×ℕ) := [(18,48331),(12,48347),(237,48361),(20,48557),(25,48589),(0,48613)]
private def c2000g25 := absTableU 8 51351 c2000g25Quotes
private theorem c2000g25OK : p281.wheel.CapTable c2000g25 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51351 c2000g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2000g26 := [(415240,48793),(415520,48843),(415552,48848)]
private theorem c2000g26OK : p281.wheel.CapTable c2000g26 :=
  recover97 c2000g26 [(415240,48290),(415520,48340),(415552,48345)] [(27,437),(53,437),(56,437)] (by decide +kernel) (by decide +kernel)
private def c2000g27Quotes : List (ℕ×ℕ) := [(118,49081),(0,49187)]
private def c2000g27 := absTableU 8 52203 c2000g27Quotes
private theorem c2000g27OK : p281.wheel.CapTable c2000g27 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52203 c2000g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box2000 := ((((c2000g0 ++ (c2000g1 ++ c2000g2)) ++ ((c2000g3 ++ c2000g4) ++ (c2000g5 ++ c2000g6))) ++ ((c2000g7 ++ (c2000g8 ++ c2000g9)) ++ ((c2000g10 ++ c2000g11) ++ (c2000g12 ++ c2000g13)))) ++ (((c2000g14 ++ (c2000g15 ++ c2000g16)) ++ ((c2000g17 ++ c2000g18) ++ (c2000g19 ++ c2000g20))) ++ ((c2000g21 ++ (c2000g22 ++ c2000g23)) ++ ((c2000g24 ++ c2000g25) ++ (c2000g26 ++ c2000g27)))))
theorem paid2000 : PrimeHeightJob row job step2000 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2000g0OK (PhysicalCap.append c2000g1OK c2000g2OK)) (PhysicalCap.append (PhysicalCap.append c2000g3OK c2000g4OK) (PhysicalCap.append c2000g5OK c2000g6OK))) (PhysicalCap.append (PhysicalCap.append c2000g7OK (PhysicalCap.append c2000g8OK c2000g9OK)) (PhysicalCap.append (PhysicalCap.append c2000g10OK c2000g11OK) (PhysicalCap.append c2000g12OK c2000g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2000g14OK (PhysicalCap.append c2000g15OK c2000g16OK)) (PhysicalCap.append (PhysicalCap.append c2000g17OK c2000g18OK) (PhysicalCap.append c2000g19OK c2000g20OK))) (PhysicalCap.append (PhysicalCap.append c2000g21OK (PhysicalCap.append c2000g22OK c2000g23OK)) (PhysicalCap.append (PhysicalCap.append c2000g24OK c2000g25OK) (PhysicalCap.append c2000g26OK c2000g27OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2000 rfl (by decide +kernel) (by decide +kernel)
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1320009248823000000 237403000000 762672836000000
private def c2002g0Quotes : List (ℕ×ℕ) := [(47,40710),(0,40745)]
private def c2002g0 := absTableU 8 42684 c2002g0Quotes
private theorem c2002g0OK : p281.wheel.CapTable c2002g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 42684 c2002g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g1 := [(342768,40769),(343280,40828),(343880,40935),(344016,40957),(344224,40989)]
private theorem c2002g1OK : p281.wheel.CapTable c2002g1 :=
  recover97 c2002g1 [(342768,40350),(343280,40408),(343880,40514),(344016,40536),(344224,40568)] [(425,624),(40,425),(85,425),(92,425),(101,425)] (by decide +kernel) (by decide +kernel)
private def c2002g2Quotes : List (ℕ×ℕ) := [(10,41025),(27,41032),(12,41062),(40,41080),(21,41114),(25,41127),(32,41155),(1,41189),(9,41192),(47,41201),(0,41244),(4,41246),(23,41250),(0,41268),(14,41270),(0,41284)]
private def c2002g2 := absTableU 8 43059 c2002g2Quotes
private theorem c2002g2OK : p281.wheel.CapTable c2002g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43059 c2002g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g3Quotes : List (ℕ×ℕ) := [(7,41291),(24,41302),(18,41323),(0,41340),(14,41342),(4,41356),(0,41360)]
private def c2002g3 := absTableU 8 43345 c2002g3Quotes
private theorem c2002g3OK : p281.wheel.CapTable c2002g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43345 c2002g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g4 := [(348152,41381),(348464,41398),(348480,41402),(348568,41418),(348664,41437),(348888,41477),(349024,41499),(349320,41549),(349608,41597)]
private theorem c2002g4OK : p281.wheel.CapTable c2002g4 :=
  recover97 c2002g4 [(348152,40955),(348464,40972),(348480,40976),(348568,40992),(348664,41010),(348888,41049),(349024,41071),(349320,41121),(349608,41169)] [(426,624),(12,426),(15,426),(25,426),(37,426),(55,426),(66,426),(86,426),(100,426)] (by decide +kernel) (by decide +kernel)
private def c2002g5Quotes : List (ℕ×ℕ) := [(25,41620),(11,41644),(2,41658),(14,41662),(20,41680),(0,41691),(38,41693),(5,41728),(3,41730),(10,41732),(37,41742),(30,41765),(3,41797),(0,41799),(4,41801),(0,41808)]
private def c2002g5 := absTableU 8 43726 c2002g5Quotes
private theorem c2002g5OK : p281.wheel.CapTable c2002g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43726 c2002g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g6Quotes : List (ℕ×ℕ) := [(10,41824),(32,41840),(17,41869),(0,41881),(12,41882),(34,41897),(2,41930),(7,41935),(5,41937),(12,41943),(18,41953),(8,41966),(11,41976),(0,41990)]
private def c2002g6 := absTableU 8 43964 c2002g6Quotes
private theorem c2002g6OK : p281.wheel.CapTable c2002g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43964 c2002g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g7 := [(353920,42000),(354104,42029),(354176,42042),(354440,42088),(354600,42115),(354752,42142),(354800,42151),(355040,42190),(355200,42218),(355248,42227),(355320,42235)]
private theorem c2002g7OK : p281.wheel.CapTable c2002g7 :=
  recover97 c2002g7 [(353920,41567),(354104,41596),(354176,41609),(354440,41655),(354600,41682),(354752,41709),(354800,41718),(355040,41756),(355200,41783),(355248,41792),(355320,41800)] [(427,624),(22,427),(28,427),(52,427),(65,427),(77,427),(80,427),(93,427),(100,427),(103,427),(105,427)] (by decide +kernel) (by decide +kernel)
private def c2002g8Quotes : List (ℕ×ℕ) := [(12,42249),(23,42263),(0,42276),(31,42279),(6,42309),(23,42314),(9,42325),(10,42338),(6,42349),(0,42351),(3,42352),(30,42357),(0,42387),(15,42390),(3,42403),(0,42408)]
private def c2002g8 := absTableU 8 44431 c2002g8Quotes
private theorem c2002g8OK : p281.wheel.CapTable c2002g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 44431 c2002g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g9Quotes : List (ℕ×ℕ) := [(2,42425),(18,42430),(3,42448),(9,42451),(1,42461),(12,42463),(13,42480),(3,42490),(0,42495),(12,42498),(8,42504),(21,42511),(4,42527),(2,42536),(6,42540),(0,42546)]
private def c2002g9 := absTableU 8 44635 c2002g9Quotes
private theorem c2002g9OK : p281.wheel.CapTable c2002g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 44635 c2002g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g10Quotes : List (ℕ×ℕ) := [(3,42562),(2,42564),(21,42568),(19,42588),(8,42608),(4,42616),(14,42620),(2,42629),(0,42631)]
private def c2002g10 := absTableU 8 44783 c2002g10Quotes
private theorem c2002g10OK : p281.wheel.CapTable c2002g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 44783 c2002g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g11 := [(359568,42641),(359592,42646),(359744,42676),(359800,42685),(359896,42701),(360008,42723),(360072,42734),(360120,42741),(360216,42759),(360296,42771),(360304,42774),(360488,42803)]
private theorem c2002g11OK : p281.wheel.CapTable c2002g11 :=
  recover97 c2002g11 [(359568,42201),(359592,42206),(359744,42236),(359800,42245),(359896,42261),(360008,42283),(360072,42294),(360120,42301),(360216,42319),(360296,42331),(360304,42334),(360488,42362)] [(4,428),(9,428),(29,428),(36,428),(49,428),(53,428),(58,428),(62,428),(70,428),(76,428),(77,428),(87,428)] (by decide +kernel) (by decide +kernel)
private def c2002g12Quotes : List (ℕ×ℕ) := [(1,42819),(0,42821),(6,42823),(6,42828),(7,42833),(13,42840),(0,42854),(8,42855),(35,42858),(13,42883),(2,42898),(24,42904),(2,42926),(3,42931),(18,42933),(0,42955)]
private def c2002g12 := absTableU 8 45078 c2002g12Quotes
private theorem c2002g12OK : p281.wheel.CapTable c2002g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45078 c2002g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g13Quotes : List (ℕ×ℕ) := [(0,42965),(4,42967),(16,42975),(1,42985),(12,42989),(42,43002),(5,43030),(6,43038),(4,43044),(6,43051),(13,43056),(13,43070),(27,43084),(33,43107),(2,43128),(0,43129)]
private def c2002g13 := absTableU 8 45243 c2002g13Quotes
private theorem c2002g13OK : p281.wheel.CapTable c2002g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45243 c2002g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g14Quotes : List (ℕ×ℕ) := [(20,43141),(1,43165),(35,43168),(16,43190),(13,43212),(0,43226),(14,43228),(0,43241)]
private def c2002g14 := absTableU 8 45459 c2002g14Quotes
private theorem c2002g14OK : p281.wheel.CapTable c2002g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45459 c2002g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g15 := [(365192,43252),(365216,43257),(365360,43287),(365472,43305),(365688,43347),(365776,43362),(365952,43391),(366064,43410),(366128,43420)]
private theorem c2002g15OK : p281.wheel.CapTable c2002g15 :=
  recover97 c2002g15 [(365192,42807),(365216,42812),(365360,42842),(365472,42860),(365688,42900),(365776,42915),(365952,42944),(366064,42963),(366128,42973)] [(429,624),(0,429),(23,429),(36,429),(54,429),(61,429),(75,429),(82,429),(86,429)] (by decide +kernel) (by decide +kernel)
private def c2002g16Quotes : List (ℕ×ℕ) := [(61,43444),(12,43498),(7,43512),(8,43523),(19,43527),(24,43543),(25,43569),(11,43591),(32,43603),(33,43630),(25,43663),(10,43687),(1,43699),(5,43701),(34,43707),(0,43738)]
private def c2002g16 := absTableU 8 45800 c2002g16Quotes
private theorem c2002g16OK : p281.wheel.CapTable c2002g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45800 c2002g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g17Quotes : List (ℕ×ℕ) := [(24,43785),(4,43811),(11,43817),(2,43835),(38,43837),(33,43862),(31,43890),(0,43915)]
private def c2002g17 := absTableU 8 46177 c2002g17Quotes
private theorem c2002g17OK : p281.wheel.CapTable c2002g17 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 46177 c2002g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g18 := [(371296,43925),(371352,43937),(371392,43946),(371592,43983),(371672,43997),(371880,44035)]
private theorem c2002g18OK : p281.wheel.CapTable c2002g18 :=
  recover97 c2002g18 [(371296,43473),(371352,43485),(371392,43494),(371592,43530),(371672,43544),(371880,43581)] [(430,624),(7,430),(16,430),(39,430),(50,430),(61,430)] (by decide +kernel) (by decide +kernel)
private def c2002g19Quotes : List (ℕ×ℕ) := [(26,44121),(55,44139),(10,44194),(25,44207),(29,44220),(17,44250),(32,44262),(13,44289),(21,44299),(16,44325),(52,44340),(19,44388),(19,44407),(76,44426),(18,44491),(0,44503)]
private def c2002g19 := absTableU 8 46554 c2002g19Quotes
private theorem c2002g19OK : p281.wheel.CapTable c2002g19 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 46554 c2002g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g20Quotes : List (ℕ×ℕ) := [(38,44540),(0,44574)]
private def c2002g20 := absTableU 8 47036 c2002g20Quotes
private theorem c2002g20OK : p281.wheel.CapTable c2002g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47036 c2002g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g21 := [(377584,44633),(377840,44678),(378080,44722)]
private theorem c2002g21OK : p281.wheel.CapTable c2002g21 :=
  recover97 c2002g21 [(377584,44174),(377840,44219),(378080,44263)] [(21,431),(50,431),(65,431)] (by decide +kernel) (by decide +kernel)
private def c2002g22Quotes : List (ℕ×ℕ) := [(1,44890),(88,44894),(99,44971),(19,45063),(27,45079),(34,45107),(75,45132),(56,45206),(0,45250)]
private def c2002g22 := absTableU 8 47417 c2002g22Quotes
private theorem c2002g22OK : p281.wheel.CapTable c2002g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 47417 c2002g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2002g23 := [(383320,45266),(384448,45431)]
private theorem c2002g23OK : p281.wheel.CapTable c2002g23 :=
  recover97 c2002g23 [(383320,44801),(384448,44965)] [(432,624),(85,432)] (by decide +kernel) (by decide +kernel)
private def c2002g24Quotes : List (ℕ×ℕ) := [(183,45520),(66,45676),(216,45734),(6,45926),(0,45934)]
private def c2002g24 := absTableU 8 48135 c2002g24Quotes
private theorem c2002g24OK : p281.wheel.CapTable c2002g24 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 48135 c2002g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box2002 := ((((c2002g0 ++ (c2002g1 ++ c2002g2)) ++ (c2002g3 ++ (c2002g4 ++ c2002g5))) ++ ((c2002g6 ++ (c2002g7 ++ c2002g8)) ++ (c2002g9 ++ (c2002g10 ++ c2002g11)))) ++ (((c2002g12 ++ (c2002g13 ++ c2002g14)) ++ (c2002g15 ++ (c2002g16 ++ c2002g17))) ++ ((c2002g18 ++ (c2002g19 ++ c2002g20)) ++ ((c2002g21 ++ c2002g22) ++ (c2002g23 ++ c2002g24)))))
theorem paid2002 : PrimeHeightJob row job step2002 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2002g0OK (PhysicalCap.append c2002g1OK c2002g2OK)) (PhysicalCap.append c2002g3OK (PhysicalCap.append c2002g4OK c2002g5OK))) (PhysicalCap.append (PhysicalCap.append c2002g6OK (PhysicalCap.append c2002g7OK c2002g8OK)) (PhysicalCap.append c2002g9OK (PhysicalCap.append c2002g10OK c2002g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2002g12OK (PhysicalCap.append c2002g13OK c2002g14OK)) (PhysicalCap.append c2002g15OK (PhysicalCap.append c2002g16OK c2002g17OK))) (PhysicalCap.append (PhysicalCap.append c2002g18OK (PhysicalCap.append c2002g19OK c2002g20OK)) (PhysicalCap.append (PhysicalCap.append c2002g21OK c2002g22OK) (PhysicalCap.append c2002g23OK c2002g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2002 rfl (by decide +kernel) (by decide +kernel)
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1317459492191000000 236861000000 762091610000000
private def c2004g0 := [(317592,38012),(317880,38058)]
private theorem c2004g0OK : p281.wheel.CapTable c2004g0 :=
  recover97 c2004g0 [(317592,37621),(317880,37666)] [(80,420),(95,420)] (by decide +kernel) (by decide +kernel)
private def c2004g1Quotes : List (ℕ×ℕ) := [(29,38109),(18,38137),(22,38150),(39,38166),(17,38196),(39,38208),(7,38257),(37,38263),(15,38298),(2,38308),(19,38313),(22,38334),(13,38361),(2,38372),(9,38375),(0,38388)]
private def c2004g1 := absTableU 8 39777 c2004g1Quotes
private theorem c2004g1OK : p281.wheel.CapTable c2004g1 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 39777 c2004g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g2Quotes : List (ℕ×ℕ) := [(0,38404),(1,38406),(0,38408)]
private def c2004g2 := absTableU 8 40100 c2004g2Quotes
private theorem c2004g2OK : p281.wheel.CapTable c2004g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 40100 c2004g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g3 := [(321704,38413),(322256,38514),(322296,38522),(322432,38545),(322592,38573),(322768,38600),(322872,38617),(322960,38632),(322984,38635)]
private theorem c2004g3OK : p281.wheel.CapTable c2004g3 :=
  recover97 c2004g3 [(321704,38016),(322256,38116),(322296,38124),(322432,38147),(322592,38175),(322768,38202),(322872,38219),(322960,38234),(322984,38237)] [(421,624),(58,421),(61,421),(72,421),(83,421),(92,421),(97,421),(101,421),(102,421)] (by decide +kernel) (by decide +kernel)
private def c2004g4Quotes : List (ℕ×ℕ) := [(7,38641),(14,38650),(34,38665),(2,38690),(5,38692),(39,38696),(8,38730),(17,38738),(21,38752),(3,38767),(2,38773),(20,38779),(20,38792),(11,38809),(0,38822),(0,38823)]
private def c2004g4 := absTableU 8 40379 c2004g4Quotes
private theorem c2004g4OK : p281.wheel.CapTable c2004g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 40379 c2004g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g5Quotes : List (ℕ×ℕ) := [(19,38833),(3,38856),(11,38859),(5,38872),(17,38879),(4,38894),(1,38898),(21,38901),(3,38922),(3,38924),(2,38925),(9,38929),(19,38940),(7,38960),(4,38969),(0,38976)]
private def c2004g5 := absTableU 8 40607 c2004g5Quotes
private theorem c2004g5OK : p281.wheel.CapTable c2004g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 40607 c2004g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g6Quotes : List (ℕ×ℕ) := [(5,38983),(3,38985),(1,38990),(13,38991),(0,39007)]
private def c2004g6 := absTableU 8 40762 c2004g6Quotes
private theorem c2004g6OK : p281.wheel.CapTable c2004g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 40762 c2004g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g7 := [(327016,39010),(327184,39027),(327256,39045),(327304,39051),(327544,39096),(327656,39112),(327840,39142),(327880,39150),(327888,39151),(327976,39165),(328104,39185),(328128,39192),(328152,39195),(328280,39216)]
private theorem c2004g7OK : p281.wheel.CapTable c2004g7 :=
  recover97 c2004g7 [(327016,38607),(327184,38624),(327256,38642),(327304,38648),(327544,38693),(327656,38709),(327840,38740),(327880,38748),(327888,38749),(327976,38763),(328104,38783),(328128,38790),(328152,38793),(328280,38813)] [(422,624),(12,422),(23,422),(27,422),(51,422),(59,422),(73,422),(76,422),(77,422),(82,422),(89,422),(90,422),(92,422),(98,422)] (by decide +kernel) (by decide +kernel)
private def c2004g8Quotes : List (ℕ×ℕ) := [(12,39228),(25,39239),(9,39262),(3,39276),(1,39278),(9,39281),(14,39292),(8,39304),(11,39311),(5,39323),(4,39330),(9,39335),(17,39350),(15,39355),(13,39373),(0,39382)]
private def c2004g8 := absTableU 8 41046 c2004g8Quotes
private theorem c2004g8OK : p281.wheel.CapTable c2004g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41046 c2004g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g9Quotes : List (ℕ×ℕ) := [(1,39384),(26,39386),(12,39407),(2,39417),(8,39419),(3,39425),(6,39427),(26,39433),(7,39452),(14,39460),(10,39469),(2,39485),(22,39490),(0,39513),(0,39515),(0,39517)]
private def c2004g9 := absTableU 8 41218 c2004g9Quotes
private theorem c2004g9OK : p281.wheel.CapTable c2004g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41218 c2004g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g10Quotes : List (ℕ×ℕ) := [(6,39535),(18,39540),(9,39550),(2,39554),(2,39559),(0,39562),(33,39564),(0,39596)]
private def c2004g10 := absTableU 8 41389 c2004g10Quotes
private theorem c2004g10OK : p281.wheel.CapTable c2004g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41389 c2004g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g11 := [(332472,39604),(332528,39617),(332576,39627),(332608,39639),(332656,39642),(332728,39655),(332768,39662),(333144,39729),(333184,39736),(333480,39784),(333560,39798),(333600,39805),(333664,39815),(333760,39830),(333776,39834),(333824,39842)]
private theorem c2004g11OK : p281.wheel.CapTable c2004g11 :=
  recover97 c2004g11 [(332472,39195),(332528,39208),(332576,39218),(332608,39230),(332656,39233),(332728,39246),(332768,39253),(333144,39319),(333184,39326),(333480,39374),(333560,39388),(333600,39395),(333664,39405),(333760,39420),(333776,39424),(333824,39432)] [(423,624),(8,423),(18,423),(22,423),(26,423),(34,423),(40,423),(69,423),(72,423),(90,423),(94,423),(96,423),(99,423),(103,423),(104,423),(106,423)] (by decide +kernel) (by decide +kernel)
private def c2004g12 := [(333864,39847)]
private theorem c2004g12OK : p281.wheel.CapTable c2004g12 :=
  recover97 c2004g12 [(333864,39437)] [(107,423)] (by decide +kernel) (by decide +kernel)
private def c2004g13Quotes : List (ℕ×ℕ) := [(4,39853),(20,39858),(1,39865),(17,39870),(8,39886),(12,39895),(20,39911),(6,39922),(0,39926),(21,39928),(2,39947),(2,39950),(7,39955),(11,39963),(5,39973),(0,39980)]
private def c2004g13 := absTableU 8 41738 c2004g13Quotes
private theorem c2004g13OK : p281.wheel.CapTable c2004g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41738 c2004g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g14Quotes : List (ℕ×ℕ) := [(3,39985),(11,39989),(4,39997),(21,40000),(14,40019),(5,40035),(3,40040),(13,40045),(4,40054),(3,40058),(1,40065),(15,40069),(10,40082),(0,40091),(5,40094),(0,40100)]
private def c2004g14 := absTableU 8 41892 c2004g14Quotes
private theorem c2004g14OK : p281.wheel.CapTable c2004g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41892 c2004g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g15Quotes : List (ℕ×ℕ) := [(4,40116),(16,40120),(1,40137),(17,40140),(7,40150),(4,40159),(14,40166),(6,40179),(0,40185)]
private def c2004g15 := absTableU 8 42040 c2004g15Quotes
private theorem c2004g15OK : p281.wheel.CapTable c2004g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 42040 c2004g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g16 := [(337656,40190),(337816,40215),(337856,40225),(337976,40247),(338040,40257),(338280,40300),(338376,40317),(338592,40352),(338608,40355),(338808,40387)]
private theorem c2004g16OK : p281.wheel.CapTable c2004g16 :=
  recover97 c2004g16 [(337656,39775),(337816,39800),(337856,39810),(337976,39831),(338040,39841),(338280,39884),(338376,39901),(338592,39936),(338608,39939),(338808,39971)] [(424,624),(20,424),(23,424),(38,424),(47,424),(62,424),(69,424),(84,424),(85,424),(95,424)] (by decide +kernel) (by decide +kernel)
private def c2004g17Quotes : List (ℕ×ℕ) := [(23,40422),(8,40442),(10,40451),(23,40465),(20,40490),(4,40512),(12,40519),(11,40531),(16,40548),(9,40559),(0,40567),(3,40569),(22,40580),(16,40591),(6,40606),(0,40611)]
private def c2004g17 := absTableU 8 42379 c2004g17Quotes
private theorem c2004g17OK : p281.wheel.CapTable c2004g17 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 42379 c2004g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g18Quotes : List (ℕ×ℕ) := [(22,40620),(2,40638),(16,40642),(7,40659),(6,40662),(11,40674),(1,40683),(2,40687),(5,40689),(22,40697),(4,40714),(23,40717),(3,40734),(18,40742),(0,40751)]
private def c2004g18 := absTableU 8 42591 c2004g18Quotes
private theorem c2004g18OK : p281.wheel.CapTable c2004g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 42591 c2004g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g19 := [(342808,40769),(343016,40778),(343024,40781),(343232,40820),(343280,40828),(343440,40859),(343632,40892),(343992,40950),(344088,40967),(344160,40979),(344320,41004),(344368,41013)]
private theorem c2004g19OK : p281.wheel.CapTable c2004g19 :=
  recover97 c2004g19 [(342808,40350),(343016,40358),(343024,40361),(343232,40400),(343280,40408),(343440,40438),(343632,40471),(343992,40529),(344088,40546),(344160,40558),(344320,40583),(344368,40592)] [(425,624),(3,425),(6,425),(33,425),(40,425),(52,425),(68,425),(90,425),(95,425),(98,425),(105,425),(107,425)] (by decide +kernel) (by decide +kernel)
private def c2004g20Quotes : List (ℕ×ℕ) := [(20,41020),(45,41036),(17,41094),(6,41103),(54,41112),(13,41153),(9,41172),(45,41180),(48,41217),(19,41263),(9,41283),(43,41296),(10,41335),(21,41344),(0,41367)]
private def c2004g20 := absTableU 8 43052 c2004g20Quotes
private theorem c2004g20OK : p281.wheel.CapTable c2004g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43052 c2004g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g21 := [(348416,41388),(348512,41407),(348592,41424),(348616,41428),(348824,41469),(349000,41496),(349512,41583)]
private theorem c2004g21OK : p281.wheel.CapTable c2004g21 :=
  recover97 c2004g21 [(348416,40962),(348512,40981),(348592,40998),(348616,41002),(348824,41041),(349000,41068),(349512,41155)] [(1,426),(21,426),(28,426),(31,426),(51,426),(64,426),(96,426)] (by decide +kernel) (by decide +kernel)
private def c2004g22Quotes : List (ℕ×ℕ) := [(19,41638),(39,41662),(31,41695),(65,41723),(60,41770),(28,41825),(48,41856),(56,41900),(0,41951)]
private def c2004g22 := absTableU 8 43747 c2004g22Quotes
private theorem c2004g22OK : p281.wheel.CapTable c2004g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 43747 c2004g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g23 := [(353984,42004),(354416,42086)]
private theorem c2004g23OK : p281.wheel.CapTable c2004g23 :=
  recover97 c2004g23 [(353984,41571),(354416,41653)] [(427,624),(51,427)] (by decide +kernel) (by decide +kernel)
private def c2004g24Quotes : List (ℕ×ℕ) := [(40,42255),(57,42289),(46,42331),(96,42373),(89,42471),(12,42555),(25,42562),(0,42586)]
private def c2004g24 := absTableU 8 44437 c2004g24Quotes
private theorem c2004g24OK : p281.wheel.CapTable c2004g24 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 44437 c2004g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2004g25 := [(360032,42726)]
private theorem c2004g25OK : p281.wheel.CapTable c2004g25 :=
  recover97 c2004g25 [(360032,42286)] [(56,428)] (by decide +kernel) (by decide +kernel)
private def c2004g26Quotes : List (ℕ×ℕ) := [(0,42883)]
private def c2004g26 := absTableU 8 45162 c2004g26Quotes
private theorem c2004g26OK : p281.wheel.CapTable c2004g26 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 45162 c2004g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box2004 := ((((c2004g0 ++ (c2004g1 ++ c2004g2)) ++ (c2004g3 ++ (c2004g4 ++ c2004g5))) ++ ((c2004g6 ++ (c2004g7 ++ c2004g8)) ++ ((c2004g9 ++ c2004g10) ++ (c2004g11 ++ c2004g12)))) ++ (((c2004g13 ++ (c2004g14 ++ c2004g15)) ++ ((c2004g16 ++ c2004g17) ++ (c2004g18 ++ c2004g19))) ++ ((c2004g20 ++ (c2004g21 ++ c2004g22)) ++ ((c2004g23 ++ c2004g24) ++ (c2004g25 ++ c2004g26)))))
theorem paid2004 : PrimeHeightJob row job step2004 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2004g0OK (PhysicalCap.append c2004g1OK c2004g2OK)) (PhysicalCap.append c2004g3OK (PhysicalCap.append c2004g4OK c2004g5OK))) (PhysicalCap.append (PhysicalCap.append c2004g6OK (PhysicalCap.append c2004g7OK c2004g8OK)) (PhysicalCap.append (PhysicalCap.append c2004g9OK c2004g10OK) (PhysicalCap.append c2004g11OK c2004g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2004g13OK (PhysicalCap.append c2004g14OK c2004g15OK)) (PhysicalCap.append (PhysicalCap.append c2004g16OK c2004g17OK) (PhysicalCap.append c2004g18OK c2004g19OK))) (PhysicalCap.append (PhysicalCap.append c2004g20OK (PhysicalCap.append c2004g21OK c2004g22OK)) (PhysicalCap.append (PhysicalCap.append c2004g23OK c2004g24OK) (PhysicalCap.append c2004g25OK c2004g26OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2004 rfl (by decide +kernel) (by decide +kernel)
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1315562958653000000 236320000000 761511268000000
private def c2006g0Quotes : List (ℕ×ℕ) := [(48,35515),(51,35554),(0,35601)]
private def c2006g0 := absTableU 8 36877 c2006g0Quotes
private theorem c2006g0OK : p281.wheel.CapTable c2006g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36877 c2006g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g1 := [(296576,35618),(296856,35641),(297272,35716),(297368,35734),(297568,35769),(297808,35809),(298032,35845)]
private theorem c2006g1OK : p281.wheel.CapTable c2006g1 :=
  recover97 c2006g1 [(296576,35250),(296856,35273),(297272,35347),(297368,35365),(297568,35400),(297808,35439),(298032,35475)] [(416,624),(18,416),(57,416),(64,416),(79,416),(93,416),(103,416)] (by decide +kernel) (by decide +kernel)
private def c2006g2Quotes : List (ℕ×ℕ) := [(6,35880),(6,35887),(21,35891),(18,35922),(15,35936),(6,35950),(27,35959),(4,35978),(3,35984),(23,35989),(11,36006),(0,36022),(18,36023),(4,36039),(16,36046),(0,36061)]
private def c2006g2 := absTableU 8 37284 c2006g2Quotes
private theorem c2006g2OK : p281.wheel.CapTable c2006g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 37284 c2006g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g3Quotes : List (ℕ×ℕ) := [(18,36069),(3,36091),(9,36097),(6,36100),(8,36106),(22,36114),(1,36134),(2,36138),(0,36144)]
private def c2006g3 := absTableU 8 37488 c2006g3Quotes
private theorem c2006g3OK : p281.wheel.CapTable c2006g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 37488 c2006g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g4 := [(301464,36158),(301616,36182),(301720,36202),(302128,36273),(302264,36298),(302368,36315),(302440,36325),(302608,36355),(302664,36365)]
private theorem c2006g4OK : p281.wheel.CapTable c2006g4 :=
  recover97 c2006g4 [(301464,35784),(301616,35808),(301720,35828),(302128,35899),(302264,35923),(302368,35940),(302440,35950),(302608,35980),(302664,35990)] [(417,624),(19,417),(29,417),(65,417),(76,417),(82,417),(86,417),(95,417),(98,417)] (by decide +kernel) (by decide +kernel)
private def c2006g5Quotes : List (ℕ×ℕ) := [(5,36402),(22,36408),(2,36427),(19,36431),(15,36450),(6,36463),(0,36472),(0,36474),(16,36476),(10,36493),(13,36498),(31,36511),(0,36533),(10,36535),(3,36546),(0,36553)]
private def c2006g5 := absTableU 8 37864 c2006g5Quotes
private theorem c2006g5OK : p281.wheel.CapTable c2006g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 37864 c2006g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g6Quotes : List (ℕ×ℕ) := [(9,36557),(0,36567),(12,36569),(2,36578),(13,36584),(8,36592),(6,36599),(10,36606),(6,36617),(2,36622),(6,36624),(8,36631),(8,36645),(8,36649),(5,36660),(0,36664)]
private def c2006g6 := absTableU 8 38033 c2006g6Quotes
private theorem c2006g6OK : p281.wheel.CapTable c2006g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38033 c2006g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g7Quotes : List (ℕ×ℕ) := [(0,36669)]
private def c2006g7 := absTableU 8 38158 c2006g7Quotes
private theorem c2006g7OK : p281.wheel.CapTable c2006g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38158 c2006g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g8 := [(306184,36681),(306304,36691),(306328,36696),(306440,36718),(306528,36734),(306648,36761),(306744,36773),(307072,36829),(307088,36834),(307160,36846),(307256,36859),(307304,36869),(307440,36889),(307472,36897),(307616,36920)]
private theorem c2006g8OK : p281.wheel.CapTable c2006g8 :=
  recover97 c2006g8 [(306184,36303),(306304,36313),(306328,36318),(306440,36340),(306528,36355),(306648,36382),(306744,36394),(307072,36449),(307088,36454),(307160,36466),(307256,36479),(307304,36489),(307440,36509),(307472,36517),(307616,36540)] [(418,624),(5,418),(10,418),(25,418),(35,418),(50,418),(54,418),(79,418),(80,418),(84,418),(89,418),(92,418),(98,418),(100,418),(106,418)] (by decide +kernel) (by decide +kernel)
private def c2006g9Quotes : List (ℕ×ℕ) := [(0,36934)]
private def c2006g9 := absTableU 8 38461 c2006g9Quotes
private theorem c2006g9OK : p281.wheel.CapTable c2006g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38461 c2006g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g10 := [(307752,36945)]
private theorem c2006g10OK : p281.wheel.CapTable c2006g10 :=
  recover97 c2006g10 [(307752,36564)] [(111,418)] (by decide +kernel) (by decide +kernel)
private def c2006g11Quotes : List (ℕ×ℕ) := [(12,36946),(3,36955),(6,36961),(19,36966),(17,36982),(0,36993),(10,36995),(0,37008),(9,37010),(0,37018),(6,37019),(10,37029),(14,37036),(4,37045),(13,37048),(0,37065)]
private def c2006g11 := absTableU 8 38473 c2006g11Quotes
private theorem c2006g11OK : p281.wheel.CapTable c2006g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38473 c2006g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g12Quotes : List (ℕ×ℕ) := [(10,37074),(20,37076),(1,37094),(13,37098),(19,37109),(7,37127),(1,37139),(12,37143),(8,37148),(10,37160),(9,37169),(14,37180),(5,37192),(6,37197),(12,37205),(0,37216)]
private def c2006g12 := absTableU 8 38620 c2006g12Quotes
private theorem c2006g12OK : p281.wheel.CapTable c2006g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38620 c2006g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g13Quotes : List (ℕ×ℕ) := [(3,37217),(1,37222),(0,37224),(6,37226),(0,37236),(19,37240),(1,37256),(8,37258),(7,37267),(19,37275),(1,37287),(0,37290),(2,37292),(0,37294)]
private def c2006g13 := absTableU 8 38783 c2006g13Quotes
private theorem c2006g13OK : p281.wheel.CapTable c2006g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38783 c2006g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g14 := [(311720,37296),(311824,37319),(311848,37323),(312016,37354),(312272,37398),(312376,37417),(312552,37447),(312632,37460),(312816,37489),(312888,37502),(313024,37527),(313080,37535)]
private theorem c2006g14OK : p281.wheel.CapTable c2006g14 :=
  recover97 c2006g14 [(311720,36912),(311824,36935),(311848,36939),(312016,36970),(312272,37014),(312376,37033),(312552,37063),(312632,37076),(312816,37105),(312888,37118),(313024,37141),(313080,37149)] [(419,624),(18,419),(22,419),(40,419),(59,419),(68,419),(80,419),(85,419),(94,419),(98,419),(104,419),(106,419)] (by decide +kernel) (by decide +kernel)
private def c2006g15Quotes : List (ℕ×ℕ) := [(8,37558),(8,37566),(14,37575),(2,37590),(11,37598),(21,37605),(20,37623),(1,37639),(0,37641),(3,37644),(4,37647),(11,37655),(5,37668),(2,37672),(8,37677),(0,37687)]
private def c2006g15 := absTableU 8 39156 c2006g15Quotes
private theorem c2006g15OK : p281.wheel.CapTable c2006g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 39156 c2006g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g16Quotes : List (ℕ×ℕ) := [(8,37700),(0,37709),(4,37711),(8,37717),(32,37727),(4,37746),(2,37752),(10,37755),(4,37765),(23,37770),(14,37786),(10,37802),(2,37813),(20,37816),(6,37832),(0,37841)]
private def c2006g16 := absTableU 8 39304 c2006g16Quotes
private theorem c2006g16OK : p281.wheel.CapTable c2006g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 39304 c2006g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g17 := [(316768,37860),(316856,37880),(316904,37895),(316968,37901),(317120,37926),(317272,37954),(317488,37991),(317792,38046),(317872,38058),(317984,38076),(318096,38096)]
private theorem c2006g17OK : p281.wheel.CapTable c2006g17 :=
  recover97 c2006g17 [(316768,37470),(316856,37490),(316904,37505),(316968,37511),(317120,37536),(317272,37564),(317488,37601),(317792,37654),(317872,37666),(317984,37684),(318096,37703)] [(420,624),(15,420),(22,420),(28,420),(47,420),(56,420),(72,420),(91,420),(95,420),(100,420),(105,420)] (by decide +kernel) (by decide +kernel)
private def c2006g18Quotes : List (ℕ×ℕ) := [(0,38109),(22,38110),(35,38134),(51,38157),(19,38196),(4,38211),(4,38219),(18,38225),(52,38242),(7,38295),(29,38304),(5,38330),(7,38340),(17,38348),(41,38367),(0,38408)]
private def c2006g18 := absTableU 8 39777 c2006g18Quotes
private theorem c2006g18OK : p281.wheel.CapTable c2006g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 39777 c2006g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g19 := [(321632,38413),(322000,38470),(322280,38519),(322448,38547),(322800,38607),(322960,38632)]
private theorem c2006g19OK : p281.wheel.CapTable c2006g19 :=
  recover97 c2006g19 [(321632,38016),(322000,38072),(322280,38121),(322448,38149),(322800,38209),(322960,38234)] [(421,624),(38,421),(60,421),(73,421),(94,421),(101,421)] (by decide +kernel) (by decide +kernel)
private def c2006g20Quotes : List (ℕ×ℕ) := [(32,38661),(31,38683),(26,38715),(27,38737),(11,38755),(10,38764),(34,38779),(58,38805),(35,38866),(22,38898),(20,38920),(25,38938),(7,38964),(0,38976)]
private def c2006g20 := absTableU 8 40399 c2006g20Quotes
private theorem c2006g20OK : p281.wheel.CapTable c2006g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 40399 c2006g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g21 := [(327000,39010),(327408,39068),(327720,39122)]
private theorem c2006g21OK : p281.wheel.CapTable c2006g21 :=
  recover97 c2006g21 [(327000,38607),(327408,38665),(327720,38720)] [(422,624),(40,422),(64,422)] (by decide +kernel) (by decide +kernel)
private def c2006g22Quotes : List (ℕ×ℕ) := [(70,39259),(45,39331),(17,39371),(66,39384),(50,39437),(48,39473),(17,39530),(0,39548)]
private def c2006g22 := absTableU 8 41083 c2006g22Quotes
private theorem c2006g22OK : p281.wheel.CapTable c2006g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41083 c2006g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2006g23 := [(332136,39603),(333288,39755)]
private theorem c2006g23OK : p281.wheel.CapTable c2006g23 :=
  recover97 c2006g23 [(332136,39195),(333288,39345)] [(423,624),(79,423)] (by decide +kernel) (by decide +kernel)
private def c2006g24Quotes : List (ℕ×ℕ) := [(98,39865),(95,39955),(0,40043)]
private def c2006g24 := absTableU 8 41764 c2006g24Quotes
private theorem c2006g24OK : p281.wheel.CapTable c2006g24 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 41764 c2006g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box2006 := ((((c2006g0 ++ (c2006g1 ++ c2006g2)) ++ (c2006g3 ++ (c2006g4 ++ c2006g5))) ++ ((c2006g6 ++ (c2006g7 ++ c2006g8)) ++ (c2006g9 ++ (c2006g10 ++ c2006g11)))) ++ (((c2006g12 ++ (c2006g13 ++ c2006g14)) ++ (c2006g15 ++ (c2006g16 ++ c2006g17))) ++ ((c2006g18 ++ (c2006g19 ++ c2006g20)) ++ ((c2006g21 ++ c2006g22) ++ (c2006g23 ++ c2006g24)))))
theorem paid2006 : PrimeHeightJob row job step2006 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2006g0OK (PhysicalCap.append c2006g1OK c2006g2OK)) (PhysicalCap.append c2006g3OK (PhysicalCap.append c2006g4OK c2006g5OK))) (PhysicalCap.append (PhysicalCap.append c2006g6OK (PhysicalCap.append c2006g7OK c2006g8OK)) (PhysicalCap.append c2006g9OK (PhysicalCap.append c2006g10OK c2006g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2006g12OK (PhysicalCap.append c2006g13OK c2006g14OK)) (PhysicalCap.append c2006g15OK (PhysicalCap.append c2006g16OK c2006g17OK))) (PhysicalCap.append (PhysicalCap.append c2006g18OK (PhysicalCap.append c2006g19OK c2006g20OK)) (PhysicalCap.append (PhysicalCap.append c2006g21OK c2006g22OK) (PhysicalCap.append c2006g23OK c2006g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2006 rfl (by decide +kernel) (by decide +kernel)
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1313697555321000000 235781000000 760931810000000
private def c2008g0 := [(274408,33126),(274792,33194),(275136,33253),(275496,33312),(275760,33356)]
private theorem c2008g0OK : p281.wheel.CapTable c2008g0 :=
  recover97 c2008g0 [(274408,32783),(274792,32851),(275136,32910),(275496,32969),(275760,33013)] [(25,411),(60,411),(85,411),(102,411),(112,411)] (by decide +kernel) (by decide +kernel)
private def c2008g1Quotes : List (ℕ×ℕ) := [(22,33379),(4,33398),(33,33401),(0,33429),(21,33431),(26,33447),(17,33469),(13,33489),(1,33502),(14,33505),(20,33518),(10,33541),(7,33555),(9,33558),(7,33566),(0,33576)]
private def c2008g1 := absTableU 8 34489 c2008g1Quotes
private theorem c2008g1OK : p281.wheel.CapTable c2008g1 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 34489 c2008g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g2 := [(278696,33601),(279256,33703),(279512,33745),(279576,33755),(279696,33775),(279968,33821)]
private theorem c2008g2OK : p281.wheel.CapTable c2008g2 :=
  recover97 c2008g2 [(278696,33255),(279256,33356),(279512,33398),(279576,33408),(279696,33428),(279968,33474)] [(18,412),(69,412),(86,412),(89,412),(95,412),(107,412)] (by decide +kernel) (by decide +kernel)
private def c2008g3Quotes : List (ℕ×ℕ) := [(13,33857),(9,33872),(1,33879),(23,33882),(3,33901),(5,33906),(12,33908),(10,33926),(4,33940),(18,33945),(4,33955),(2,33964),(7,33969),(2,33973),(17,33977),(0,33993)]
private def c2008g3 := absTableU 8 35018 c2008g3Quotes
private theorem c2008g3OK : p281.wheel.CapTable c2008g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35018 c2008g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g4Quotes : List (ℕ×ℕ) := [(3,33995),(21,33998),(3,34016),(1,34022),(7,34024),(12,34033),(8,34041),(2,34051),(1,34055),(14,34059),(0,34066),(5,34067),(0,34074)]
private def c2008g4 := absTableU 8 35165 c2008g4Quotes
private theorem c2008g4OK : p281.wheel.CapTable c2008g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35165 c2008g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g5 := [(282960,34080),(283024,34087),(283048,34094),(283072,34099),(283216,34128),(283360,34150),(283640,34200),(283760,34221),(283808,34232),(283880,34243),(283936,34252),(284144,34285),(284216,34296),(284304,34311),(284320,34315)]
private theorem c2008g5OK : p281.wheel.CapTable c2008g5 :=
  recover97 c2008g5 [(282960,33729),(283024,33736),(283048,33742),(283072,33747),(283216,33776),(283360,33798),(283640,33847),(283760,33868),(283808,33879),(283880,33890),(283936,33899),(284144,33932),(284216,33943),(284304,33958),(284320,33962)] [(413,624),(2,413),(8,413),(13,413),(30,413),(49,413),(67,413),(76,413),(79,413),(84,413),(87,413),(97,413),(100,413),(104,413),(105,413)] (by decide +kernel) (by decide +kernel)
private def c2008g6Quotes : List (ℕ×ℕ) := [(10,34333),(12,34341),(11,34356),(6,34366),(5,34378),(23,34382),(2,34400),(2,34401),(14,34407),(21,34417),(0,34436),(0,34438),(21,34439),(1,34452),(3,34455),(0,34460)]
private def c2008g6 := absTableU 8 35561 c2008g6Quotes
private theorem c2008g6OK : p281.wheel.CapTable c2008g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35561 c2008g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g7Quotes : List (ℕ×ℕ) := [(13,34470),(5,34483),(8,34489),(16,34494),(0,34508),(26,34509),(1,34526),(2,34529),(12,34532),(12,34542),(11,34552),(8,34570),(17,34579),(0,34594)]
private def c2008g7 := absTableU 8 35715 c2008g7Quotes
private theorem c2008g7OK : p281.wheel.CapTable c2008g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35715 c2008g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g8 := [(287520,34597),(287600,34616),(287744,34645),(287808,34655),(287856,34663),(288008,34691),(288120,34709),(288160,34716),(288248,34731),(288480,34771),(288568,34784),(288576,34787)]
private theorem c2008g8OK : p281.wheel.CapTable c2008g8 :=
  recover97 c2008g8 [(287520,34240),(287600,34258),(287744,34287),(287808,34297),(287856,34305),(288008,34333),(288120,34351),(288160,34358),(288248,34373),(288480,34413),(288568,34426),(288576,34429)] [(414,624),(13,414),(31,414),(39,414),(46,414),(55,414),(63,414),(67,414),(73,414),(88,414),(92,414),(93,414)] (by decide +kernel) (by decide +kernel)
private def c2008g9Quotes : List (ℕ×ℕ) := [(6,34802),(10,34811),(8,34825),(13,34830),(0,34843),(12,34845),(10,34855),(14,34865),(1,34878),(16,34881),(7,34892),(4,34896),(4,34903),(4,34909),(3,34912),(0,34917)]
private def c2008g9 := absTableU 8 36088 c2008g9Quotes
private theorem c2008g9OK : p281.wheel.CapTable c2008g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36088 c2008g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g10Quotes : List (ℕ×ℕ) := [(15,34923),(12,34937),(17,34942),(4,34961),(2,34963),(2,34967),(13,34968),(6,34985),(14,34989),(4,35004),(10,35011),(7,35026),(2,35029),(31,35035),(8,35062),(0,35068)]
private def c2008g10 := absTableU 8 36221 c2008g10Quotes
private theorem c2008g10OK : p281.wheel.CapTable c2008g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36221 c2008g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g11Quotes : List (ℕ×ℕ) := [(0,35090)]
private def c2008g11 := absTableU 8 36400 c2008g11Quotes
private theorem c2008g11OK : p281.wheel.CapTable c2008g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36400 c2008g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g12 := [(292056,35096),(292176,35118),(292200,35122),(292296,35141),(292416,35162),(292496,35183),(292784,35226),(292888,35243),(292944,35255),(293040,35270),(293184,35293),(293328,35319)]
private theorem c2008g12OK : p281.wheel.CapTable c2008g12 :=
  recover97 c2008g12 [(292056,34733),(292176,34755),(292200,34759),(292296,34778),(292416,34798),(292496,34819),(292784,34862),(292888,34879),(292944,34891),(293040,34906),(293184,34929),(293328,34954)] [(415,624),(17,415),(21,415),(30,415),(46,415),(51,415),(71,415),(79,415),(82,415),(88,415),(95,415),(102,415)] (by decide +kernel) (by decide +kernel)
private def c2008g13Quotes : List (ℕ×ℕ) := [(15,35349),(13,35370),(7,35382),(12,35386),(4,35393),(25,35399),(10,35419),(18,35430),(5,35448),(1,35457),(39,35460),(28,35493),(2,35520),(42,35525),(23,35557),(0,35574)]
private def c2008g13 := absTableU 8 36693 c2008g13Quotes
private theorem c2008g13OK : p281.wheel.CapTable c2008g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36693 c2008g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g14Quotes : List (ℕ×ℕ) := [(1,35594),(13,35598),(0,35608)]
private def c2008g14 := absTableU 8 36967 c2008g14Quotes
private theorem c2008g14OK : p281.wheel.CapTable c2008g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36967 c2008g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g15 := [(296672,35618),(296784,35625),(297048,35676),(297128,35689),(297360,35732),(297656,35783),(297704,35790),(297936,35830),(298008,35841)]
private theorem c2008g15OK : p281.wheel.CapTable c2008g15 :=
  recover97 c2008g15 [(296672,35250),(296784,35257),(297048,35308),(297128,35321),(297360,35363),(297656,35414),(297704,35420),(297936,35460),(298008,35471)] [(416,624),(2,416),(40,416),(50,416),(64,416),(85,416),(87,416),(99,416),(102,416)] (by decide +kernel) (by decide +kernel)
private def c2008g16Quotes : List (ℕ×ℕ) := [(15,35882),(9,35897),(30,35913),(11,35942),(6,35950),(20,35959),(20,35973),(40,35994),(9,36030),(18,36039),(19,36055),(37,36073),(13,36108),(21,36120),(0,36148)]
private def c2008g16 := absTableU 8 37286 c2008g16Quotes
private theorem c2008g16OK : p281.wheel.CapTable c2008g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 37286 c2008g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g17 := [(301488,36158),(301568,36173),(301624,36183),(301824,36220),(302096,36267),(302280,36301),(302472,36332),(302704,36369)]
private theorem c2008g17OK : p281.wheel.CapTable c2008g17 :=
  recover97 c2008g17 [(301488,35784),(301568,35799),(301624,35809),(301824,35846),(302096,35893),(302280,35926),(302472,35957),(302704,35994)] [(417,624),(10,417),(20,417),(43,417),(62,417),(77,417),(88,417),(99,417)] (by decide +kernel) (by decide +kernel)
private def c2008g18Quotes : List (ℕ×ℕ) := [(31,36399),(45,36429),(49,36474),(16,36517),(21,36529),(29,36549),(103,36582),(4,36674),(0,36677)]
private def c2008g18 := absTableU 8 37862 c2008g18Quotes
private theorem c2008g18OK : p281.wheel.CapTable c2008g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 37862 c2008g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g19 := [(306264,36681),(306392,36710),(306648,36761),(307056,36827),(307472,36897)]
private theorem c2008g19OK : p281.wheel.CapTable c2008g19 :=
  recover97 c2008g19 [(306264,36303),(306392,36332),(306648,36382),(307056,36447),(307472,36517)] [(418,624),(22,418),(50,418),(78,418),(100,418)] (by decide +kernel) (by decide +kernel)
private def c2008g20Quotes : List (ℕ×ℕ) := [(27,37003),(38,37033),(161,37064),(72,37209),(0,37281)]
private def c2008g20 := absTableU 8 38543 c2008g20Quotes
private theorem c2008g20OK : p281.wheel.CapTable c2008g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 38543 c2008g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2008g21 := [(311856,37331)]
private theorem c2008g21OK : p281.wheel.CapTable c2008g21 :=
  recover97 c2008g21 [(311856,36947)] [(22,419)] (by decide +kernel) (by decide +kernel)
def box2008 := ((((c2008g0 ++ c2008g1) ++ (c2008g2 ++ (c2008g3 ++ c2008g4))) ++ ((c2008g5 ++ (c2008g6 ++ c2008g7)) ++ (c2008g8 ++ (c2008g9 ++ c2008g10)))) ++ (((c2008g11 ++ c2008g12) ++ (c2008g13 ++ (c2008g14 ++ c2008g15))) ++ ((c2008g16 ++ (c2008g17 ++ c2008g18)) ++ (c2008g19 ++ (c2008g20 ++ c2008g21)))))
theorem paid2008 : PrimeHeightJob row job step2008 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2008g0OK c2008g1OK) (PhysicalCap.append c2008g2OK (PhysicalCap.append c2008g3OK c2008g4OK))) (PhysicalCap.append (PhysicalCap.append c2008g5OK (PhysicalCap.append c2008g6OK c2008g7OK)) (PhysicalCap.append c2008g8OK (PhysicalCap.append c2008g9OK c2008g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2008g11OK c2008g12OK) (PhysicalCap.append c2008g13OK (PhysicalCap.append c2008g14OK c2008g15OK))) (PhysicalCap.append (PhysicalCap.append c2008g16OK (PhysicalCap.append c2008g17OK c2008g18OK)) (PhysicalCap.append c2008g19OK (PhysicalCap.append c2008g20OK c2008g21OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2008 rfl (by decide +kernel) (by decide +kernel)
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1311438100745000000 235243000000 760353233000000
private def c2010g0Quotes : List (ℕ×ℕ) := [(52,30995),(62,31045),(1,31095),(67,31098),(0,31150)]
private def c2010g0 := absTableU 8 31869 c2010g0Quotes
private theorem c2010g0OK : p281.wheel.CapTable c2010g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 31869 c2010g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g1 := [(257008,31159),(257208,31179),(257336,31203),(257688,31267),(257896,31301),(257944,31310)]
private theorem c2010g1OK : p281.wheel.CapTable c2010g1 :=
  recover97 c2010g1 [(257008,30834),(257208,30854),(257336,30878),(257688,30942),(257896,30976),(257944,30985)] [(407,624),(15,407),(29,407),(61,407),(77,407),(80,407)] (by decide +kernel) (by decide +kernel)
private def c2010g2Quotes : List (ℕ×ℕ) := [(6,31352),(25,31360),(4,31387),(26,31396),(27,31419),(14,31446),(23,31461),(15,31483),(8,31496),(26,31501),(7,31531),(2,31545),(14,31548),(24,31563),(16,31587),(0,31598)]
private def c2010g2 := absTableU 8 32280 c2010g2Quotes
private theorem c2010g2OK : p281.wheel.CapTable c2010g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32280 c2010g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g3Quotes : List (ℕ×ℕ) := [(2,31607),(4,31609),(0,31615)]
private def c2010g3 := absTableU 8 32536 c2010g3Quotes
private theorem c2010g3OK : p281.wheel.CapTable c2010g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32536 c2010g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g4 := [(261176,31630),(261240,31637),(261376,31665),(261440,31677),(261544,31694),(261872,31751),(261992,31772),(262104,31791),(262264,31818),(262320,31826),(262368,31836),(262440,31848)]
private theorem c2010g4OK : p281.wheel.CapTable c2010g4 :=
  recover97 c2010g4 [(261176,31302),(261240,31309),(261376,31337),(261440,31349),(261544,31366),(261872,31423),(261992,31444),(262104,31463),(262264,31490),(262320,31498),(262368,31508),(262440,31520)] [(408,624),(2,408),(23,408),(31,408),(45,408),(68,408),(77,408),(84,408),(92,408),(95,408),(98,408),(101,408)] (by decide +kernel) (by decide +kernel)
private def c2010g5Quotes : List (ℕ×ℕ) := [(6,31871),(10,31877),(19,31889),(16,31902),(3,31917),(9,31923),(6,31926),(8,31935),(5,31945),(20,31952),(1,31969),(8,31971),(25,31979),(7,32005),(3,32009),(0,32015)]
private def c2010g5 := absTableU 8 32828 c2010g5Quotes
private theorem c2010g5OK : p281.wheel.CapTable c2010g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32828 c2010g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g6Quotes : List (ℕ×ℕ) := [(9,32026),(22,32032),(12,32050),(1,32062),(2,32063),(3,32065),(13,32070),(0,32080)]
private def c2010g6 := absTableU 8 32998 c2010g6Quotes
private theorem c2010g6OK : p281.wheel.CapTable c2010g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32998 c2010g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g7 := [(265328,32094),(265448,32115),(265480,32120),(265592,32142),(265704,32160),(265776,32180),(265944,32203),(266000,32212),(266056,32224),(266184,32246),(266368,32274),(266400,32281),(266488,32295),(266552,32305),(266584,32313),(266664,32325)]
private theorem c2010g7OK : p281.wheel.CapTable c2010g7 :=
  recover97 c2010g7 [(265328,31761),(265448,31782),(265480,31787),(265592,31809),(265704,31827),(265776,31847),(265944,31870),(266000,31879),(266056,31890),(266184,31912),(266368,31940),(266400,31947),(266488,31961),(266552,31971),(266584,31979),(266664,31990)] [(409,624),(16,409),(21,409),(32,409),(47,409),(51,409),(62,409),(67,409),(71,409),(80,409),(90,409),(92,409),(96,409),(99,409),(101,409),(104,409)] (by decide +kernel) (by decide +kernel)
private def c2010g8 := [(266744,32338),(266816,32352)]
private theorem c2010g8OK : p281.wheel.CapTable c2010g8 :=
  recover97 c2010g8 [(266744,32003),(266816,32017)] [(107,409),(110,409)] (by decide +kernel) (by decide +kernel)
private def c2010g9Quotes : List (ℕ×ℕ) := [(0,32360),(9,32363),(1,32367),(13,32369),(8,32379),(3,32389),(20,32392),(14,32407),(13,32420),(5,32435),(2,32440),(6,32444),(12,32449),(0,32464),(2,32465),(0,32467)]
private def c2010g9 := absTableU 8 33363 c2010g9Quotes
private theorem c2010g9OK : p281.wheel.CapTable c2010g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 33363 c2010g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g10Quotes : List (ℕ×ℕ) := [(16,32474),(6,32486),(11,32490),(2,32503),(6,32507),(3,32515),(1,32520),(9,32524),(3,32533),(3,32537),(4,32543),(8,32546),(11,32552),(0,32569),(1,32570),(0,32571)]
private def c2010g10 := absTableU 8 33493 c2010g10Quotes
private theorem c2010g10OK : p281.wheel.CapTable c2010g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 33493 c2010g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g11Quotes : List (ℕ×ℕ) := [(3,32575),(5,32579),(6,32584),(1,32591),(1,32592),(0,32596)]
private def c2010g11 := absTableU 8 33596 c2010g11Quotes
private theorem c2010g11OK : p281.wheel.CapTable c2010g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 33596 c2010g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g12 := [(269904,32605),(270016,32623),(270128,32644),(270168,32653),(270304,32675),(270320,32683),(270464,32706),(270784,32759),(270888,32776),(271048,32802),(271064,32806),(271144,32820),(271288,32843),(271376,32857)]
private theorem c2010g12OK : p281.wheel.CapTable c2010g12 :=
  recover97 c2010g12 [(269904,32269),(270016,32287),(270128,32308),(270168,32316),(270304,32338),(270320,32346),(270464,32369),(270784,32422),(270888,32439),(271048,32465),(271064,32469),(271144,32483),(271288,32506),(271376,32520)] [(410,624),(13,410),(27,410),(31,410),(49,410),(50,410),(58,410),(81,410),(87,410),(95,410),(96,410),(100,410),(106,410),(109,410)] (by decide +kernel) (by decide +kernel)
private def c2010g13Quotes : List (ℕ×ℕ) := [(9,32868),(9,32882),(3,32888),(20,32894),(16,32910),(8,32923),(27,32932),(15,32951),(9,32961),(32,32976),(1,33001),(3,33004),(16,33011),(13,33028),(12,33041),(0,33055)]
private def c2010g13 := absTableU 8 33933 c2010g13Quotes
private theorem c2010g13OK : p281.wheel.CapTable c2010g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 33933 c2010g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g14Quotes : List (ℕ×ℕ) := [(0,33077)]
private def c2010g14 := absTableU 8 34160 c2010g14Quotes
private theorem c2010g14OK : p281.wheel.CapTable c2010g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 34160 c2010g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g15 := [(273880,33087),(274144,33088),(274248,33094),(274432,33133),(274600,33160),(274632,33175),(274856,33205),(274896,33213),(274976,33226),(275040,33237),(275152,33255),(275296,33278),(275496,33312),(275560,33322),(275688,33345),(275760,33356)]
private theorem c2010g15OK : p281.wheel.CapTable c2010g15 :=
  recover97 c2010g15 [(273880,32746),(274144,32746),(274248,32751),(274432,32790),(274600,32817),(274632,32832),(274856,32862),(274896,32870),(274976,32883),(275040,32894),(275152,32912),(275296,32935),(275496,32969),(275560,32979),(275688,33002),(275760,33013)] [(411,624),(411,624),(0,411),(29,411),(50,411),(51,411),(66,411),(69,411),(75,411),(79,411),(86,411),(93,411),(102,411),(105,411),(110,411),(112,411)] (by decide +kernel) (by decide +kernel)
private def c2010g16Quotes : List (ℕ×ℕ) := [(13,33368),(3,33382),(21,33389),(23,33401),(59,33420),(0,33469),(10,33474),(17,33485),(40,33500),(0,33543)]
private def c2010g16 := absTableU 8 34477 c2010g16Quotes
private theorem c2010g16OK : p281.wheel.CapTable c2010g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 34477 c2010g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g17 := [(278648,33592),(278672,33596),(278744,33613),(278896,33638),(279048,33667),(279264,33703),(279720,33779),(280040,33832)]
private theorem c2010g17OK : p281.wheel.CapTable c2010g17 :=
  recover97 c2010g17 [(278648,33246),(278672,33250),(278744,33267),(278896,33292),(279048,33320),(279264,33356),(279720,33432),(280040,33485)] [(9,412),(13,412),(23,412),(41,412),(51,412),(69,412),(96,412),(109,412)] (by decide +kernel) (by decide +kernel)
private def c2010g18Quotes : List (ℕ×ℕ) := [(10,33873),(24,33882),(2,33902),(15,33906),(3,33920),(35,33928),(33,33958),(31,33992),(23,34020),(13,34041),(14,34059),(0,34066)]
private def c2010g18 := absTableU 8 35033 c2010g18Quotes
private theorem c2010g18OK : p281.wheel.CapTable c2010g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35033 c2010g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g19 := [(282920,34080),(283080,34101),(283432,34167),(283576,34190),(283688,34211),(284056,34271)]
private theorem c2010g19OK : p281.wheel.CapTable c2010g19 :=
  recover97 c2010g19 [(282920,33729),(283080,33749),(283432,33815),(283576,33838),(283688,33858),(284056,33918)] [(413,624),(15,413),(51,413),(62,413),(71,413),(93,413)] (by decide +kernel) (by decide +kernel)
private def c2010g20Quotes : List (ℕ×ℕ) := [(193,34366),(0,34529)]
private def c2010g20 := absTableU 8 35597 c2010g20Quotes
private theorem c2010g20OK : p281.wheel.CapTable c2010g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 35597 c2010g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2010g21 := [(287960,34684)]
private theorem c2010g21OK : p281.wheel.CapTable c2010g21 :=
  recover97 c2010g21 [(287960,34326)] [(51,414)] (by decide +kernel) (by decide +kernel)
private def c2010g22Quotes : List (ℕ×ℕ) := [(2,34915),(0,34920)]
private def c2010g22 := absTableU 8 36214 c2010g22Quotes
private theorem c2010g22OK : p281.wheel.CapTable c2010g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 36214 c2010g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box2010 := ((((c2010g0 ++ c2010g1) ++ (c2010g2 ++ (c2010g3 ++ c2010g4))) ++ ((c2010g5 ++ (c2010g6 ++ c2010g7)) ++ (c2010g8 ++ (c2010g9 ++ c2010g10)))) ++ (((c2010g11 ++ (c2010g12 ++ c2010g13)) ++ (c2010g14 ++ (c2010g15 ++ c2010g16))) ++ ((c2010g17 ++ (c2010g18 ++ c2010g19)) ++ (c2010g20 ++ (c2010g21 ++ c2010g22)))))
theorem paid2010 : PrimeHeightJob row job step2010 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2010g0OK c2010g1OK) (PhysicalCap.append c2010g2OK (PhysicalCap.append c2010g3OK c2010g4OK))) (PhysicalCap.append (PhysicalCap.append c2010g5OK (PhysicalCap.append c2010g6OK c2010g7OK)) (PhysicalCap.append c2010g8OK (PhysicalCap.append c2010g9OK c2010g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2010g11OK (PhysicalCap.append c2010g12OK c2010g13OK)) (PhysicalCap.append c2010g14OK (PhysicalCap.append c2010g15OK c2010g16OK))) (PhysicalCap.append (PhysicalCap.append c2010g17OK (PhysicalCap.append c2010g18OK c2010g19OK)) (PhysicalCap.append c2010g20OK (PhysicalCap.append c2010g21OK c2010g22OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2010 rfl (by decide +kernel) (by decide +kernel)
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1308973982982000000 234707000000 759775535000000
private def c2012g0 := [(237296,28937),(237912,29026),(238232,29083),(238488,29126),(238608,29146)]
private theorem c2012g0OK : p281.wheel.CapTable c2012g0 :=
  recover97 c2012g0 [(237296,28637),(237912,28725),(238232,28781),(238488,28823),(238608,28843)] [(402,624),(52,402),(78,402),(92,402),(98,402)] (by decide +kernel) (by decide +kernel)
private def c2012g1Quotes : List (ℕ×ℕ) := [(15,29162),(19,29177),(1,29198),(29,29200),(2,29222),(4,29226),(23,29233),(12,29253),(11,29260),(31,29273),(13,29301),(11,29313),(8,29320),(11,29329),(0,29343)]
private def c2012g1 := absTableU 8 29842 c2012g1Quotes
private theorem c2012g1OK : p281.wheel.CapTable c2012g1 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 29842 c2012g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g2 := [(241016,29361),(241376,29406),(241560,29448),(241760,29473),(241832,29486),(241864,29491),(241904,29497),(242096,29528),(242184,29545),(242264,29555)]
private theorem c2012g2OK : p281.wheel.CapTable c2012g2 :=
  recover97 c2012g2 [(241016,29055),(241376,29099),(241560,29141),(241760,29166),(241832,29179),(241864,29184),(241904,29190),(242096,29221),(242184,29238),(242264,29248)] [(403,624),(29,403),(51,403),(62,403),(69,403),(71,403),(74,403),(86,403),(90,403),(94,403)] (by decide +kernel) (by decide +kernel)
private def c2012g3Quotes : List (ℕ×ℕ) := [(19,29586),(7,29601),(8,29613),(9,29622),(6,29630),(1,29634),(23,29637),(8,29657),(8,29667),(26,29675),(3,29696),(30,29701),(1,29726),(9,29728),(7,29735),(0,29739)]
private def c2012g3 := absTableU 8 30310 c2012g3Quotes
private theorem c2012g3OK : p281.wheel.CapTable c2012g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 30310 c2012g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g4Quotes : List (ℕ×ℕ) := [(16,29747),(7,29763),(13,29774),(0,29786)]
private def c2012g4 := absTableU 8 30501 c2012g4Quotes
private theorem c2012g4OK : p281.wheel.CapTable c2012g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 30501 c2012g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g5 := [(245000,29789),(245056,29791),(245128,29808),(245256,29834),(245312,29842),(245424,29861),(245528,29881),(245704,29912),(245760,29922),(246040,29967),(246072,29975),(246176,29991),(246248,30001),(246296,30012),(246328,30016),(246360,30020)]
private theorem c2012g5OK : p281.wheel.CapTable c2012g5 :=
  recover97 c2012g5 [(245000,29480),(245056,29482),(245128,29498),(245256,29524),(245312,29532),(245424,29551),(245528,29571),(245704,29601),(245760,29611),(246040,29656),(246072,29664),(246176,29680),(246248,29690),(246296,29701),(246328,29705),(246360,29709)] [(404,624),(404,624),(13,404),(29,404),(35,404),(50,404),(54,404),(68,404),(72,404),(89,404),(91,404),(96,404),(99,404),(102,404),(103,404),(104,404)] (by decide +kernel) (by decide +kernel)
private def c2012g6Quotes : List (ℕ×ℕ) := [(12,30030),(2,30040),(17,30046),(12,30062),(5,30078),(10,30080),(14,30091),(4,30101),(6,30106),(13,30116),(7,30133),(3,30137),(6,30142),(7,30146),(3,30153),(0,30155)]
private def c2012g6 := absTableU 8 30806 c2012g6Quotes
private theorem c2012g6OK : p281.wheel.CapTable c2012g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 30806 c2012g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g7Quotes : List (ℕ×ℕ) := [(9,30158),(3,30170),(4,30174),(12,30179),(0,30190),(3,30192),(11,30195),(15,30205),(0,30218),(6,30220),(3,30231),(6,30235),(0,30243),(0,30245)]
private def c2012g7 := absTableU 8 30944 c2012g7Quotes
private theorem c2012g7OK : p281.wheel.CapTable c2012g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 30944 c2012g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g8 := [(248984,30248),(249032,30260),(249152,30284),(249208,30295),(249224,30296),(249264,30304),(249336,30316),(249416,30334),(249512,30348),(249544,30353),(249560,30356),(249616,30364),(249656,30373),(249752,30391),(249800,30400),(249968,30425)]
private theorem c2012g8OK : p281.wheel.CapTable c2012g8 :=
  recover97 c2012g8 [(248984,29933),(249032,29945),(249152,29969),(249208,29980),(249224,29981),(249264,29989),(249336,30001),(249416,30019),(249512,30033),(249544,30038),(249560,30041),(249616,30049),(249656,30057),(249752,30075),(249800,30084),(249968,30109)] [(405,624),(7,405),(24,405),(31,405),(32,405),(38,405),(48,405),(51,405),(58,405),(60,405),(61,405),(66,405),(69,405),(77,405),(80,405),(89,405)] (by decide +kernel) (by decide +kernel)
private def c2012g9 := [(249984,30428),(250016,30435),(250064,30442),(250152,30455),(250160,30457)]
private theorem c2012g9OK : p281.wheel.CapTable c2012g9 :=
  recover97 c2012g9 [(249984,30112),(250016,30119),(250064,30126),(250152,30139),(250160,30141)] [(90,405),(92,405),(94,405),(98,405),(98,405)] (by decide +kernel) (by decide +kernel)
private def c2012g10Quotes : List (ℕ×ℕ) := [(6,30476),(5,30481),(17,30487),(7,30496),(1,30505),(8,30511),(4,30521),(3,30525),(5,30531),(5,30537),(4,30545),(6,30554),(6,30561),(7,30563),(6,30571),(0,30577)]
private def c2012g10 := absTableU 8 31287 c2012g10Quotes
private theorem c2012g10OK : p281.wheel.CapTable c2012g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 31287 c2012g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g11Quotes : List (ℕ×ℕ) := [(13,30580),(7,30595),(3,30599),(3,30604),(4,30609),(4,30618),(8,30621),(6,30626),(12,30628),(8,30643),(2,30653),(1,30657),(13,30661),(3,30674),(6,30679),(0,30681)]
private def c2012g11 := absTableU 8 31396 c2012g11Quotes
private theorem c2012g11OK : p281.wheel.CapTable c2012g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 31396 c2012g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g12Quotes : List (ℕ×ℕ) := [(23,30684),(9,30697),(0,30701)]
private def c2012g12 := absTableU 8 31507 c2012g12Quotes
private theorem c2012g12OK : p281.wheel.CapTable c2012g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 31507 c2012g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g13 := [(253016,30706),(253056,30713),(253096,30722),(253216,30745),(253328,30764),(253384,30774),(253616,30815),(254016,30883),(254120,30900),(254152,30907)]
private theorem c2012g13OK : p281.wheel.CapTable c2012g13 :=
  recover97 c2012g13 [(253016,30387),(253056,30394),(253096,30403),(253216,30426),(253328,30445),(253384,30455),(253616,30496),(254016,30563),(254120,30580),(254152,30587)] [(406,624),(2,406),(11,406),(27,406),(40,406),(48,406),(62,406),(89,406),(94,406),(96,406)] (by decide +kernel) (by decide +kernel)
private def c2012g14Quotes : List (ℕ×ℕ) := [(9,30924),(41,30930),(2,30962),(1,30965),(5,30969),(18,30973),(29,30989),(11,31018),(4,31028),(4,31035),(16,31040),(28,31049),(34,31074),(9,31106),(12,31117),(0,31127)]
private def c2012g14 := absTableU 8 31782 c2012g14Quotes
private theorem c2012g14OK : p281.wheel.CapTable c2012g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 31782 c2012g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g15Quotes : List (ℕ×ℕ) := [(0,31146)]
private def c2012g15 := absTableU 8 32049 c2012g15Quotes
private theorem c2012g15OK : p281.wheel.CapTable c2012g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32049 c2012g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g16 := [(257112,31159),(257160,31169),(257224,31182),(257368,31209),(257616,31252),(257816,31288),(258120,31339)]
private theorem c2012g16OK : p281.wheel.CapTable c2012g16 :=
  recover97 c2012g16 [(257112,30834),(257160,30844),(257224,30857),(257368,30884),(257616,30927),(257816,30963),(258120,31013)] [(407,624),(5,407),(18,407),(33,407),(55,407),(71,407),(90,407)] (by decide +kernel) (by decide +kernel)
private def c2012g17Quotes : List (ℕ×ℕ) := [(14,31364),(14,31378),(28,31404),(37,31428),(42,31463),(5,31498),(8,31504),(13,31515),(5,31528),(9,31542),(13,31554),(52,31565),(0,31616)]
private def c2012g17 := absTableU 8 32293 c2012g17Quotes
private theorem c2012g17OK : p281.wheel.CapTable c2012g17 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32293 c2012g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g18 := [(261200,31630),(261336,31656),(261768,31735),(261800,31739),(262176,31803),(262368,31836)]
private theorem c2012g18OK : p281.wheel.CapTable c2012g18 :=
  recover97 c2012g18 [(261200,31302),(261336,31328),(261768,31407),(261800,31411),(262176,31475),(262368,31508)] [(408,624),(21,408),(60,408),(62,408),(88,408),(98,408)] (by decide +kernel) (by decide +kernel)
private def c2012g19Quotes : List (ℕ×ℕ) := [(13,31864),(63,31877),(49,31928),(3,31976),(77,31982),(11,32050),(0,32061)]
private def c2012g19 := absTableU 8 32821 c2012g19Quotes
private theorem c2012g19OK : p281.wheel.CapTable c2012g19 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 32821 c2012g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g20 := [(265448,32115),(265568,32138),(265952,32205),(266120,32234),(266376,32279)]
private theorem c2012g20OK : p281.wheel.CapTable c2012g20 :=
  recover97 c2012g20 [(265448,31782),(265568,31805),(265952,31872),(266120,31900),(266376,31945)] [(16,409),(29,409),(63,409),(76,409),(91,409)] (by decide +kernel) (by decide +kernel)
private def c2012g21Quotes : List (ℕ×ℕ) := [(46,32369),(107,32405),(68,32507),(0,32579)]
private def c2012g21 := absTableU 8 33376 c2012g21Quotes
private theorem c2012g21OK : p281.wheel.CapTable c2012g21 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 33376 c2012g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c2012g22 := [(269184,32604)]
private theorem c2012g22OK : p281.wheel.CapTable c2012g22 :=
  recover97 c2012g22 [(269184,32269)] [(410,624)] (by decide +kernel) (by decide +kernel)
def box2012 := ((((c2012g0 ++ c2012g1) ++ (c2012g2 ++ (c2012g3 ++ c2012g4))) ++ ((c2012g5 ++ (c2012g6 ++ c2012g7)) ++ (c2012g8 ++ (c2012g9 ++ c2012g10)))) ++ (((c2012g11 ++ (c2012g12 ++ c2012g13)) ++ (c2012g14 ++ (c2012g15 ++ c2012g16))) ++ ((c2012g17 ++ (c2012g18 ++ c2012g19)) ++ (c2012g20 ++ (c2012g21 ++ c2012g22)))))
theorem paid2012 : PrimeHeightJob row job step2012 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2012g0OK c2012g1OK) (PhysicalCap.append c2012g2OK (PhysicalCap.append c2012g3OK c2012g4OK))) (PhysicalCap.append (PhysicalCap.append c2012g5OK (PhysicalCap.append c2012g6OK c2012g7OK)) (PhysicalCap.append c2012g8OK (PhysicalCap.append c2012g9OK c2012g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2012g11OK (PhysicalCap.append c2012g12OK c2012g13OK)) (PhysicalCap.append c2012g14OK (PhysicalCap.append c2012g15OK c2012g16OK))) (PhysicalCap.append (PhysicalCap.append c2012g17OK (PhysicalCap.append c2012g18OK c2012g19OK)) (PhysicalCap.append c2012g20OK (PhysicalCap.append c2012g21OK c2012g22OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2012 rfl (by decide +kernel) (by decide +kernel)
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1294431582273000000 234173000000 759198715000000
private def c2014g0Quotes : List (ℕ×ℕ) := [(72,26789),(86,26823),(37,26858),(64,26873),(22,26901),(72,26912),(3,26951),(3,26954),(68,26959),(21,26986),(16,26992),(42,26998),(33,27020),(12,27038),(18,27045),(0,27054)]
private def c2014g0 := absTableU 4 55032 c2014g0Quotes
private theorem c2014g0OK : p281.wheel.CapTable c2014g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55032 c2014g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g1Quotes : List (ℕ×ℕ) := [(35,27060),(10,27075),(33,27083),(15,27096),(57,27107),(4,27128),(12,27131),(64,27137),(25,27160),(11,27173),(1,27181),(35,27182),(46,27198),(0,27217),(20,27218),(0,27227)]
private def c2014g1 := absTableU 4 55627 c2014g1Quotes
private theorem c2014g1OK : p281.wheel.CapTable c2014g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55627 c2014g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g2Quotes : List (ℕ×ℕ) := [(4,27233),(10,27235),(21,27240),(35,27250),(30,27266),(12,27276),(7,27284),(16,27289),(12,27300),(5,27303),(16,27305),(16,27317),(1,27323),(25,27325),(38,27334),(0,27351)]
private def c2014g2 := absTableU 4 56021 c2014g2Quotes
private theorem c2014g2OK : p281.wheel.CapTable c2014g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56021 c2014g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g3Quotes : List (ℕ×ℕ) := [(10,27361),(5,27367),(8,27369),(34,27374),(16,27390),(9,27402),(18,27405),(1,27417),(3,27419),(30,27421),(15,27429),(14,27435),(8,27443),(2,27448),(7,27450),(0,27457)]
private def c2014g3 := absTableU 4 56308 c2014g3Quotes
private theorem c2014g3OK : p281.wheel.CapTable c2014g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56308 c2014g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g4Quotes : List (ℕ×ℕ) := [(6,27468),(5,27474),(18,27477),(12,27481),(6,27491),(16,27493),(26,27498),(11,27507),(10,27513),(26,27519),(0,27528),(15,27529),(2,27537),(15,27540),(8,27549),(0,27550)]
private def c2014g4 := absTableU 4 56526 c2014g4Quotes
private theorem c2014g4OK : p281.wheel.CapTable c2014g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56526 c2014g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g5Quotes : List (ℕ×ℕ) := [(36,27551),(5,27564),(17,27567),(21,27577),(5,27591),(15,27596),(17,27602),(8,27609),(0,27614),(21,27616),(4,27629),(7,27632),(4,27636),(3,27640),(7,27643),(0,27645)]
private def c2014g5 := absTableU 4 56718 c2014g5Quotes
private theorem c2014g5OK : p281.wheel.CapTable c2014g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56718 c2014g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g6Quotes : List (ℕ×ℕ) := [(2,27648),(18,27651),(16,27655),(39,27659),(10,27676),(11,27681),(5,27686),(11,27691),(2,27695),(5,27698),(8,27701),(0,27703),(20,27704),(13,27715),(8,27723),(0,27725)]
private def c2014g6 := absTableU 4 56907 c2014g6Quotes
private theorem c2014g6OK : p281.wheel.CapTable c2014g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56907 c2014g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g7Quotes : List (ℕ×ℕ) := [(11,27726),(2,27732),(2,27733),(13,27735),(32,27739),(1,27753),(16,27755),(3,27760),(1,27762),(9,27765),(19,27770),(23,27779),(1,27786),(4,27787),(11,27788),(0,27792)]
private def c2014g7 := absTableU 4 57091 c2014g7Quotes
private theorem c2014g7OK : p281.wheel.CapTable c2014g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57091 c2014g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g8Quotes : List (ℕ×ℕ) := [(27,27795),(12,27805),(22,27810),(2,27819),(8,27822),(11,27827),(5,27833),(0,27837),(0,27839),(5,27841),(6,27845),(5,27847),(17,27849),(9,27856),(0,27864),(0,27865)]
private def c2014g8 := absTableU 4 57257 c2014g8Quotes
private theorem c2014g8OK : p281.wheel.CapTable c2014g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57257 c2014g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g9Quotes : List (ℕ×ℕ) := [(16,27874),(6,27878),(1,27881),(8,27882),(10,27884),(13,27889),(22,27898),(5,27908),(20,27912),(8,27915),(6,27920),(1,27927),(14,27929),(7,27933),(2,27936),(0,27940)]
private def c2014g9 := absTableU 4 57432 c2014g9Quotes
private theorem c2014g9OK : p281.wheel.CapTable c2014g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57432 c2014g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g10Quotes : List (ℕ×ℕ) := [(14,27942),(21,27949),(28,27956),(21,27965),(2,27969),(22,27970),(0,27982),(20,27983),(3,27994),(2,27997),(7,27998),(2,28004),(10,28007),(0,28013),(0,28014),(0,28017)]
private def c2014g10 := absTableU 4 57590 c2014g10Quotes
private theorem c2014g10OK : p281.wheel.CapTable c2014g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57590 c2014g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g11Quotes : List (ℕ×ℕ) := [(1,28018),(23,28019),(4,28030),(8,28033),(32,28037),(6,28048),(1,28053),(14,28054),(2,28061),(0,28063),(7,28065),(26,28068),(5,28081),(11,28085),(2,28091),(0,28093)]
private def c2014g11 := absTableU 4 57764 c2014g11Quotes
private theorem c2014g11OK : p281.wheel.CapTable c2014g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57764 c2014g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g12Quotes : List (ℕ×ℕ) := [(1,28097),(16,28099),(11,28107),(4,28110),(15,28113),(3,28119),(12,28122),(4,28124),(4,28127),(11,28129),(9,28136),(13,28141),(3,28148),(20,28150),(10,28158),(0,28162)]
private def c2014g12 := absTableU 4 57926 c2014g12Quotes
private theorem c2014g12OK : p281.wheel.CapTable c2014g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 57926 c2014g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g13Quotes : List (ℕ×ℕ) := [(1,28165),(24,28168),(0,28178),(6,28180),(3,28181),(12,28183),(0,28186),(36,28188),(27,28202),(10,28208),(10,28212),(3,28218),(8,28220),(6,28225),(31,28228),(0,28241)]
private def c2014g13 := absTableU 4 58080 c2014g13Quotes
private theorem c2014g13OK : p281.wheel.CapTable c2014g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 58080 c2014g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g14Quotes : List (ℕ×ℕ) := [(8,28242),(2,28247),(33,28249),(6,28261),(1,28265),(8,28267),(1,28275),(12,28277),(2,28285),(34,28287),(25,28302),(21,28315),(37,28321),(10,28344),(2,28352),(0,28354)]
private def c2014g14 := absTableU 4 58275 c2014g14Quotes
private theorem c2014g14OK : p281.wheel.CapTable c2014g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 58275 c2014g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g15Quotes : List (ℕ×ℕ) := [(2,28359),(16,28361),(6,28366),(12,28372),(15,28378),(11,28387),(14,28393),(0,28401),(4,28403),(2,28404),(27,28406),(11,28419),(2,28426),(13,28427),(10,28434),(0,28441)]
private def c2014g15 := absTableU 4 58504 c2014g15Quotes
private theorem c2014g15OK : p281.wheel.CapTable c2014g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 58504 c2014g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g16Quotes : List (ℕ×ℕ) := [(24,28450),(3,28457),(10,28459),(2,28469),(3,28471),(0,28474),(16,28476),(6,28478),(32,28483),(5,28493),(5,28495),(38,28499),(9,28513),(1,28521),(1,28523),(0,28524)]
private def c2014g16 := absTableU 4 58690 c2014g16Quotes
private theorem c2014g16OK : p281.wheel.CapTable c2014g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 58690 c2014g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g17Quotes : List (ℕ×ℕ) := [(18,28526),(8,28535),(19,28537),(5,28547),(22,28550),(3,28556),(18,28560),(11,28569),(13,28573),(12,28582),(19,28586),(29,28595),(36,28608),(10,28622),(1,28627),(0,28629)]
private def c2014g17 := absTableU 4 58866 c2014g17Quotes
private theorem c2014g17OK : p281.wheel.CapTable c2014g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 58866 c2014g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g18Quotes : List (ℕ×ℕ) := [(2,28631),(23,28632),(51,28640),(5,28660),(15,28665),(0,28675),(9,28676),(0,28682),(9,28684),(16,28688),(2,28694),(17,28696),(14,28709),(30,28716),(10,28730),(0,28734)]
private def c2014g18 := absTableU 4 59112 c2014g18Quotes
private theorem c2014g18OK : p281.wheel.CapTable c2014g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 59112 c2014g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g19Quotes : List (ℕ×ℕ) := [(4,28736),(12,28738),(10,28742),(36,28751),(22,28765),(14,28772),(9,28783),(30,28787),(2,28806),(7,28808),(14,28810),(23,28815),(13,28829),(21,28836),(2,28840),(0,28843)]
private def c2014g19 := absTableU 4 59349 c2014g19Quotes
private theorem c2014g19OK : p281.wheel.CapTable c2014g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 59349 c2014g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g20Quotes : List (ℕ×ℕ) := [(43,28844),(21,28862),(29,28868),(32,28878),(31,28894),(20,28906),(16,28916),(12,28924),(4,28935),(4,28936),(2,28939),(0,28940),(34,28941),(17,28955),(71,28963),(0,29004)]
private def c2014g20 := absTableU 4 59584 c2014g20Quotes
private theorem c2014g20OK : p281.wheel.CapTable c2014g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 59584 c2014g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g21Quotes : List (ℕ×ℕ) := [(8,29021),(7,29024),(56,29028),(0,29051),(21,29052),(5,29060),(5,29063),(7,29066),(59,29070),(16,29093),(21,29105),(68,29116),(6,29145),(52,29150),(6,29169),(0,29172)]
private def c2014g21 := absTableU 4 59979 c2014g21Quotes
private theorem c2014g21OK : p281.wheel.CapTable c2014g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 59979 c2014g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g22Quotes : List (ℕ×ℕ) := [(30,29188),(14,29203),(3,29214),(9,29217),(54,29222),(23,29246),(41,29261),(38,29284),(9,29296),(64,29301),(46,29332),(0,29352),(38,29353),(22,29369),(84,29378),(0,29417)]
private def c2014g22 := absTableU 4 60365 c2014g22Quotes
private theorem c2014g22OK : p281.wheel.CapTable c2014g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 60365 c2014g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g23Quotes : List (ℕ×ℕ) := [(31,29419),(24,29433),(32,29447),(87,29462),(76,29504),(47,29532),(22,29554),(12,29567),(7,29572),(12,29578),(196,29581),(67,29666),(23,29701),(3,29710),(35,29712),(0,29728)]
private def c2014g23 := absTableU 4 60862 c2014g23Quotes
private theorem c2014g23OK : p281.wheel.CapTable c2014g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 60862 c2014g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2014g24Quotes : List (ℕ×ℕ) := [(104,29731),(162,29776),(16,29854),(15,29857),(17,29860),(272,29874),(49,30002),(305,30027),(19,30160),(0,30174)]
private def c2014g24 := absTableU 4 61554 c2014g24Quotes
private theorem c2014g24OK : p281.wheel.CapTable c2014g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 61554 c2014g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2014 := ((((c2014g0 ++ (c2014g1 ++ c2014g2)) ++ (c2014g3 ++ (c2014g4 ++ c2014g5))) ++ ((c2014g6 ++ (c2014g7 ++ c2014g8)) ++ (c2014g9 ++ (c2014g10 ++ c2014g11)))) ++ (((c2014g12 ++ (c2014g13 ++ c2014g14)) ++ (c2014g15 ++ (c2014g16 ++ c2014g17))) ++ ((c2014g18 ++ (c2014g19 ++ c2014g20)) ++ ((c2014g21 ++ c2014g22) ++ (c2014g23 ++ c2014g24)))))
theorem paid2014 : PrimeHeightJob row job step2014 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2014g0OK (PhysicalCap.append c2014g1OK c2014g2OK)) (PhysicalCap.append c2014g3OK (PhysicalCap.append c2014g4OK c2014g5OK))) (PhysicalCap.append (PhysicalCap.append c2014g6OK (PhysicalCap.append c2014g7OK c2014g8OK)) (PhysicalCap.append c2014g9OK (PhysicalCap.append c2014g10OK c2014g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2014g12OK (PhysicalCap.append c2014g13OK c2014g14OK)) (PhysicalCap.append c2014g15OK (PhysicalCap.append c2014g16OK c2014g17OK))) (PhysicalCap.append (PhysicalCap.append c2014g18OK (PhysicalCap.append c2014g19OK c2014g20OK)) (PhysicalCap.append (PhysicalCap.append c2014g21OK c2014g22OK) (PhysicalCap.append c2014g23OK c2014g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2014 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2014
end ClosedCusp.SmallWheel217
