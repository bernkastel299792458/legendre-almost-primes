import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U2To149
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1237735496508000000 228476000000 749525060000000
private def c2048g0Quotes : List (ℕ×ℕ) := [(62,7988),(10,8004),(53,8010),(50,8021),(13,8032),(14,8036),(26,8038),(15,8047),(31,8053),(15,8055),(13,8059),(30,8062),(2,8068),(28,8072),(19,8078),(0,8082)]
private def c2048g0 := absTableU 2 30182 c2048g0Quotes
private theorem c2048g0OK : p113.wheel.CapTable c2048g0 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30182 c2048g0Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g1Quotes : List (ℕ×ℕ) := [(20,8083),(8,8088),(1,8093),(18,8094),(11,8100),(14,8104),(2,8107),(2,8109),(13,8111),(26,8115),(9,8120),(1,8121),(0,8122),(29,8123),(1,8131),(0,8132)]
private def c2048g1 := absTableU 2 30580 c2048g1Quotes
private theorem c2048g1OK : p113.wheel.CapTable c2048g1 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30580 c2048g1Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g2Quotes : List (ℕ×ℕ) := [(6,8133),(8,8136),(2,8139),(0,8140),(6,8141),(7,8142),(17,8146),(14,8148),(26,8150),(4,8153),(1,8154),(7,8155),(6,8157),(1,8158),(20,8159),(0,8166)]
private def c2048g2 := absTableU 2 30761 c2048g2Quotes
private theorem c2048g2OK : p113.wheel.CapTable c2048g2 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30761 c2048g2Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g3Quotes : List (ℕ×ℕ) := [(10,8169),(3,8171),(20,8172),(1,8177),(45,8178),(5,8182),(1,8184),(12,8185),(5,8187),(4,8188),(41,8192),(19,8199),(7,8203),(1,8206),(32,8207),(0,8211)]
private def c2048g3 := absTableU 2 30910 c2048g3Quotes
private theorem c2048g3OK : p113.wheel.CapTable c2048g3 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30910 c2048g3Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g4Quotes : List (ℕ×ℕ) := [(3,8212),(2,8215),(12,8217),(13,8221),(1,8225),(0,8227),(24,8228),(2,8232),(13,8234),(4,8238),(6,8241),(3,8244),(20,8246),(5,8247),(4,8248),(0,8250)]
private def c2048g4 := absTableU 2 31136 c2048g4Quotes
private theorem c2048g4OK : p113.wheel.CapTable c2048g4 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31136 c2048g4Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g5Quotes : List (ℕ×ℕ) := [(1,8252),(8,8253),(12,8256),(3,8260),(7,8261),(4,8262),(8,8264),(0,8266),(17,8267),(5,8270),(7,8271),(16,8274),(2,8277),(3,8278),(10,8279),(0,8282)]
private def c2048g5 := absTableU 2 31270 c2048g5Quotes
private theorem c2048g5OK : p113.wheel.CapTable c2048g5 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31270 c2048g5Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g6Quotes : List (ℕ×ℕ) := [(11,8284),(0,8288),(11,8289),(1,8292),(0,8293),(2,8294),(5,8295),(1,8297),(0,8298),(1,8299),(9,8300),(2,8302),(17,8303),(1,8307),(12,8308),(0,8310)]
private def c2048g6 := absTableU 2 31398 c2048g6Quotes
private theorem c2048g6OK : p113.wheel.CapTable c2048g6 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31398 c2048g6Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g7Quotes : List (ℕ×ℕ) := [(5,8313),(0,8314),(5,8315),(4,8317),(0,8318),(6,8319),(11,8320),(6,8324),(2,8325),(1,8326),(9,8327),(2,8329),(12,8331),(7,8333),(3,8334),(0,8335)]
private def c2048g7 := absTableU 2 31497 c2048g7Quotes
private theorem c2048g7OK : p113.wheel.CapTable c2048g7 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31497 c2048g7Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g8Quotes : List (ℕ×ℕ) := [(23,8337),(4,8340),(2,8342),(5,8343),(17,8344),(2,8349),(3,8351),(14,8352),(17,8357),(1,8360),(3,8361),(1,8363),(17,8364),(1,8367),(8,8368),(0,8369)]
private def c2048g8 := absTableU 2 31594 c2048g8Quotes
private theorem c2048g8OK : p113.wheel.CapTable c2048g8 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31594 c2048g8Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g9Quotes : List (ℕ×ℕ) := [(8,8370),(8,8372),(7,8375),(16,8377),(3,8380),(2,8382),(2,8383),(1,8385),(40,8386),(4,8394),(2,8396),(0,8399),(32,8400),(7,8404),(3,8405),(0,8407)]
private def c2048g9 := absTableU 2 31735 c2048g9Quotes
private theorem c2048g9OK : p113.wheel.CapTable c2048g9 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31735 c2048g9Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g10Quotes : List (ℕ×ℕ) := [(7,8408),(1,8411),(23,8412),(1,8416),(8,8417),(12,8421),(4,8426),(0,8428),(2,8429),(22,8430),(0,8434),(5,8435),(1,8436),(1,8437),(9,8438),(0,8440)]
private def c2048g10 := absTableU 2 31887 c2048g10Quotes
private theorem c2048g10OK : p113.wheel.CapTable c2048g10 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31887 c2048g10Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g11Quotes : List (ℕ×ℕ) := [(3,8444),(1,8445),(6,8446),(13,8448),(0,8452),(7,8453),(8,8454),(3,8455),(14,8456),(1,8458),(34,8459),(6,8463),(0,8465),(1,8467),(26,8468),(0,8473)]
private def c2048g11 := absTableU 2 32007 c2048g11Quotes
private theorem c2048g11OK : p113.wheel.CapTable c2048g11 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32007 c2048g11Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g12Quotes : List (ℕ×ℕ) := [(5,8474),(20,8476),(2,8478),(5,8480),(7,8481),(1,8482),(5,8483),(17,8485),(6,8490),(9,8492),(12,8495),(1,8498),(9,8499),(14,8503),(41,8508),(0,8516)]
private def c2048g12 := absTableU 2 32151 c2048g12Quotes
private theorem c2048g12OK : p113.wheel.CapTable c2048g12 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32151 c2048g12Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g13Quotes : List (ℕ×ℕ) := [(23,8517),(3,8521),(2,8522),(4,8523),(15,8526),(0,8527),(2,8528),(6,8530),(30,8534),(10,8543),(13,8546),(4,8550),(4,8551),(0,8553),(29,8554),(0,8562)]
private def c2048g13 := absTableU 2 32322 c2048g13Quotes
private theorem c2048g13OK : p113.wheel.CapTable c2048g13 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32322 c2048g13Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g14Quotes : List (ℕ×ℕ) := [(6,8563),(1,8564),(4,8566),(16,8567),(2,8569),(4,8571),(30,8573),(13,8576),(5,8579),(12,8581),(13,8584),(27,8588),(5,8595),(1,8598),(11,8600),(0,8605)]
private def c2048g14 := absTableU 2 32496 c2048g14Quotes
private theorem c2048g14OK : p113.wheel.CapTable c2048g14 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32496 c2048g14Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g15Quotes : List (ℕ×ℕ) := [(14,8608),(13,8612),(18,8613),(26,8617),(2,8624),(11,8625),(5,8626),(22,8628),(6,8631),(16,8634),(0,8638),(20,8639),(31,8646),(5,8650),(24,8651),(0,8658)]
private def c2048g15 := absTableU 2 32665 c2048g15Quotes
private theorem c2048g15OK : p113.wheel.CapTable c2048g15 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32665 c2048g15Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g16Quotes : List (ℕ×ℕ) := [(26,8668),(13,8673),(34,8676),(1,8680),(2,8681),(24,8682),(11,8689),(19,8693),(7,8697),(29,8701),(25,8708),(22,8714),(3,8719),(19,8720),(24,8723),(0,8728)]
private def c2048g16 := absTableU 2 32937 c2048g16Quotes
private theorem c2048g16OK : p113.wheel.CapTable c2048g16 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32937 c2048g16Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g17Quotes : List (ℕ×ℕ) := [(0,8733),(4,8734),(4,8735),(74,8737),(34,8760),(4,8768),(36,8771),(39,8776),(22,8785),(24,8792),(30,8801),(17,8809),(24,8813),(47,8819),(36,8837),(0,8845)]
private def c2048g17 := absTableU 2 33237 c2048g17Quotes
private theorem c2048g17OK : p113.wheel.CapTable c2048g17 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33237 c2048g17Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g18Quotes : List (ℕ×ℕ) := [(16,8860),(24,8862),(92,8867),(71,8887),(45,8902),(105,8918),(0,8948)]
private def c2048g18 := absTableU 2 33696 c2048g18Quotes
private theorem c2048g18OK : p113.wheel.CapTable c2048g18 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33696 c2048g18Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def box2048 := ((((c2048g0 ++ c2048g1) ++ (c2048g2 ++ c2048g3)) ++ ((c2048g4 ++ c2048g5) ++ (c2048g6 ++ (c2048g7 ++ c2048g8)))) ++ (((c2048g9 ++ c2048g10) ++ (c2048g11 ++ (c2048g12 ++ c2048g13))) ++ ((c2048g14 ++ c2048g15) ++ (c2048g16 ++ (c2048g17 ++ c2048g18)))))
theorem paid2048 : PrimeHeightJob row job step2048 :=
  RowWheel.cap_paid (domain:=p113.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2048g0OK c2048g1OK) (PhysicalCap.append c2048g2OK c2048g3OK)) (PhysicalCap.append (PhysicalCap.append c2048g4OK c2048g5OK) (PhysicalCap.append c2048g6OK (PhysicalCap.append c2048g7OK c2048g8OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2048g9OK c2048g10OK) (PhysicalCap.append c2048g11OK (PhysicalCap.append c2048g12OK c2048g13OK))) (PhysicalCap.append (PhysicalCap.append c2048g14OK c2048g15OK) (PhysicalCap.append c2048g16OK (PhysicalCap.append c2048g17OK c2048g18OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1235038872546000000 227962000000 748963693000000
private def c2050g0Quotes : List (ℕ×ℕ) := [(75,7468),(5,7487),(74,7488),(10,7507),(65,7510),(1,7527),(4,7528),(5,7529),(62,7531),(8,7546),(14,7547),(8,7551),(40,7552),(4,7563),(18,7565),(0,7570)]
private def c2050g0 := absTableU 2 28074 c2050g0Quotes
private theorem c2050g0OK : p109.wheel.CapTable c2050g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28074 c2050g0Quotes (by decide +kernel)
private def c2050g1Quotes : List (ℕ×ℕ) := [(10,7573),(20,7576),(12,7582),(2,7586),(0,7587),(27,7588),(12,7594),(1,7601),(4,7602),(14,7603),(30,7606),(13,7612),(2,7615),(2,7616),(33,7617),(0,7623)]
private def c2050g1 := absTableU 2 28493 c2050g1Quotes
private theorem c2050g1OK : p109.wheel.CapTable c2050g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28493 c2050g1Quotes (by decide +kernel)
private def c2050g2Quotes : List (ℕ×ℕ) := [(2,7624),(3,7625),(3,7626),(16,7628),(4,7633),(0,7635),(3,7636),(4,7637),(2,7640),(2,7642),(23,7643),(7,7647),(14,7648),(15,7651),(4,7654),(0,7656)]
private def c2050g2 := absTableU 2 28692 c2050g2Quotes
private theorem c2050g2OK : p109.wheel.CapTable c2050g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28692 c2050g2Quotes (by decide +kernel)
private def c2050g3Quotes : List (ℕ×ℕ) := [(8,7658),(34,7661),(18,7664),(1,7667),(6,7669),(14,7671),(2,7675),(11,7676),(1,7678),(11,7679),(2,7683),(7,7684),(6,7685),(3,7688),(8,7690),(0,7692)]
private def c2050g3 := absTableU 2 28813 c2050g3Quotes
private theorem c2050g3OK : p109.wheel.CapTable c2050g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28813 c2050g3Quotes (by decide +kernel)
private def c2050g4Quotes : List (ℕ×ℕ) := [(2,7693),(17,7694),(12,7697),(4,7699),(2,7700),(2,7701),(14,7702),(15,7707),(1,7710),(7,7712),(8,7714),(15,7715),(16,7720),(7,7722),(2,7723),(0,7725)]
private def c2050g4 := absTableU 2 28962 c2050g4Quotes
private theorem c2050g4OK : p109.wheel.CapTable c2050g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28962 c2050g4Quotes (by decide +kernel)
private def c2050g5Quotes : List (ℕ×ℕ) := [(1,7727),(0,7728),(10,7729),(5,7731),(29,7734),(5,7736),(5,7738),(0,7740),(5,7741),(4,7744),(6,7745),(16,7747),(1,7752),(3,7754),(2,7755),(0,7756)]
private def c2050g5 := absTableU 2 29113 c2050g5Quotes
private theorem c2050g5OK : p109.wheel.CapTable c2050g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29113 c2050g5Quotes (by decide +kernel)
private def c2050g6Quotes : List (ℕ×ℕ) := [(3,7757),(11,7758),(9,7761),(0,7762),(19,7763),(2,7764),(12,7765),(13,7768),(6,7769),(4,7772),(5,7775),(0,7779),(4,7780),(3,7781),(5,7783),(0,7784)]
private def c2050g6 := absTableU 2 29221 c2050g6Quotes
private theorem c2050g6OK : p109.wheel.CapTable c2050g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29221 c2050g6Quotes (by decide +kernel)
private def c2050g7Quotes : List (ℕ×ℕ) := [(5,7785),(7,7787),(6,7789),(4,7791),(0,7792),(24,7793),(0,7797),(11,7798),(0,7799),(8,7800),(6,7802),(7,7803),(7,7804),(5,7806),(6,7807),(0,7810)]
private def c2050g7 := absTableU 2 29338 c2050g7Quotes
private theorem c2050g7OK : p109.wheel.CapTable c2050g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29338 c2050g7Quotes (by decide +kernel)
private def c2050g8Quotes : List (ℕ×ℕ) := [(1,7812),(6,7813),(0,7816),(1,7818),(4,7819),(2,7821),(0,7822),(28,7823),(0,7826),(8,7827),(7,7829),(6,7831),(22,7833),(3,7835),(5,7836),(0,7838)]
private def c2050g8 := absTableU 2 29455 c2050g8Quotes
private theorem c2050g8OK : p109.wheel.CapTable c2050g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29455 c2050g8Quotes (by decide +kernel)
private def c2050g9Quotes : List (ℕ×ℕ) := [(1,7839),(10,7840),(1,7841),(6,7842),(3,7845),(14,7848),(4,7849),(1,7850),(7,7851),(17,7852),(6,7855),(3,7856),(2,7857),(19,7859),(1,7864),(0,7865)]
private def c2050g9 := absTableU 2 29570 c2050g9Quotes
private theorem c2050g9OK : p109.wheel.CapTable c2050g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29570 c2050g9Quotes (by decide +kernel)
private def c2050g10Quotes : List (ℕ×ℕ) := [(19,7867),(3,7873),(0,7874),(16,7875),(7,7879),(1,7880),(32,7881),(4,7888),(3,7890),(7,7892),(2,7894),(11,7896),(0,7898),(6,7899),(9,7901),(0,7902)]
private def c2050g10 := absTableU 2 29688 c2050g10Quotes
private theorem c2050g10OK : p109.wheel.CapTable c2050g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29688 c2050g10Quotes (by decide +kernel)
private def c2050g11Quotes : List (ℕ×ℕ) := [(14,7903),(5,7905),(10,7907),(1,7910),(6,7911),(11,7913),(7,7917),(10,7919),(8,7922),(1,7924),(23,7925),(9,7928),(1,7931),(32,7932),(6,7937),(0,7938)]
private def c2050g11 := absTableU 2 29824 c2050g11Quotes
private theorem c2050g11OK : p109.wheel.CapTable c2050g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29824 c2050g11Quotes (by decide +kernel)
private def c2050g12Quotes : List (ℕ×ℕ) := [(4,7940),(31,7942),(5,7946),(2,7949),(2,7950),(7,7953),(5,7955),(7,7956),(3,7959),(5,7961),(23,7964),(7,7967),(4,7970),(32,7972),(1,7980),(0,7981)]
private def c2050g12 := absTableU 2 29997 c2050g12Quotes
private theorem c2050g12OK : p109.wheel.CapTable c2050g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29997 c2050g12Quotes (by decide +kernel)
private def c2050g13Quotes : List (ℕ×ℕ) := [(9,7987),(3,7989),(5,7991),(6,7993),(7,7994),(24,7996),(11,8000),(4,8005),(9,8007),(6,8012),(17,8014),(7,8016),(9,8018),(13,8020),(36,8024),(0,8031)]
private def c2050g13 := absTableU 2 30168 c2050g13Quotes
private theorem c2050g13OK : p109.wheel.CapTable c2050g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30168 c2050g13Quotes (by decide +kernel)
private def c2050g14Quotes : List (ℕ×ℕ) := [(5,8032),(30,8034),(36,8041),(3,8053),(34,8055),(26,8059),(18,8064),(1,8067),(3,8069),(5,8070),(1,8071),(0,8074),(71,8075),(21,8091),(6,8100),(0,8102)]
private def c2050g14 := absTableU 2 30355 c2050g14Quotes
private theorem c2050g14OK : p109.wheel.CapTable c2050g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30355 c2050g14Quotes (by decide +kernel)
private def c2050g15Quotes : List (ℕ×ℕ) := [(1,8103),(24,8104),(19,8110),(2,8118),(14,8119),(2,8120),(5,8121),(42,8123),(1,8134),(15,8135),(28,8138),(67,8148),(29,8158),(3,8165),(7,8167),(0,8170)]
private def c2050g15 := absTableU 2 30631 c2050g15Quotes
private theorem c2050g15OK : p109.wheel.CapTable c2050g15 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30631 c2050g15Quotes (by decide +kernel)
private def c2050g16Quotes : List (ℕ×ℕ) := [(3,8174),(68,8175),(80,8184),(12,8203),(47,8206),(9,8215),(54,8221),(59,8237),(16,8252),(58,8258),(20,8273),(76,8279),(19,8301),(170,8308),(23,8347),(0,8354)]
private def c2050g16 := absTableU 2 30921 c2050g16Quotes
private theorem c2050g16OK : p109.wheel.CapTable c2050g16 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30921 c2050g16Quotes (by decide +kernel)
def box2050 := ((((c2050g0 ++ c2050g1) ++ (c2050g2 ++ c2050g3)) ++ ((c2050g4 ++ c2050g5) ++ (c2050g6 ++ c2050g7))) ++ (((c2050g8 ++ c2050g9) ++ (c2050g10 ++ c2050g11)) ++ ((c2050g12 ++ c2050g13) ++ (c2050g14 ++ (c2050g15 ++ c2050g16)))))
theorem paid2050 : PrimeHeightJob row job step2050 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2050g0OK c2050g1OK) (PhysicalCap.append c2050g2OK c2050g3OK)) (PhysicalCap.append (PhysicalCap.append c2050g4OK c2050g5OK) (PhysicalCap.append c2050g6OK c2050g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2050g8OK c2050g9OK) (PhysicalCap.append c2050g10OK c2050g11OK)) (PhysicalCap.append (PhysicalCap.append c2050g12OK c2050g13OK) (PhysicalCap.append c2050g14OK (PhysicalCap.append c2050g15OK c2050g16OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1232986218323000000 227451000000 748403166000000
private def c2052g0Quotes : List (ℕ×ℕ) := [(90,6986),(11,7006),(48,7010),(23,7025),(16,7032),(32,7037),(35,7046),(21,7055),(15,7061),(4,7064),(37,7066),(20,7078),(9,7082),(21,7084),(1,7086),(0,7087)]
private def c2052g0 := absTableU 2 26120 c2052g0Quotes
private theorem c2052g0OK : p109.wheel.CapTable c2052g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26120 c2052g0Quotes (by decide +kernel)
private def c2052g1Quotes : List (ℕ×ℕ) := [(1,7099),(8,7100),(29,7103),(15,7112),(35,7116),(14,7124),(10,7126),(37,7131),(2,7139),(11,7140),(9,7144),(0,7148),(23,7149),(20,7155),(11,7162),(0,7165)]
private def c2052g1 := absTableU 2 26578 c2052g1Quotes
private theorem c2052g1OK : p109.wheel.CapTable c2052g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26578 c2052g1Quotes (by decide +kernel)
private def c2052g2Quotes : List (ℕ×ℕ) := [(6,7168),(13,7170),(2,7173),(11,7175),(8,7177),(8,7179),(2,7181),(3,7182),(16,7184),(17,7189),(3,7192),(2,7193),(13,7194),(3,7197),(7,7198),(0,7202)]
private def c2052g2 := absTableU 2 26829 c2052g2Quotes
private theorem c2052g2OK : p109.wheel.CapTable c2052g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26829 c2052g2Quotes (by decide +kernel)
private def c2052g3Quotes : List (ℕ×ℕ) := [(6,7204),(4,7207),(2,7209),(2,7212),(9,7214),(20,7216),(13,7217),(2,7222),(2,7223),(13,7224),(0,7228),(3,7229),(1,7230),(17,7231),(3,7235),(0,7238)]
private def c2052g3 := absTableU 2 26988 c2052g3Quotes
private theorem c2052g3OK : p109.wheel.CapTable c2052g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26988 c2052g3Quotes (by decide +kernel)
private def c2052g4Quotes : List (ℕ×ℕ) := [(6,7239),(2,7241),(12,7242),(2,7246),(8,7247),(23,7248),(3,7250),(1,7252),(12,7253),(23,7254),(5,7259),(4,7260),(3,7261),(5,7262),(4,7264),(0,7266)]
private def c2052g4 := absTableU 2 27103 c2052g4Quotes
private theorem c2052g4OK : p109.wheel.CapTable c2052g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27103 c2052g4Quotes (by decide +kernel)
private def c2052g5Quotes : List (ℕ×ℕ) := [(4,7267),(0,7269),(8,7270),(37,7275),(12,7280),(10,7282),(0,7285),(10,7286),(3,7287),(1,7289),(0,7290),(11,7291),(16,7292),(4,7296),(3,7299),(0,7300)]
private def c2052g5 := absTableU 2 27238 c2052g5Quotes
private theorem c2052g5OK : p109.wheel.CapTable c2052g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27238 c2052g5Quotes (by decide +kernel)
private def c2052g6Quotes : List (ℕ×ℕ) := [(4,7303),(10,7305),(16,7307),(8,7311),(0,7314),(6,7316),(1,7318),(4,7319),(15,7320),(6,7324),(1,7326),(30,7328),(4,7332),(17,7333),(6,7340),(0,7341)]
private def c2052g6 := absTableU 2 27393 c2052g6Quotes
private theorem c2052g6OK : p109.wheel.CapTable c2052g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27393 c2052g6Quotes (by decide +kernel)
private def c2052g7Quotes : List (ℕ×ℕ) := [(2,7342),(3,7343),(4,7345),(0,7347),(7,7348),(5,7350),(0,7352),(12,7353),(1,7357),(22,7358),(50,7363),(2,7368),(2,7369),(39,7371),(4,7376),(0,7378)]
private def c2052g7 := absTableU 2 27537 c2052g7Quotes
private theorem c2052g7OK : p109.wheel.CapTable c2052g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27537 c2052g7Quotes (by decide +kernel)
private def c2052g8Quotes : List (ℕ×ℕ) := [(8,7380),(1,7382),(2,7383),(11,7385),(9,7388),(2,7391),(16,7392),(4,7397),(34,7400),(23,7408),(1,7410),(24,7412),(13,7416),(5,7423),(18,7426),(0,7431)]
private def c2052g8 := absTableU 2 27709 c2052g8Quotes
private theorem c2052g8OK : p109.wheel.CapTable c2052g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27709 c2052g8Quotes (by decide +kernel)
private def c2052g9Quotes : List (ℕ×ℕ) := [(0,7433),(3,7434),(2,7435),(7,7437),(26,7438),(1,7440),(18,7441),(40,7445),(18,7453),(18,7458),(15,7464),(14,7468),(21,7470),(32,7478),(5,7485),(0,7487)]
private def c2052g9 := absTableU 2 27915 c2052g9Quotes
private theorem c2052g9OK : p109.wheel.CapTable c2052g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27915 c2052g9Quotes (by decide +kernel)
private def c2052g10Quotes : List (ℕ×ℕ) := [(14,7488),(4,7492),(44,7495),(9,7501),(1,7507),(15,7508),(1,7513),(11,7514),(20,7518),(30,7521),(15,7529),(18,7534),(24,7538),(8,7545),(14,7546),(0,7549)]
private def c2052g10 := absTableU 2 28156 c2052g10Quotes
private theorem c2052g10OK : p109.wheel.CapTable c2052g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28156 c2052g10Quotes (by decide +kernel)
private def c2052g11Quotes : List (ℕ×ℕ) := [(22,7550),(15,7555),(21,7559),(3,7565),(35,7566),(2,7575),(31,7577),(11,7586),(54,7591),(6,7606),(37,7608),(41,7615),(2,7624),(15,7625),(2,7630),(0,7631)]
private def c2052g11 := absTableU 2 28402 c2052g11Quotes
private theorem c2052g11OK : p109.wheel.CapTable c2052g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28402 c2052g11Quotes (by decide +kernel)
private def c2052g12Quotes : List (ℕ×ℕ) := [(62,7643),(72,7654),(22,7669),(2,7675),(16,7676),(45,7680),(133,7695),(12,7724),(1,7727),(29,7728),(168,7736),(2,7778),(7,7780),(89,7783),(0,7803)]
private def c2052g12 := absTableU 2 28741 c2052g12Quotes
private theorem c2052g12OK : p109.wheel.CapTable c2052g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28741 c2052g12Quotes (by decide +kernel)
def box2052 := (((c2052g0 ++ (c2052g1 ++ c2052g2)) ++ (c2052g3 ++ (c2052g4 ++ c2052g5))) ++ ((c2052g6 ++ (c2052g7 ++ c2052g8)) ++ ((c2052g9 ++ c2052g10) ++ (c2052g11 ++ c2052g12))))
theorem paid2052 : PrimeHeightJob row job step2052 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2052g0OK (PhysicalCap.append c2052g1OK c2052g2OK)) (PhysicalCap.append c2052g3OK (PhysicalCap.append c2052g4OK c2052g5OK))) (PhysicalCap.append (PhysicalCap.append c2052g6OK (PhysicalCap.append c2052g7OK c2052g8OK)) (PhysicalCap.append (PhysicalCap.append c2052g9OK c2052g10OK) (PhysicalCap.append c2052g11OK c2052g12OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2052 rfl (by decide +kernel) (by decide +kernel)
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1230229458980000000 226941000000 747843478000000
private def c2054g0Quotes : List (ℕ×ℕ) := [(67,6533),(15,6550),(72,6553),(12,6568),(19,6570),(37,6576),(16,6587),(23,6592),(23,6597),(0,6604),(5,6605),(40,6608),(29,6616),(3,6623),(2,6624),(0,6625)]
private def c2054g0 := absTableU 2 24280 c2054g0Quotes
private theorem c2054g0OK : p109.wheel.CapTable c2054g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24280 c2054g0Quotes (by decide +kernel)
private def c2054g1Quotes : List (ℕ×ℕ) := [(17,6628),(27,6632),(13,6641),(14,6644),(20,6648),(0,6652),(20,6653),(22,6659),(11,6663),(7,6665),(8,6667),(30,6671),(4,6677),(29,6679),(30,6682),(0,6690)]
private def c2054g1 := absTableU 2 24670 c2054g1Quotes
private theorem c2054g1OK : p109.wheel.CapTable c2054g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24670 c2054g1Quotes (by decide +kernel)
private def c2054g2Quotes : List (ℕ×ℕ) := [(8,6696),(0,6697),(0,6698),(17,6699),(20,6702),(18,6708),(17,6714),(7,6717),(5,6720),(34,6724),(6,6729),(3,6731),(1,6733),(20,6734),(14,6737),(0,6741)]
private def c2054g2 := absTableU 2 24952 c2054g2Quotes
private theorem c2054g2OK : p109.wheel.CapTable c2054g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24952 c2054g2Quotes (by decide +kernel)
private def c2054g3Quotes : List (ℕ×ℕ) := [(9,6742),(7,6745),(6,6748),(1,6750),(3,6751),(6,6753),(7,6755),(4,6758),(9,6761),(4,6763),(9,6767),(4,6769),(3,6770),(23,6772),(8,6776),(0,6779)]
private def c2054g3 := absTableU 2 25140 c2054g3Quotes
private theorem c2054g3OK : p109.wheel.CapTable c2054g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25140 c2054g3Quotes (by decide +kernel)
private def c2054g4Quotes : List (ℕ×ℕ) := [(6,6780),(17,6782),(5,6785),(1,6787),(21,6788),(4,6793),(0,6794),(4,6795),(9,6796),(4,6799),(6,6801),(3,6803),(8,6804),(6,6807),(2,6808),(0,6810)]
private def c2054g4 := absTableU 2 25260 c2054g4Quotes
private theorem c2054g4OK : p109.wheel.CapTable c2054g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25260 c2054g4Quotes (by decide +kernel)
private def c2054g5Quotes : List (ℕ×ℕ) := [(10,6811),(9,6814),(1,6815),(1,6817),(17,6818),(10,6821),(2,6825),(3,6826),(19,6827),(0,6832),(1,6833),(14,6834),(1,6838),(1,6839),(8,6840),(0,6841)]
private def c2054g5 := absTableU 2 25374 c2054g5Quotes
private theorem c2054g5OK : p109.wheel.CapTable c2054g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25374 c2054g5Quotes (by decide +kernel)
private def c2054g6Quotes : List (ℕ×ℕ) := [(4,6843),(4,6845),(7,6847),(2,6849),(3,6850),(0,6851),(1,6852),(4,6853),(15,6855),(14,6856),(2,6859),(8,6860),(23,6862),(1,6864),(20,6865),(0,6866)]
private def c2054g6 := absTableU 2 25490 c2054g6Quotes
private theorem c2054g6OK : p109.wheel.CapTable c2054g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25490 c2054g6Quotes (by decide +kernel)
private def c2054g7Quotes : List (ℕ×ℕ) := [(8,6867),(1,6869),(2,6871),(13,6872),(8,6874),(31,6875),(1,6882),(10,6883),(17,6885),(2,6888),(5,6889),(10,6891),(6,6893),(4,6895),(1,6897),(0,6899)]
private def c2054g7 := absTableU 2 25614 c2054g7Quotes
private theorem c2054g7OK : p109.wheel.CapTable c2054g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25614 c2054g7Quotes (by decide +kernel)
private def c2054g8Quotes : List (ℕ×ℕ) := [(0,6902),(31,6903),(2,6912),(2,6913),(3,6915),(23,6916),(11,6920),(2,6921),(1,6922),(18,6923),(4,6925),(6,6926),(19,6927),(12,6931),(4,6936),(0,6937)]
private def c2054g8 := absTableU 2 25752 c2054g8Quotes
private theorem c2054g8OK : p109.wheel.CapTable c2054g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25752 c2054g8Quotes (by decide +kernel)
private def c2054g9Quotes : List (ℕ×ℕ) := [(11,6939),(15,6941),(5,6946),(19,6947),(12,6950),(6,6954),(0,6958),(8,6959),(9,6960),(49,6963),(18,6973),(17,6976),(19,6978),(5,6983),(1,6985),(0,6986)]
private def c2054g9 := absTableU 2 25911 c2054g9Quotes
private theorem c2054g9OK : p109.wheel.CapTable c2054g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25911 c2054g9Quotes (by decide +kernel)
private def c2054g10Quotes : List (ℕ×ℕ) := [(1,6987),(20,6988),(6,6993),(55,6996),(3,7005),(14,7007),(27,7011),(14,7021),(3,7024),(5,7026),(8,7027),(1,7028),(5,7030),(21,7033),(5,7038),(0,7039)]
private def c2054g10 := absTableU 2 26123 c2054g10Quotes
private theorem c2054g10OK : p109.wheel.CapTable c2054g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26123 c2054g10Quotes (by decide +kernel)
private def c2054g11Quotes : List (ℕ×ℕ) := [(19,7052),(3,7056),(32,7058),(11,7067),(37,7071),(5,7081),(6,7082),(2,7083),(23,7084),(17,7087),(10,7091),(62,7095),(19,7108),(63,7114),(2,7129),(0,7131)]
private def c2054g11 := absTableU 2 26371 c2054g11Quotes
private theorem c2054g11OK : p109.wheel.CapTable c2054g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26371 c2054g11Quotes (by decide +kernel)
private def c2054g12Quotes : List (ℕ×ℕ) := [(4,7132),(2,7135),(26,7136),(54,7139),(27,7157),(32,7165),(22,7174),(8,7179),(6,7181),(33,7184),(66,7192),(14,7206),(9,7214),(40,7216),(14,7224),(0,7229)]
private def c2054g12 := absTableU 2 26700 c2054g12Quotes
private theorem c2054g12OK : p109.wheel.CapTable c2054g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26700 c2054g12Quotes (by decide +kernel)
private def c2054g13Quotes : List (ℕ×ℕ) := [(122,7234),(38,7260),(3,7273),(83,7276),(0,7292)]
private def c2054g13 := absTableU 2 27088 c2054g13Quotes
private theorem c2054g13OK : p109.wheel.CapTable c2054g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27088 c2054g13Quotes (by decide +kernel)
def box2054 := (((c2054g0 ++ (c2054g1 ++ c2054g2)) ++ ((c2054g3 ++ c2054g4) ++ (c2054g5 ++ c2054g6))) ++ ((c2054g7 ++ (c2054g8 ++ c2054g9)) ++ ((c2054g10 ++ c2054g11) ++ (c2054g12 ++ c2054g13))))
theorem paid2054 : PrimeHeightJob row job step2054 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2054g0OK (PhysicalCap.append c2054g1OK c2054g2OK)) (PhysicalCap.append (PhysicalCap.append c2054g3OK c2054g4OK) (PhysicalCap.append c2054g5OK c2054g6OK))) (PhysicalCap.append (PhysicalCap.append c2054g7OK (PhysicalCap.append c2054g8OK c2054g9OK)) (PhysicalCap.append (PhysicalCap.append c2054g10OK c2054g11OK) (PhysicalCap.append c2054g12OK c2054g13OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1225271270569000000 226432000000 747284626000000
private def c2056g0Quotes : List (ℕ×ℕ) := [(54,6097),(17,6108),(34,6114),(17,6124),(11,6127),(37,6131),(7,6139),(1,6142),(15,6143),(41,6148),(1,6156),(14,6159),(36,6164),(2,6171),(1,6172),(0,6173)]
private def c2056g0 := absTableU 2 22545 c2056g0Quotes
private theorem c2056g0OK : p109.wheel.CapTable c2056g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22545 c2056g0Quotes (by decide +kernel)
private def c2056g1Quotes : List (ℕ×ℕ) := [(1,6174),(16,6175),(23,6181),(1,6184),(9,6185),(4,6187),(5,6188),(2,6190),(15,6193),(10,6197),(7,6198),(12,6199),(11,6203),(8,6207),(29,6211),(0,6215)]
private def c2056g1 := absTableU 2 22851 c2056g1Quotes
private theorem c2056g1OK : p109.wheel.CapTable c2056g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22851 c2056g1Quotes (by decide +kernel)
private def c2056g2Quotes : List (ℕ×ℕ) := [(12,6216),(1,6220),(12,6221),(14,6225),(4,6229),(8,6230),(6,6232),(14,6234),(3,6236),(1,6239),(10,6240),(2,6244),(10,6245),(9,6248),(2,6249),(0,6252)]
private def c2056g2 := absTableU 2 23025 c2056g2Quotes
private theorem c2056g2OK : p109.wheel.CapTable c2056g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23025 c2056g2Quotes (by decide +kernel)
private def c2056g3Quotes : List (ℕ×ℕ) := [(19,6253),(1,6254),(7,6256),(10,6258),(1,6260),(2,6261),(11,6262),(0,6263),(25,6264),(24,6266),(2,6272),(4,6273),(6,6275),(20,6278),(29,6283),(0,6287)]
private def c2056g3 := absTableU 2 23150 c2056g3Quotes
private theorem c2056g3OK : p109.wheel.CapTable c2056g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23150 c2056g3Quotes (by decide +kernel)
private def c2056g4Quotes : List (ℕ×ℕ) := [(0,6289),(2,6290),(4,6291),(0,6293),(7,6294),(9,6296),(13,6300),(1,6303),(2,6304),(6,6305),(2,6308),(9,6309),(13,6310),(2,6314),(2,6315),(0,6316)]
private def c2056g4 := absTableU 2 23331 c2056g4Quotes
private theorem c2056g4OK : p109.wheel.CapTable c2056g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23331 c2056g4Quotes (by decide +kernel)
private def c2056g5Quotes : List (ℕ×ℕ) := [(26,6317),(5,6318),(16,6319),(2,6322),(2,6323),(6,6325),(5,6328),(19,6329),(0,6333),(11,6334),(1,6336),(0,6337),(11,6338),(14,6341),(1,6344),(0,6345)]
private def c2056g5 := absTableU 2 23419 c2056g5Quotes
private theorem c2056g5OK : p109.wheel.CapTable c2056g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23419 c2056g5Quotes (by decide +kernel)
private def c2056g6Quotes : List (ℕ×ℕ) := [(4,6346),(2,6348),(3,6350),(20,6352),(14,6353),(1,6357),(2,6358),(2,6359),(1,6361),(3,6362),(0,6364),(7,6365),(2,6367),(1,6369),(6,6370),(0,6371)]
private def c2056g6 := absTableU 2 23557 c2056g6Quotes
private theorem c2056g6OK : p109.wheel.CapTable c2056g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23557 c2056g6Quotes (by decide +kernel)
private def c2056g7Quotes : List (ℕ×ℕ) := [(11,6373),(2,6375),(2,6376),(1,6377),(3,6378),(1,6379),(18,6380),(19,6382),(8,6387),(0,6389),(2,6391),(10,6393),(2,6395),(23,6397),(0,6400),(0,6401)]
private def c2056g7 := absTableU 2 23656 c2056g7Quotes
private theorem c2056g7OK : p109.wheel.CapTable c2056g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23656 c2056g7Quotes (by decide +kernel)
private def c2056g8Quotes : List (ℕ×ℕ) := [(4,6404),(10,6406),(6,6409),(10,6411),(3,6414),(21,6416),(1,6417),(8,6418),(15,6421),(9,6425),(3,6426),(3,6427),(1,6429),(3,6431),(1,6432),(0,6433)]
private def c2056g8 := absTableU 2 23779 c2056g8Quotes
private theorem c2056g8OK : p109.wheel.CapTable c2056g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23779 c2056g8Quotes (by decide +kernel)
private def c2056g9Quotes : List (ℕ×ℕ) := [(9,6434),(32,6439),(14,6444),(7,6448),(8,6449),(4,6450),(0,6452),(11,6453),(26,6456),(1,6464),(3,6465),(5,6466),(0,6469),(2,6470),(3,6471),(0,6472)]
private def c2056g9 := absTableU 2 23905 c2056g9Quotes
private theorem c2056g9OK : p109.wheel.CapTable c2056g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23905 c2056g9Quotes (by decide +kernel)
private def c2056g10Quotes : List (ℕ×ℕ) := [(14,6473),(6,6477),(27,6479),(13,6481),(1,6484),(10,6485),(1,6488),(4,6489),(1,6490),(20,6492),(2,6497),(6,6498),(4,6501),(24,6503),(1,6509),(0,6510)]
private def c2056g10 := absTableU 2 24046 c2056g10Quotes
private theorem c2056g10OK : p109.wheel.CapTable c2056g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24046 c2056g10Quotes (by decide +kernel)
private def c2056g11Quotes : List (ℕ×ℕ) := [(8,6512),(11,6513),(14,6517),(10,6521),(12,6522),(1,6527),(1,6528),(2,6529),(2,6530),(5,6532),(25,6533),(21,6538),(1,6541),(0,6542),(9,6543),(0,6546)]
private def c2056g11 := absTableU 2 24201 c2056g11Quotes
private theorem c2056g11OK : p109.wheel.CapTable c2056g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24201 c2056g11Quotes (by decide +kernel)
private def c2056g12Quotes : List (ℕ×ℕ) := [(15,6550),(11,6553),(1,6555),(12,6556),(7,6559),(35,6561),(1,6567),(7,6568),(5,6569),(16,6571),(1,6575),(24,6576),(8,6581),(3,6585),(16,6587),(0,6592)]
private def c2056g12 := absTableU 2 24348 c2056g12Quotes
private theorem c2056g12OK : p109.wheel.CapTable c2056g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24348 c2056g12Quotes (by decide +kernel)
private def c2056g13Quotes : List (ℕ×ℕ) := [(12,6593),(7,6596),(2,6597),(0,6598),(5,6599),(33,6601),(30,6613),(3,6617),(17,6618),(1,6621),(19,6622),(19,6627),(4,6632),(23,6635),(14,6642),(0,6645)]
private def c2056g13 := absTableU 2 24528 c2056g13Quotes
private theorem c2056g13OK : p109.wheel.CapTable c2056g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24528 c2056g13Quotes (by decide +kernel)
private def c2056g14Quotes : List (ℕ×ℕ) := [(17,6647),(23,6651),(6,6658),(37,6660),(16,6667),(21,6673),(3,6676),(58,6679),(0,6688),(8,6689),(19,6693),(26,6699),(2,6704),(31,6705),(62,6715),(0,6729)]
private def c2056g14 := absTableU 2 24744 c2056g14Quotes
private theorem c2056g14OK : p109.wheel.CapTable c2056g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24744 c2056g14Quotes (by decide +kernel)
private def c2056g15Quotes : List (ℕ×ℕ) := [(39,6734),(21,6743),(59,6749),(25,6771),(23,6776),(56,6783),(76,6798),(0,6819)]
private def c2056g15 := absTableU 2 25101 c2056g15Quotes
private theorem c2056g15OK : p109.wheel.CapTable c2056g15 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25101 c2056g15Quotes (by decide +kernel)
def box2056 := ((((c2056g0 ++ c2056g1) ++ (c2056g2 ++ c2056g3)) ++ ((c2056g4 ++ c2056g5) ++ (c2056g6 ++ c2056g7))) ++ (((c2056g8 ++ c2056g9) ++ (c2056g10 ++ c2056g11)) ++ ((c2056g12 ++ c2056g13) ++ (c2056g14 ++ c2056g15))))
theorem paid2056 : PrimeHeightJob row job step2056 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2056g0OK c2056g1OK) (PhysicalCap.append c2056g2OK c2056g3OK)) (PhysicalCap.append (PhysicalCap.append c2056g4OK c2056g5OK) (PhysicalCap.append c2056g6OK c2056g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2056g8OK c2056g9OK) (PhysicalCap.append c2056g10OK c2056g11OK)) (PhysicalCap.append (PhysicalCap.append c2056g12OK c2056g13OK) (PhysicalCap.append c2056g14OK c2056g15OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1222057207117000000 225925000000 746726609000000
private def c2058g0Quotes : List (ℕ×ℕ) := [(42,5700),(1,5713),(44,5715),(7,5724),(39,5725),(12,5731),(8,5735),(13,5740),(9,5746),(23,5748),(4,5753),(5,5756),(21,5757),(2,5760),(31,5762),(0,5767)]
private def c2058g0 := absTableU 2 20970 c2058g0Quotes
private theorem c2058g0OK : p109.wheel.CapTable c2058g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20970 c2058g0Quotes (by decide +kernel)
private def c2058g1Quotes : List (ℕ×ℕ) := [(19,5768),(20,5773),(11,5776),(24,5777),(13,5784),(0,5787),(13,5788),(3,5793),(5,5795),(41,5797),(14,5805),(2,5808),(5,5809),(0,5811),(24,5812),(0,5818)]
private def c2058g1 := absTableU 2 21247 c2058g1Quotes
private theorem c2058g1OK : p109.wheel.CapTable c2058g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21247 c2058g1Quotes (by decide +kernel)
private def c2058g2Quotes : List (ℕ×ℕ) := [(14,5819),(8,5823),(4,5825),(0,5826),(9,5827),(27,5830),(9,5838),(13,5840),(5,5843),(8,5846),(3,5848),(1,5850),(5,5851),(2,5852),(2,5853),(0,5854)]
private def c2058g2 := absTableU 2 21463 c2058g2Quotes
private theorem c2058g2OK : p109.wheel.CapTable c2058g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21463 c2058g2Quotes (by decide +kernel)
private def c2058g3Quotes : List (ℕ×ℕ) := [(23,5856),(27,5861),(1,5864),(2,5865),(2,5866),(1,5867),(1,5868),(5,5870),(14,5872),(4,5874),(6,5877),(4,5881),(2,5883),(5,5884),(2,5886),(0,5887)]
private def c2058g3 := absTableU 2 21591 c2058g3Quotes
private theorem c2058g3OK : p109.wheel.CapTable c2058g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21591 c2058g3Quotes (by decide +kernel)
private def c2058g4Quotes : List (ℕ×ℕ) := [(40,5888),(3,5892),(6,5894),(6,5895),(3,5896),(5,5897),(6,5899),(3,5901),(11,5904),(6,5906),(2,5907),(13,5908),(18,5914),(1,5915),(5,5917),(0,5919)]
private def c2058g4 := absTableU 2 21706 c2058g4Quotes
private theorem c2058g4OK : p109.wheel.CapTable c2058g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21706 c2058g4Quotes (by decide +kernel)
private def c2058g5Quotes : List (ℕ×ℕ) := [(2,5920),(1,5922),(2,5923),(2,5925),(10,5926),(1,5928),(1,5929),(8,5930),(5,5932),(11,5933),(2,5935),(20,5936),(4,5938),(5,5939),(22,5941),(0,5943)]
private def c2058g5 := absTableU 2 21850 c2058g5Quotes
private theorem c2058g5OK : p109.wheel.CapTable c2058g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21850 c2058g5Quotes (by decide +kernel)
private def c2058g6Quotes : List (ℕ×ℕ) := [(2,5944),(0,5945),(4,5946),(11,5949),(5,5952),(0,5955),(7,5956),(2,5957),(19,5958),(4,5962),(8,5964),(11,5968),(16,5970),(2,5974),(2,5976),(0,5978)]
private def c2058g6 := absTableU 2 21966 c2058g6Quotes
private theorem c2058g6OK : p109.wheel.CapTable c2058g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21966 c2058g6Quotes (by decide +kernel)
private def c2058g7Quotes : List (ℕ×ℕ) := [(6,5981),(29,5982),(7,5986),(10,5987),(9,5989),(13,5990),(2,5993),(7,5994),(0,5997),(20,5998),(4,6003),(0,6004),(8,6005),(5,6007),(3,6010),(0,6013)]
private def c2058g7 := absTableU 2 22085 c2058g7Quotes
private theorem c2058g7OK : p109.wheel.CapTable c2058g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22085 c2058g7Quotes (by decide +kernel)
private def c2058g8Quotes : List (ℕ×ℕ) := [(20,6014),(10,6016),(5,6022),(0,6023),(1,6024),(14,6025),(1,6027),(1,6028),(16,6029),(29,6033),(5,6038),(5,6041),(8,6043),(0,6046),(1,6047),(0,6048)]
private def c2058g8 := absTableU 2 22225 c2058g8Quotes
private theorem c2058g8OK : p109.wheel.CapTable c2058g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22225 c2058g8Quotes (by decide +kernel)
private def c2058g9Quotes : List (ℕ×ℕ) := [(36,6049),(0,6054),(1,6055),(2,6056),(6,6057),(5,6061),(16,6064),(2,6066),(6,6067),(34,6068),(6,6074),(1,6077),(9,6078),(4,6081),(0,6083),(0,6084)]
private def c2058g9 := absTableU 2 22358 c2058g9Quotes
private theorem c2058g9OK : p109.wheel.CapTable c2058g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22358 c2058g9Quotes (by decide +kernel)
private def c2058g10Quotes : List (ℕ×ℕ) := [(2,6086),(6,6087),(1,6090),(0,6091),(46,6092),(12,6100),(13,6103),(6,6106),(10,6108),(2,6111),(2,6112),(0,6113),(14,6114),(6,6116),(7,6118),(0,6121)]
private def c2058g10 := absTableU 2 22506 c2058g10Quotes
private theorem c2058g10OK : p109.wheel.CapTable c2058g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22506 c2058g10Quotes (by decide +kernel)
private def c2058g11Quotes : List (ℕ×ℕ) := [(11,6124),(22,6125),(29,6133),(2,6138),(6,6139),(2,6141),(14,6143),(1,6147),(18,6149),(3,6151),(17,6152),(0,6156),(3,6158),(13,6160),(18,6165),(0,6168)]
private def c2058g11 := absTableU 2 22653 c2058g11Quotes
private theorem c2058g11OK : p109.wheel.CapTable c2058g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22653 c2058g11Quotes (by decide +kernel)
private def c2058g12Quotes : List (ℕ×ℕ) := [(2,6171),(1,6172),(44,6173),(0,6183),(11,6184),(19,6187),(3,6194),(5,6196),(29,6197),(8,6202),(4,6206),(17,6207),(43,6213),(1,6222),(6,6223),(0,6224)]
private def c2058g12 := absTableU 2 22843 c2058g12Quotes
private theorem c2058g12OK : p109.wheel.CapTable c2058g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22843 c2058g12Quotes (by decide +kernel)
private def c2058g13Quotes : List (ℕ×ℕ) := [(50,6225),(5,6236),(2,6240),(2,6241),(29,6243),(26,6250),(16,6257),(69,6260),(2,6272),(10,6273),(2,6277),(54,6279),(74,6290),(7,6312),(55,6315),(0,6323)]
private def c2058g13 := absTableU 2 23053 c2058g13Quotes
private theorem c2058g13OK : p109.wheel.CapTable c2058g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23053 c2058g13Quotes (by decide +kernel)
private def c2058g14Quotes : List (ℕ×ℕ) := [(43,6352),(0,6361)]
private def c2058g14 := absTableU 2 23569 c2058g14Quotes
private theorem c2058g14OK : p109.wheel.CapTable c2058g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23569 c2058g14Quotes (by decide +kernel)
def box2058 := (((c2058g0 ++ (c2058g1 ++ c2058g2)) ++ ((c2058g3 ++ c2058g4) ++ (c2058g5 ++ c2058g6))) ++ (((c2058g7 ++ c2058g8) ++ (c2058g9 ++ c2058g10)) ++ ((c2058g11 ++ c2058g12) ++ (c2058g13 ++ c2058g14))))
theorem paid2058 : PrimeHeightJob row job step2058 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2058g0OK (PhysicalCap.append c2058g1OK c2058g2OK)) (PhysicalCap.append (PhysicalCap.append c2058g3OK c2058g4OK) (PhysicalCap.append c2058g5OK c2058g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2058g7OK c2058g8OK) (PhysicalCap.append c2058g9OK c2058g10OK)) (PhysicalCap.append (PhysicalCap.append c2058g11OK c2058g12OK) (PhysicalCap.append c2058g13OK c2058g14OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1219242504964000000 225419000000 746169424000000
private def c2060g0Quotes : List (ℕ×ℕ) := [(50,5330),(15,5345),(30,5347),(27,5359),(23,5365),(12,5371),(1,5372),(31,5373),(14,5382),(5,5385),(7,5388),(33,5390),(0,5400),(1,5401),(11,5402),(0,5407)]
private def c2060g0 := absTableU 2 19510 c2060g0Quotes
private theorem c2060g0OK : p97.wheel.CapTable c2060g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19510 c2060g0Quotes (by decide +kernel)
private def c2060g1Quotes : List (ℕ×ℕ) := [(14,5411),(4,5412),(9,5414),(0,5416),(11,5417),(2,5419),(6,5421),(6,5424),(0,5426),(25,5427),(0,5430),(11,5431),(4,5432),(4,5433),(6,5435),(0,5438)]
private def c2060g1 := absTableU 2 19800 c2060g1Quotes
private theorem c2060g1OK : p97.wheel.CapTable c2060g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19800 c2060g1Quotes (by decide +kernel)
private def c2060g2Quotes : List (ℕ×ℕ) := [(19,5440),(11,5442),(16,5446),(3,5450),(4,5451),(0,5453),(5,5454),(2,5457),(11,5459),(3,5460),(1,5461),(15,5463),(2,5469),(2,5471),(10,5473),(0,5475)]
private def c2060g2 := absTableU 2 19936 c2060g2Quotes
private theorem c2060g2OK : p97.wheel.CapTable c2060g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19936 c2060g2Quotes (by decide +kernel)
private def c2060g3Quotes : List (ℕ×ℕ) := [(1,5477),(14,5479),(18,5480),(7,5481),(9,5482),(1,5486),(5,5487),(0,5489),(16,5490),(3,5491),(1,5492),(2,5493),(0,5494),(1,5495),(24,5496),(0,5500)]
private def c2060g3 := absTableU 2 20056 c2060g3Quotes
private theorem c2060g3OK : p97.wheel.CapTable c2060g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20056 c2060g3Quotes (by decide +kernel)
private def c2060g4Quotes : List (ℕ×ℕ) := [(2,5502),(1,5503),(0,5504),(2,5505),(4,5506),(2,5507),(0,5508),(2,5509),(16,5510),(1,5514),(2,5516),(3,5517),(18,5519),(4,5521),(2,5522),(0,5524)]
private def c2060g4 := absTableU 2 20185 c2060g4Quotes
private theorem c2060g4OK : p97.wheel.CapTable c2060g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20185 c2060g4Quotes (by decide +kernel)
private def c2060g5Quotes : List (ℕ×ℕ) := [(1,5525),(2,5526),(0,5527),(19,5528),(0,5531),(16,5532),(2,5534),(3,5536),(2,5537),(4,5538),(0,5539),(4,5540),(3,5541),(2,5542),(1,5543),(0,5544)]
private def c2060g5 := absTableU 2 20263 c2060g5Quotes
private theorem c2060g5OK : p97.wheel.CapTable c2060g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20263 c2060g5Quotes (by decide +kernel)
private def c2060g6Quotes : List (ℕ×ℕ) := [(11,5546),(0,5548),(16,5549),(0,5551),(1,5552),(1,5553),(7,5555),(8,5557),(10,5561),(1,5562),(4,5563),(2,5565),(1,5566),(0,5567),(1,5568),(0,5569)]
private def c2060g6 := absTableU 2 20343 c2060g6Quotes
private theorem c2060g6OK : p97.wheel.CapTable c2060g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20343 c2060g6Quotes (by decide +kernel)
private def c2060g7Quotes : List (ℕ×ℕ) := [(14,5570),(6,5572),(5,5573),(14,5575),(6,5577),(1,5580),(0,5581),(4,5582),(9,5583),(3,5585),(4,5586),(1,5588),(1,5589),(3,5590),(6,5593),(0,5594)]
private def c2060g7 := absTableU 2 20438 c2060g7Quotes
private theorem c2060g7OK : p97.wheel.CapTable c2060g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20438 c2060g7Quotes (by decide +kernel)
private def c2060g8Quotes : List (ℕ×ℕ) := [(1,5596),(3,5597),(8,5599),(1,5600),(6,5601),(1,5604),(9,5605),(21,5608),(6,5614),(17,5616),(6,5618),(1,5620),(15,5621),(4,5624),(1,5625),(0,5626)]
private def c2060g8 := absTableU 2 20545 c2060g8Quotes
private theorem c2060g8OK : p97.wheel.CapTable c2060g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20545 c2060g8Quotes (by decide +kernel)
private def c2060g9Quotes : List (ℕ×ℕ) := [(3,5631),(3,5632),(6,5634),(1,5636),(2,5637),(17,5638),(4,5640),(5,5641),(8,5644),(14,5647),(2,5649),(3,5650),(4,5651),(1,5652),(11,5653),(0,5654)]
private def c2060g9 := absTableU 2 20678 c2060g9Quotes
private theorem c2060g9OK : p97.wheel.CapTable c2060g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20678 c2060g9Quotes (by decide +kernel)
private def c2060g10Quotes : List (ℕ×ℕ) := [(7,5656),(2,5657),(19,5658),(5,5664),(2,5667),(33,5668),(2,5674),(5,5675),(8,5676),(5,5678),(1,5681),(4,5682),(33,5683),(3,5687),(1,5688),(0,5689)]
private def c2060g10 := absTableU 2 20783 c2060g10Quotes
private theorem c2060g10OK : p97.wheel.CapTable c2060g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20783 c2060g10Quotes (by decide +kernel)
private def c2060g11Quotes : List (ℕ×ℕ) := [(7,5690),(9,5691),(12,5695),(1,5700),(9,5701),(12,5706),(2,5710),(9,5711),(11,5714),(1,5717),(0,5719),(19,5720),(6,5721),(10,5722),(5,5725),(0,5728)]
private def c2060g11 := absTableU 2 20932 c2060g11Quotes
private theorem c2060g11OK : p97.wheel.CapTable c2060g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20932 c2060g11Quotes (by decide +kernel)
private def c2060g12Quotes : List (ℕ×ℕ) := [(6,5729),(0,5731),(1,5732),(30,5733),(1,5736),(9,5738),(30,5739),(1,5751),(7,5752),(15,5754),(4,5757),(6,5760),(19,5762),(0,5764),(2,5765),(0,5767)]
private def c2060g12 := absTableU 2 21068 c2060g12Quotes
private theorem c2060g12OK : p97.wheel.CapTable c2060g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 21068 c2060g12Quotes (by decide +kernel)
private def c2060g13Quotes : List (ℕ×ℕ) := [(16,5768),(9,5772),(11,5774),(16,5777),(23,5781),(0,5783),(7,5784),(15,5787),(12,5791),(1,5793),(22,5795),(29,5803),(14,5810),(2,5813),(9,5814),(0,5815)]
private def c2060g13 := absTableU 2 21220 c2060g13Quotes
private theorem c2060g13OK : p97.wheel.CapTable c2060g13 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 21220 c2060g13Quotes (by decide +kernel)
private def c2060g14Quotes : List (ℕ×ℕ) := [(0,5822),(29,5823),(15,5828),(39,5833),(23,5844),(5,5849),(9,5852),(16,5855),(12,5860),(53,5865),(25,5877),(2,5884),(8,5886),(55,5890),(36,5900),(0,5911)]
private def c2060g14 := absTableU 2 21444 c2060g14Quotes
private theorem c2060g14OK : p97.wheel.CapTable c2060g14 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 21444 c2060g14Quotes (by decide +kernel)
private def c2060g15Quotes : List (ℕ×ℕ) := [(2,5916),(65,5918),(64,5938),(0,5949)]
private def c2060g15 := absTableU 2 21811 c2060g15Quotes
private theorem c2060g15OK : p97.wheel.CapTable c2060g15 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 21811 c2060g15Quotes (by decide +kernel)
def box2060 := ((((c2060g0 ++ c2060g1) ++ (c2060g2 ++ c2060g3)) ++ ((c2060g4 ++ c2060g5) ++ (c2060g6 ++ c2060g7))) ++ (((c2060g8 ++ c2060g9) ++ (c2060g10 ++ c2060g11)) ++ ((c2060g12 ++ c2060g13) ++ (c2060g14 ++ c2060g15))))
theorem paid2060 : PrimeHeightJob row job step2060 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2060g0OK c2060g1OK) (PhysicalCap.append c2060g2OK c2060g3OK)) (PhysicalCap.append (PhysicalCap.append c2060g4OK c2060g5OK) (PhysicalCap.append c2060g6OK c2060g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2060g8OK c2060g9OK) (PhysicalCap.append c2060g10OK c2060g11OK)) (PhysicalCap.append (PhysicalCap.append c2060g12OK c2060g13OK) (PhysicalCap.append c2060g14OK c2060g15OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1214883648035000000 224915000000 745613070000000
private def c2062g0Quotes : List (ℕ×ℕ) := [(49,4979),(56,4992),(5,5004),(6,5005),(38,5006),(5,5018),(19,5020),(27,5025),(2,5031),(3,5032),(8,5034),(18,5036),(4,5043),(1,5045),(4,5046),(0,5050)]
private def c2062g0 := absTableU 2 18130 c2062g0Quotes
private theorem c2062g0OK : p97.wheel.CapTable c2062g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18130 c2062g0Quotes (by decide +kernel)
private def c2062g1Quotes : List (ℕ×ℕ) := [(0,5053),(10,5054),(2,5056),(12,5058),(1,5059),(2,5060),(23,5061),(2,5065),(0,5066),(13,5067),(3,5069),(5,5072),(5,5074),(1,5076),(6,5077),(0,5079)]
private def c2062g1 := absTableU 2 18405 c2062g1Quotes
private theorem c2062g1OK : p97.wheel.CapTable c2062g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18405 c2062g1Quotes (by decide +kernel)
private def c2062g2Quotes : List (ℕ×ℕ) := [(9,5080),(1,5083),(1,5084),(22,5085),(1,5086),(4,5087),(0,5088),(2,5089),(10,5090),(2,5092),(0,5093),(14,5094),(6,5097),(7,5099),(1,5100),(0,5101)]
private def c2062g2 := absTableU 2 18508 c2062g2Quotes
private theorem c2062g2OK : p97.wheel.CapTable c2062g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18508 c2062g2Quotes (by decide +kernel)
private def c2062g3Quotes : List (ℕ×ℕ) := [(14,5102),(2,5105),(6,5106),(1,5108),(8,5109),(4,5112),(27,5113),(2,5115),(9,5116),(1,5120),(1,5121),(7,5122),(7,5125),(12,5126),(7,5129),(0,5132)]
private def c2062g3 := absTableU 2 18609 c2062g3Quotes
private theorem c2062g3OK : p97.wheel.CapTable c2062g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18609 c2062g3Quotes (by decide +kernel)
private def c2062g4Quotes : List (ℕ×ℕ) := [(1,5135),(0,5136),(7,5137),(2,5138),(17,5140),(2,5142),(8,5143),(8,5145),(5,5147),(3,5149),(1,5151),(2,5152),(8,5154),(11,5156),(0,5158),(0,5159)]
private def c2062g4 := absTableU 2 18736 c2062g4Quotes
private theorem c2062g4OK : p97.wheel.CapTable c2062g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18736 c2062g4Quotes (by decide +kernel)
private def c2062g5Quotes : List (ℕ×ℕ) := [(13,5160),(1,5161),(14,5162),(3,5164),(2,5165),(9,5166),(0,5167),(3,5168),(2,5169),(8,5170),(4,5174),(2,5175),(6,5177),(2,5180),(4,5181),(0,5182)]
private def c2062g5 := absTableU 2 18830 c2062g5Quotes
private theorem c2062g5OK : p97.wheel.CapTable c2062g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18830 c2062g5Quotes (by decide +kernel)
private def c2062g6Quotes : List (ℕ×ℕ) := [(1,5183),(2,5184),(8,5185),(2,5187),(11,5188),(2,5191),(0,5192),(4,5193),(0,5194),(5,5195),(1,5197),(14,5198),(15,5200),(1,5202),(1,5203),(0,5205)]
private def c2062g6 := absTableU 2 18931 c2062g6Quotes
private theorem c2062g6OK : p97.wheel.CapTable c2062g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18931 c2062g6Quotes (by decide +kernel)
private def c2062g7Quotes : List (ℕ×ℕ) := [(1,5207),(2,5208),(15,5209),(2,5212),(2,5213),(3,5214),(13,5216),(2,5218),(1,5219),(4,5220),(1,5221),(3,5222),(1,5223),(1,5224),(2,5225),(0,5226)]
private def c2062g7 := absTableU 2 19020 c2062g7Quotes
private theorem c2062g7OK : p97.wheel.CapTable c2062g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19020 c2062g7Quotes (by decide +kernel)
private def c2062g8Quotes : List (ℕ×ℕ) := [(15,5228),(10,5232),(9,5233),(7,5235),(15,5237),(2,5241),(4,5243),(6,5244),(12,5246),(1,5250),(26,5251),(19,5255),(0,5260),(1,5261),(3,5262),(0,5263)]
private def c2062g8 := absTableU 2 19104 c2062g8Quotes
private theorem c2062g8OK : p97.wheel.CapTable c2062g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19104 c2062g8Quotes (by decide +kernel)
private def c2062g9Quotes : List (ℕ×ℕ) := [(2,5265),(0,5267),(33,5268),(12,5273),(4,5276),(9,5277),(8,5279),(2,5282),(8,5283),(2,5286),(0,5287),(14,5289),(1,5292),(2,5293),(2,5294),(0,5295)]
private def c2062g9 := absTableU 2 19260 c2062g9Quotes
private theorem c2062g9OK : p97.wheel.CapTable c2062g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19260 c2062g9Quotes (by decide +kernel)
private def c2062g10Quotes : List (ℕ×ℕ) := [(29,5297),(3,5303),(6,5305),(12,5307),(14,5311),(1,5312),(1,5313),(20,5314),(1,5319),(0,5320),(1,5321),(5,5322),(14,5323),(6,5325),(0,5326),(0,5328)]
private def c2062g10 := absTableU 2 19377 c2062g10Quotes
private theorem c2062g10OK : p97.wheel.CapTable c2062g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19377 c2062g10Quotes (by decide +kernel)
private def c2062g11Quotes : List (ℕ×ℕ) := [(1,5333),(26,5334),(0,5340),(30,5341),(1,5347),(1,5348),(9,5350),(4,5352),(6,5355),(4,5357),(6,5359),(7,5362),(15,5363),(11,5367),(8,5368),(0,5371)]
private def c2062g11 := absTableU 2 19516 c2062g11Quotes
private theorem c2062g11OK : p97.wheel.CapTable c2062g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19516 c2062g11Quotes (by decide +kernel)
private def c2062g12Quotes : List (ℕ×ℕ) := [(7,5372),(1,5375),(3,5376),(14,5378),(5,5380),(11,5383),(1,5384),(21,5385),(3,5393),(6,5395),(15,5397),(10,5401),(6,5406),(1,5408),(7,5409),(0,5411)]
private def c2062g12 := absTableU 2 19673 c2062g12Quotes
private theorem c2062g12OK : p97.wheel.CapTable c2062g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19673 c2062g12Quotes (by decide +kernel)
private def c2062g13Quotes : List (ℕ×ℕ) := [(2,5415),(15,5416),(1,5421),(9,5423),(29,5425),(17,5431),(6,5434),(3,5436),(18,5438),(2,5440),(37,5441),(17,5449),(8,5454),(16,5459),(9,5462),(0,5465)]
private def c2062g13 := absTableU 2 19827 c2062g13Quotes
private theorem c2062g13OK : p97.wheel.CapTable c2062g13 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19827 c2062g13Quotes (by decide +kernel)
private def c2062g14Quotes : List (ℕ×ℕ) := [(3,5466),(53,5469),(26,5481),(20,5490),(16,5492),(53,5497),(16,5513),(22,5517),(23,5521),(59,5529),(38,5543),(21,5552),(0,5562)]
private def c2062g14 := absTableU 2 20034 c2062g14Quotes
private theorem c2062g14OK : p97.wheel.CapTable c2062g14 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20034 c2062g14Quotes (by decide +kernel)
def box2062 := (((c2062g0 ++ (c2062g1 ++ c2062g2)) ++ ((c2062g3 ++ c2062g4) ++ (c2062g5 ++ c2062g6))) ++ (((c2062g7 ++ c2062g8) ++ (c2062g9 ++ c2062g10)) ++ ((c2062g11 ++ c2062g12) ++ (c2062g13 ++ c2062g14))))
theorem paid2062 : PrimeHeightJob row job step2062 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2062g0OK (PhysicalCap.append c2062g1OK c2062g2OK)) (PhysicalCap.append (PhysicalCap.append c2062g3OK c2062g4OK) (PhysicalCap.append c2062g5OK c2062g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2062g7OK c2062g8OK) (PhysicalCap.append c2062g9OK c2062g10OK)) (PhysicalCap.append (PhysicalCap.append c2062g11OK c2062g12OK) (PhysicalCap.append c2062g13OK c2062g14OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2062
end ClosedCusp.SmallWheel216
