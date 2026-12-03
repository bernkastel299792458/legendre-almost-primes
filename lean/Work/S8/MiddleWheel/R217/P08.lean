import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U2To149
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1239596948149000000 225331000000 749525060000000
private def c2048g0Quotes : List (ℕ×ℕ) := [(71,8367),(27,8385),(56,8391),(17,8404),(14,8409),(38,8414),(4,8426),(3,8428),(33,8430),(17,8438),(0,8443),(3,8444),(9,8445),(34,8449),(14,8456),(0,8458)]
private def c2048g0 := absTableU 2 31716 c2048g0Quotes
private theorem c2048g0OK : p113.wheel.CapTable c2048g0 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31716 c2048g0Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g1Quotes : List (ℕ×ℕ) := [(2,8459),(31,8462),(24,8463),(0,8470),(22,8471),(45,8476),(13,8485),(3,8488),(31,8490),(5,8499),(9,8501),(12,8504),(1,8509),(26,8510),(8,8513),(0,8516)]
private def c2048g1 := absTableU 2 32073 c2048g1Quotes
private theorem c2048g1OK : p113.wheel.CapTable c2048g1 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32073 c2048g1Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g2Quotes : List (ℕ×ℕ) := [(4,8517),(18,8519),(8,8521),(18,8524),(5,8527),(1,8531),(7,8532),(21,8537),(3,8541),(6,8543),(12,8545),(9,8548),(21,8551),(6,8557),(0,8558),(0,8559)]
private def c2048g2 := absTableU 2 32322 c2048g2Quotes
private theorem c2048g2OK : p113.wheel.CapTable c2048g2 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32322 c2048g2Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g3Quotes : List (ℕ×ℕ) := [(6,8563),(11,8564),(11,8568),(0,8569),(1,8570),(4,8571),(22,8573),(7,8575),(11,8576),(2,8578),(4,8580),(12,8581),(26,8584),(14,8592),(5,8595),(0,8598)]
private def c2048g3 := absTableU 2 32496 c2048g3Quotes
private theorem c2048g3OK : p113.wheel.CapTable c2048g3 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32496 c2048g3Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g4Quotes : List (ℕ×ℕ) := [(5,8600),(5,8603),(3,8605),(4,8608),(0,8609),(8,8610),(21,8612),(10,8615),(1,8617),(12,8618),(2,8619),(1,8620),(2,8621),(2,8622),(21,8623),(0,8628)]
private def c2048g4 := absTableU 2 32649 c2048g4Quotes
private theorem c2048g4OK : p113.wheel.CapTable c2048g4 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32649 c2048g4Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g5Quotes : List (ℕ×ℕ) := [(19,8630),(2,8631),(2,8632),(0,8633),(5,8634),(5,8636),(11,8637),(1,8640),(6,8641),(2,8643),(2,8645),(7,8646),(34,8648),(1,8653),(6,8654),(0,8655)]
private def c2048g5 := absTableU 2 32764 c2048g5Quotes
private theorem c2048g5OK : p113.wheel.CapTable c2048g5 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32764 c2048g5Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g6Quotes : List (ℕ×ℕ) := [(15,8657),(3,8661),(2,8663),(1,8664),(19,8665),(3,8667),(23,8668),(2,8672),(13,8673),(9,8676),(2,8677),(48,8678),(2,8687),(6,8689),(4,8691),(0,8693)]
private def c2048g6 := absTableU 2 32888 c2048g6Quotes
private theorem c2048g6OK : p113.wheel.CapTable c2048g6 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32888 c2048g6Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g7Quotes : List (ℕ×ℕ) := [(3,8694),(13,8696),(2,8697),(0,8699),(8,8700),(6,8703),(10,8706),(25,8707),(2,8712),(5,8713),(20,8715),(8,8719),(23,8722),(7,8724),(3,8726),(0,8727)]
private def c2048g7 := absTableU 2 33057 c2048g7Quotes
private theorem c2048g7OK : p113.wheel.CapTable c2048g7 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33057 c2048g7Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g8Quotes : List (ℕ×ℕ) := [(8,8728),(5,8730),(16,8732),(4,8735),(6,8737),(0,8739),(0,8740),(0,8741),(19,8742),(8,8747),(0,8748),(12,8749),(6,8754),(1,8756),(12,8757),(0,8760)]
private def c2048g8 := absTableU 2 33211 c2048g8Quotes
private theorem c2048g8OK : p113.wheel.CapTable c2048g8 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33211 c2048g8Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g9Quotes : List (ℕ×ℕ) := [(7,8761),(3,8763),(2,8765),(4,8766),(0,8769),(1,8770),(39,8771),(22,8777),(5,8780),(4,8782),(15,8784),(5,8790),(3,8791),(4,8792),(6,8793),(0,8796)]
private def c2048g9 := absTableU 2 33340 c2048g9Quotes
private theorem c2048g9OK : p113.wheel.CapTable c2048g9 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33340 c2048g9Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g10Quotes : List (ℕ×ℕ) := [(1,8799),(20,8800),(7,8804),(5,8807),(0,8809),(16,8810),(23,8813),(3,8818),(5,8820),(5,8822),(8,8825),(1,8827),(4,8828),(7,8829),(4,8831),(0,8835)]
private def c2048g10 := absTableU 2 33482 c2048g10Quotes
private theorem c2048g10OK : p113.wheel.CapTable c2048g10 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33482 c2048g10Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g11Quotes : List (ℕ×ℕ) := [(2,8839),(2,8841),(20,8842),(3,8844),(3,8846),(4,8848),(4,8850),(1,8851),(22,8852),(7,8856),(16,8860),(1,8862),(4,8863),(15,8864),(4,8866),(0,8868)]
private def c2048g11 := absTableU 2 33618 c2048g11Quotes
private theorem c2048g11OK : p113.wheel.CapTable c2048g11 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33618 c2048g11Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g12Quotes : List (ℕ×ℕ) := [(0,8869),(1,8870),(9,8871),(9,8874),(9,8875),(29,8878),(17,8883),(6,8886),(1,8889),(7,8890),(30,8891),(3,8894),(2,8895),(4,8897),(6,8899),(0,8900)]
private def c2048g12 := absTableU 2 33747 c2048g12Quotes
private theorem c2048g12OK : p113.wheel.CapTable c2048g12 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33747 c2048g12Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g13Quotes : List (ℕ×ℕ) := [(1,8909),(24,8910),(1,8915),(9,8917),(4,8919),(11,8922),(15,8924),(10,8932),(5,8934),(2,8938),(12,8939),(8,8940),(14,8941),(2,8944),(4,8946),(0,8948)]
private def c2048g13 := absTableU 2 33919 c2048g13Quotes
private theorem c2048g13OK : p113.wheel.CapTable c2048g13 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33919 c2048g13Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g14Quotes : List (ℕ×ℕ) := [(2,8951),(2,8952),(22,8954),(7,8956),(5,8960),(14,8961),(1,8969),(25,8970),(9,8973),(32,8974),(12,8979),(24,8982),(2,8987),(0,8989),(1,8990),(0,8991)]
private def c2048g14 := absTableU 2 34063 c2048g14Quotes
private theorem c2048g14OK : p113.wheel.CapTable c2048g14 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34063 c2048g14Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g15Quotes : List (ℕ×ℕ) := [(18,8994),(2,8999),(7,9000),(27,9003),(3,9010),(1,9012),(25,9013),(21,9015),(12,9019),(2,9023),(16,9024),(6,9028),(14,9029),(12,9035),(7,9036),(0,9038)]
private def c2048g15 := absTableU 2 34238 c2048g15Quotes
private theorem c2048g15OK : p113.wheel.CapTable c2048g15 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34238 c2048g15Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g16Quotes : List (ℕ×ℕ) := [(26,9041),(10,9048),(14,9050),(22,9052),(3,9057),(3,9059),(34,9061),(16,9069),(11,9074),(5,9078),(12,9080),(39,9082),(10,9088),(20,9092),(4,9097),(0,9099)]
private def c2048g16 := absTableU 2 34436 c2048g16Quotes
private theorem c2048g16OK : p113.wheel.CapTable c2048g16 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34436 c2048g16Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g17Quotes : List (ℕ×ℕ) := [(1,9100),(4,9101),(49,9103),(17,9116),(47,9122),(6,9129),(6,9131),(2,9134),(11,9135),(9,9138),(0,9142),(4,9143),(42,9145),(50,9152),(16,9164),(0,9168)]
private def c2048g17 := absTableU 2 34683 c2048g17Quotes
private theorem c2048g17OK : p113.wheel.CapTable c2048g17 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34683 c2048g17Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g18Quotes : List (ℕ×ℕ) := [(26,9172),(14,9180),(15,9185),(29,9190),(17,9193),(29,9198),(26,9206),(58,9214),(34,9226),(10,9233),(9,9236),(18,9240),(57,9247),(14,9257),(61,9258),(0,9279)]
private def c2048g18 := absTableU 2 34983 c2048g18Quotes
private theorem c2048g18OK : p113.wheel.CapTable c2048g18 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34983 c2048g18Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2048g19Quotes : List (ℕ×ℕ) := [(1,9289),(94,9290),(42,9307),(78,9322),(4,9337),(111,9338),(0,9370)]
private def c2048g19 := absTableU 2 35461 c2048g19Quotes
private theorem c2048g19OK : p113.wheel.CapTable c2048g19 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35461 c2048g19Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def box2048 := ((((c2048g0 ++ c2048g1) ++ (c2048g2 ++ (c2048g3 ++ c2048g4))) ++ ((c2048g5 ++ c2048g6) ++ (c2048g7 ++ (c2048g8 ++ c2048g9)))) ++ (((c2048g10 ++ c2048g11) ++ (c2048g12 ++ (c2048g13 ++ c2048g14))) ++ ((c2048g15 ++ c2048g16) ++ (c2048g17 ++ (c2048g18 ++ c2048g19)))))
theorem paid2048 : PrimeHeightJob row job step2048 :=
  RowWheel.cap_paid (domain:=p113.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2048g0OK c2048g1OK) (PhysicalCap.append c2048g2OK (PhysicalCap.append c2048g3OK c2048g4OK))) (PhysicalCap.append (PhysicalCap.append c2048g5OK c2048g6OK) (PhysicalCap.append c2048g7OK (PhysicalCap.append c2048g8OK c2048g9OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2048g10OK c2048g11OK) (PhysicalCap.append c2048g12OK (PhysicalCap.append c2048g13OK c2048g14OK))) (PhysicalCap.append (PhysicalCap.append c2048g15OK c2048g16OK) (PhysicalCap.append c2048g17OK (PhysicalCap.append c2048g18OK c2048g19OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1236009475443000000 224825000000 748963693000000
private def c2050g0Quotes : List (ℕ×ℕ) := [(50,7815),(46,7828),(22,7836),(40,7841),(31,7851),(0,7858),(40,7860),(15,7869),(23,7875),(35,7880),(4,7888),(9,7890),(31,7894),(0,7901),(26,7902),(0,7907)]
private def c2050g0 := absTableU 2 29464 c2050g0Quotes
private theorem c2050g0OK : p113.wheel.CapTable c2050g0 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29464 c2050g0Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g1Quotes : List (ℕ×ℕ) := [(18,7908),(31,7914),(2,7923),(0,7924),(19,7925),(6,7926),(4,7928),(32,7930),(25,7935),(33,7940),(1,7945),(1,7946),(7,7947),(5,7952),(45,7953),(0,7964)]
private def c2050g1 := absTableU 2 29856 c2050g1Quotes
private theorem c2050g1OK : p113.wheel.CapTable c2050g1 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29856 c2050g1Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g2Quotes : List (ℕ×ℕ) := [(4,7967),(3,7969),(23,7971),(9,7976),(7,7980),(6,7982),(1,7984),(19,7985),(6,7990),(4,7991),(27,7992),(7,7997),(4,8001),(3,8003),(9,8004),(0,8009)]
private def c2050g2 := absTableU 2 30108 c2050g2Quotes
private theorem c2050g2OK : p113.wheel.CapTable c2050g2 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30108 c2050g2Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g3Quotes : List (ℕ×ℕ) := [(23,8010),(2,8013),(1,8014),(9,8015),(4,8017),(23,8019),(5,8024),(24,8026),(16,8030),(2,8035),(14,8036),(20,8038),(5,8046),(0,8047),(47,8048),(0,8056)]
private def c2050g3 := absTableU 2 30256 c2050g3Quotes
private theorem c2050g3OK : p113.wheel.CapTable c2050g3 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30256 c2050g3Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g4Quotes : List (ℕ×ℕ) := [(11,8058),(8,8060),(21,8061),(5,8064),(5,8067),(0,8068),(1,8070),(11,8072),(16,8074),(4,8078),(14,8080),(15,8082),(3,8085),(4,8087),(2,8090),(0,8092)]
private def c2050g4 := absTableU 2 30471 c2050g4Quotes
private theorem c2050g4OK : p113.wheel.CapTable c2050g4 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30471 c2050g4Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g5Quotes : List (ℕ×ℕ) := [(10,8094),(1,8097),(7,8098),(1,8101),(2,8102),(6,8103),(2,8105),(12,8106),(8,8109),(4,8112),(0,8113),(1,8114),(24,8115),(1,8119),(11,8120),(0,8122)]
private def c2050g5 := absTableU 2 30612 c2050g5Quotes
private theorem c2050g5OK : p113.wheel.CapTable c2050g5 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30612 c2050g5Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g6Quotes : List (ℕ×ℕ) := [(6,8123),(1,8124),(5,8125),(2,8126),(3,8127),(3,8128),(3,8129),(1,8131),(10,8132),(3,8133),(0,8134),(2,8135),(10,8137),(7,8140),(1,8142),(0,8143)]
private def c2050g6 := absTableU 2 30718 c2050g6Quotes
private theorem c2050g6OK : p113.wheel.CapTable c2050g6 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30718 c2050g6Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g7Quotes : List (ℕ×ℕ) := [(7,8147),(13,8148),(0,8149),(13,8150),(8,8151),(3,8152),(13,8153),(9,8156),(2,8159),(7,8160),(1,8161),(1,8162),(1,8163),(7,8164),(4,8167),(0,8169)]
private def c2050g7 := absTableU 2 30806 c2050g7Quotes
private theorem c2050g7OK : p113.wheel.CapTable c2050g7 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30806 c2050g7Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g8Quotes : List (ℕ×ℕ) := [(3,8174),(3,8175),(19,8177),(31,8179),(3,8183),(10,8185),(1,8186),(5,8187),(1,8188),(0,8189),(43,8190),(4,8199),(14,8200),(7,8203),(19,8206),(0,8209)]
private def c2050g8 := absTableU 2 30938 c2050g8Quotes
private theorem c2050g8OK : p113.wheel.CapTable c2050g8 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30938 c2050g8Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g9Quotes : List (ℕ×ℕ) := [(8,8211),(5,8215),(5,8218),(0,8219),(2,8220),(2,8221),(7,8223),(2,8224),(1,8225),(0,8227),(44,8228),(1,8240),(0,8241),(8,8242),(27,8245),(0,8248)]
private def c2050g9 := absTableU 2 31131 c2050g9Quotes
private theorem c2050g9OK : p113.wheel.CapTable c2050g9 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31131 c2050g9Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g10Quotes : List (ℕ×ℕ) := [(10,8249),(5,8253),(14,8255),(0,8259),(3,8260),(9,8261),(26,8263),(1,8268),(10,8269),(28,8272),(2,8279),(5,8280),(18,8281),(4,8286),(18,8288),(0,8295)]
private def c2050g10 := absTableU 2 31261 c2050g10Quotes
private theorem c2050g10OK : p113.wheel.CapTable c2050g10 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31261 c2050g10Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g11Quotes : List (ℕ×ℕ) := [(2,8297),(1,8299),(12,8300),(13,8303),(5,8305),(21,8308),(1,8312),(5,8313),(5,8314),(0,8316),(5,8317),(14,8319),(13,8323),(14,8326),(12,8331),(0,8333)]
private def c2050g11 := absTableU 2 31435 c2050g11Quotes
private theorem c2050g11OK : p113.wheel.CapTable c2050g11 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31435 c2050g11Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g12Quotes : List (ℕ×ℕ) := [(7,8335),(6,8336),(22,8338),(8,8342),(5,8344),(11,8345),(11,8349),(2,8354),(3,8355),(5,8356),(19,8359),(0,8362),(4,8363),(50,8365),(6,8374),(0,8376)]
private def c2050g12 := absTableU 2 31585 c2050g12Quotes
private theorem c2050g12OK : p113.wheel.CapTable c2050g12 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31585 c2050g12Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g13Quotes : List (ℕ×ℕ) := [(14,8378),(7,8381),(1,8385),(2,8386),(9,8387),(12,8389),(19,8391),(3,8396),(23,8400),(5,8402),(16,8403),(7,8408),(6,8411),(20,8413),(0,8417),(0,8419)]
private def c2050g13 := absTableU 2 31765 c2050g13Quotes
private theorem c2050g13OK : p113.wheel.CapTable c2050g13 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31765 c2050g13Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g14Quotes : List (ℕ×ℕ) := [(19,8423),(12,8431),(33,8432),(16,8442),(0,8448),(9,8449),(2,8451),(0,8452),(16,8453),(7,8455),(49,8457),(7,8464),(14,8468),(21,8470),(23,8475),(0,8479)]
private def c2050g14 := absTableU 2 31936 c2050g14Quotes
private theorem c2050g14OK : p113.wheel.CapTable c2050g14 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31936 c2050g14Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g15Quotes : List (ℕ×ℕ) := [(25,8481),(3,8487),(12,8488),(22,8493),(2,8499),(41,8500),(15,8511),(29,8514),(5,8521),(31,8522),(2,8532),(14,8534),(37,8538),(37,8549),(26,8559),(0,8564)]
private def c2050g15 := absTableU 2 32187 c2050g15Quotes
private theorem c2050g15OK : p113.wheel.CapTable c2050g15 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32187 c2050g15Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g16Quotes : List (ℕ×ℕ) := [(21,8566),(38,8569),(26,8576),(14,8583),(38,8586),(13,8598),(2,8605),(78,8607),(40,8625),(12,8631),(26,8636),(11,8643),(113,8647),(27,8670),(9,8676),(0,8677)]
private def c2050g16 := absTableU 2 32505 c2050g16Quotes
private theorem c2050g16OK : p113.wheel.CapTable c2050g16 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32505 c2050g16Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2050g17Quotes : List (ℕ×ℕ) := [(16,8685),(142,8692),(61,8724),(0,8741)]
private def c2050g17 := absTableU 2 33035 c2050g17Quotes
private theorem c2050g17OK : p113.wheel.CapTable c2050g17 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33035 c2050g17Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def box2050 := ((((c2050g0 ++ c2050g1) ++ (c2050g2 ++ c2050g3)) ++ ((c2050g4 ++ c2050g5) ++ (c2050g6 ++ (c2050g7 ++ c2050g8)))) ++ (((c2050g9 ++ c2050g10) ++ (c2050g11 ++ c2050g12)) ++ ((c2050g13 ++ c2050g14) ++ (c2050g15 ++ (c2050g16 ++ c2050g17)))))
theorem paid2050 : PrimeHeightJob row job step2050 :=
  RowWheel.cap_paid (domain:=p113.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2050g0OK c2050g1OK) (PhysicalCap.append c2050g2OK c2050g3OK)) (PhysicalCap.append (PhysicalCap.append c2050g4OK c2050g5OK) (PhysicalCap.append c2050g6OK (PhysicalCap.append c2050g7OK c2050g8OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2050g9OK c2050g10OK) (PhysicalCap.append c2050g11OK c2050g12OK)) (PhysicalCap.append (PhysicalCap.append c2050g13OK c2050g14OK) (PhysicalCap.append c2050g15OK (PhysicalCap.append c2050g16OK c2050g17OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1233426170330000000 224321000000 748403166000000
private def c2052g0Quotes : List (ℕ×ℕ) := [(51,7305),(20,7320),(42,7325),(11,7335),(19,7339),(17,7346),(0,7352),(12,7353),(44,7357),(6,7364),(0,7365),(70,7366),(4,7377),(13,7379),(2,7384),(0,7386)]
private def c2052g0 := absTableU 2 27398 c2052g0Quotes
private theorem c2052g0OK : p109.wheel.CapTable c2052g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27398 c2052g0Quotes (by decide +kernel)
private def c2052g1Quotes : List (ℕ×ℕ) := [(7,7396),(19,7400),(13,7402),(0,7407),(25,7408),(24,7412),(3,7416),(9,7419),(5,7423),(6,7426),(9,7428),(1,7430),(20,7431),(4,7434),(11,7436),(0,7439)]
private def c2052g1 := absTableU 2 27762 c2052g1Quotes
private theorem c2052g1OK : p109.wheel.CapTable c2052g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27762 c2052g1Quotes (by decide +kernel)
private def c2052g2Quotes : List (ℕ×ℕ) := [(14,7442),(15,7445),(2,7448),(22,7449),(22,7454),(13,7460),(7,7464),(7,7466),(2,7468),(14,7469),(5,7471),(45,7474),(1,7485),(9,7486),(7,7488),(0,7490)]
private def c2052g2 := absTableU 2 27964 c2052g2Quotes
private theorem c2052g2OK : p109.wheel.CapTable c2052g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27964 c2052g2Quotes (by decide +kernel)
private def c2052g3Quotes : List (ℕ×ℕ) := [(35,7496),(1,7502),(2,7504),(11,7505),(2,7510),(9,7511),(32,7515),(7,7522),(3,7523),(1,7524),(7,7525),(10,7528),(16,7531),(2,7535),(18,7536),(0,7541)]
private def c2052g3 := absTableU 2 28189 c2052g3Quotes
private theorem c2052g3OK : p109.wheel.CapTable c2052g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28189 c2052g3Quotes (by decide +kernel)
private def c2052g4Quotes : List (ℕ×ℕ) := [(7,7542),(9,7544),(10,7546),(6,7548),(14,7550),(7,7552),(7,7555),(3,7557),(3,7558),(6,7559),(6,7560),(12,7562),(16,7567),(7,7571),(7,7573),(0,7574)]
private def c2052g4 := absTableU 2 28366 c2052g4Quotes
private theorem c2052g4OK : p109.wheel.CapTable c2052g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28366 c2052g4Quotes (by decide +kernel)
private def c2052g5Quotes : List (ℕ×ℕ) := [(0,7575),(1,7576),(16,7577),(1,7581),(12,7582),(2,7586),(4,7587),(3,7590),(4,7591),(14,7593),(2,7594),(1,7595),(2,7596),(4,7598),(6,7601),(0,7603)]
private def c2052g5 := absTableU 2 28503 c2052g5Quotes
private theorem c2052g5OK : p109.wheel.CapTable c2052g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28503 c2052g5Quotes (by decide +kernel)
private def c2052g6Quotes : List (ℕ×ℕ) := [(13,7604),(12,7606),(9,7608),(1,7609),(4,7610),(9,7611),(1,7613),(2,7614),(29,7615),(9,7619),(1,7623),(2,7624),(18,7625),(5,7631),(1,7633),(0,7634)]
private def c2052g6 := absTableU 2 28591 c2052g6Quotes
private theorem c2052g6OK : p109.wheel.CapTable c2052g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28591 c2052g6Quotes (by decide +kernel)
private def c2052g7Quotes : List (ℕ×ℕ) := [(9,7635),(1,7640),(0,7641),(6,7642),(12,7644),(6,7646),(14,7647),(7,7650),(2,7651),(2,7652),(9,7653),(4,7654),(3,7656),(5,7658),(2,7660),(0,7661)]
private def c2052g7 := absTableU 2 28725 c2052g7Quotes
private theorem c2052g7OK : p109.wheel.CapTable c2052g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28725 c2052g7Quotes (by decide +kernel)
private def c2052g8Quotes : List (ℕ×ℕ) := [(28,7663),(17,7664),(0,7666),(4,7667),(3,7670),(2,7671),(4,7672),(19,7673),(3,7677),(3,7679),(1,7681),(5,7682),(15,7683),(5,7687),(14,7690),(0,7695)]
private def c2052g8 := absTableU 2 28828 c2052g8Quotes
private theorem c2052g8OK : p109.wheel.CapTable c2052g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28828 c2052g8Quotes (by decide +kernel)
private def c2052g9Quotes : List (ℕ×ℕ) := [(6,7696),(12,7697),(4,7699),(5,7700),(2,7702),(0,7703),(10,7704),(12,7707),(2,7709),(1,7710),(26,7712),(8,7719),(21,7721),(11,7723),(2,7726),(0,7727)]
private def c2052g9 := absTableU 2 28976 c2052g9Quotes
private theorem c2052g9OK : p109.wheel.CapTable c2052g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28976 c2052g9Quotes (by decide +kernel)
private def c2052g10Quotes : List (ℕ×ℕ) := [(38,7733),(3,7738),(5,7739),(0,7742),(1,7743),(7,7744),(9,7746),(10,7750),(9,7752),(46,7757),(14,7764),(24,7767),(1,7773),(5,7775),(0,7779),(0,7780)]
private def c2052g10 := absTableU 2 29130 c2052g10Quotes
private theorem c2052g10OK : p109.wheel.CapTable c2052g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29130 c2052g10Quotes (by decide +kernel)
private def c2052g11Quotes : List (ℕ×ℕ) := [(3,7781),(5,7783),(17,7784),(7,7788),(0,7790),(4,7791),(8,7792),(29,7794),(16,7799),(21,7803),(0,7807),(11,7808),(1,7812),(6,7813),(5,7816),(0,7820)]
private def c2052g11 := absTableU 2 29322 c2052g11Quotes
private theorem c2052g11OK : p109.wheel.CapTable c2052g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29322 c2052g11Quotes (by decide +kernel)
private def c2052g12Quotes : List (ℕ×ℕ) := [(30,7822),(16,7827),(15,7831),(22,7834),(9,7837),(10,7840),(4,7841),(1,7843),(1,7844),(18,7845),(4,7849),(1,7850),(25,7851),(13,7855),(17,7859),(0,7863)]
private def c2052g12 := absTableU 2 29475 c2052g12Quotes
private theorem c2052g12OK : p109.wheel.CapTable c2052g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29475 c2052g12Quotes (by decide +kernel)
private def c2052g13Quotes : List (ℕ×ℕ) := [(14,7866),(6,7871),(14,7873),(18,7878),(3,7882),(31,7884),(11,7890),(2,7894),(12,7896),(17,7899),(14,7903),(11,7905),(14,7909),(8,7915),(22,7916),(0,7923)]
private def c2052g13 := absTableU 2 29686 c2052g13Quotes
private theorem c2052g13OK : p109.wheel.CapTable c2052g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29686 c2052g13Quotes (by decide +kernel)
private def c2052g14Quotes : List (ℕ×ℕ) := [(29,7927),(1,7931),(23,7932),(29,7934),(4,7940),(40,7942),(2,7950),(25,7953),(5,7961),(21,7964),(14,7966),(32,7972),(16,7980),(34,7985),(27,7995),(0,8000)]
private def c2052g14 := absTableU 2 29911 c2052g14Quotes
private theorem c2052g14OK : p109.wheel.CapTable c2052g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29911 c2052g14Quotes (by decide +kernel)
private def c2052g15Quotes : List (ℕ×ℕ) := [(6,8009),(29,8012),(44,8017),(44,8028),(35,8038),(6,8048),(49,8050),(23,8059),(33,8063),(74,8071),(13,8091),(62,8098),(36,8118),(61,8124),(25,8142),(0,8150)]
private def c2052g15 := absTableU 2 30248 c2052g15Quotes
private theorem c2052g15OK : p109.wheel.CapTable c2052g15 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30248 c2052g15Quotes (by decide +kernel)
private def c2052g16Quotes : List (ℕ×ℕ) := [(0,8168)]
private def c2052g16 := absTableU 2 30898 c2052g16Quotes
private theorem c2052g16OK : p109.wheel.CapTable c2052g16 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30898 c2052g16Quotes (by decide +kernel)
def box2052 := ((((c2052g0 ++ c2052g1) ++ (c2052g2 ++ c2052g3)) ++ ((c2052g4 ++ c2052g5) ++ (c2052g6 ++ c2052g7))) ++ (((c2052g8 ++ c2052g9) ++ (c2052g10 ++ c2052g11)) ++ ((c2052g12 ++ c2052g13) ++ (c2052g14 ++ (c2052g15 ++ c2052g16)))))
theorem paid2052 : PrimeHeightJob row job step2052 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2052g0OK c2052g1OK) (PhysicalCap.append c2052g2OK c2052g3OK)) (PhysicalCap.append (PhysicalCap.append c2052g4OK c2052g5OK) (PhysicalCap.append c2052g6OK c2052g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2052g8OK c2052g9OK) (PhysicalCap.append c2052g10OK c2052g11OK)) (PhysicalCap.append (PhysicalCap.append c2052g12OK c2052g13OK) (PhysicalCap.append c2052g14OK (PhysicalCap.append c2052g15OK c2052g16OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1230938115927000000 223818000000 747843478000000
private def c2054g0Quotes : List (ℕ×ℕ) := [(31,6830),(25,6840),(4,6848),(12,6849),(24,6854),(1,6857),(64,6858),(0,6866),(63,6867),(6,6881),(10,6883),(1,6885),(49,6886),(3,6899),(14,6902),(0,6905)]
private def c2054g0 := absTableU 2 25445 c2054g0Quotes
private theorem c2054g0OK : p109.wheel.CapTable c2054g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25445 c2054g0Quotes (by decide +kernel)
private def c2054g1Quotes : List (ℕ×ℕ) := [(22,6907),(5,6917),(15,6919),(28,6920),(23,6924),(0,6928),(13,6929),(18,6931),(4,6938),(14,6939),(18,6943),(7,6947),(24,6949),(5,6954),(18,6957),(0,6962)]
private def c2054g1 := absTableU 2 25774 c2054g1Quotes
private theorem c2054g1OK : p109.wheel.CapTable c2054g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25774 c2054g1Quotes (by decide +kernel)
private def c2054g2Quotes : List (ℕ×ℕ) := [(20,6963),(16,6966),(11,6971),(18,6973),(20,6976),(2,6979),(13,6981),(12,6983),(15,6988),(6,6992),(0,6994),(29,6995),(3,6999),(44,7000),(7,7011),(0,7015)]
private def c2054g2 := absTableU 2 26005 c2054g2Quotes
private theorem c2054g2OK : p109.wheel.CapTable c2054g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26005 c2054g2Quotes (by decide +kernel)
private def c2054g3Quotes : List (ℕ×ℕ) := [(7,7019),(4,7020),(6,7021),(46,7023),(9,7036),(5,7038),(1,7039),(11,7040),(0,7042),(4,7044),(24,7046),(6,7052),(12,7054),(1,7056),(1,7057),(0,7058)]
private def c2054g3 := absTableU 2 26243 c2054g3Quotes
private theorem c2054g3OK : p109.wheel.CapTable c2054g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26243 c2054g3Quotes (by decide +kernel)
private def c2054g4Quotes : List (ℕ×ℕ) := [(15,7061),(1,7064),(8,7065),(1,7068),(6,7069),(5,7071),(13,7073),(2,7076),(27,7078),(19,7083),(4,7085),(1,7086),(14,7087),(2,7090),(3,7091),(0,7094)]
private def c2054g4 := absTableU 2 26404 c2054g4Quotes
private theorem c2054g4OK : p109.wheel.CapTable c2054g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26404 c2054g4Quotes (by decide +kernel)
private def c2054g5Quotes : List (ℕ×ℕ) := [(2,7097),(2,7099),(1,7101),(11,7102),(11,7105),(5,7107),(1,7110),(16,7111),(2,7115),(7,7116),(6,7117),(1,7119),(3,7120),(37,7122),(2,7129),(0,7131)]
private def c2054g5 := absTableU 2 26575 c2054g5Quotes
private theorem c2054g5OK : p109.wheel.CapTable c2054g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26575 c2054g5Quotes (by decide +kernel)
private def c2054g6Quotes : List (ℕ×ℕ) := [(7,7133),(11,7137),(13,7138),(6,7139),(6,7141),(5,7143),(1,7146),(5,7147),(4,7150),(7,7152),(8,7153),(5,7155),(13,7158),(0,7161),(4,7162),(0,7164)]
private def c2054g6 := absTableU 2 26701 c2054g6Quotes
private theorem c2054g6OK : p109.wheel.CapTable c2054g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26701 c2054g6Quotes (by decide +kernel)
private def c2054g7Quotes : List (ℕ×ℕ) := [(2,7166),(5,7167),(0,7168),(5,7169),(0,7170),(0,7171),(12,7172),(1,7174),(12,7175),(7,7178),(8,7179),(5,7181),(13,7183),(3,7186),(11,7189),(0,7190)]
private def c2054g7 := absTableU 2 26820 c2054g7Quotes
private theorem c2054g7OK : p109.wheel.CapTable c2054g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26820 c2054g7Quotes (by decide +kernel)
private def c2054g8Quotes : List (ℕ×ℕ) := [(4,7193),(8,7195),(6,7196),(2,7198),(2,7200),(1,7201),(27,7202),(2,7203),(1,7205),(8,7206),(8,7209),(6,7215),(34,7216),(19,7222),(0,7228),(0,7229)]
private def c2054g8 := absTableU 2 26929 c2054g8Quotes
private theorem c2054g8OK : p109.wheel.CapTable c2054g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26929 c2054g8Quotes (by decide +kernel)
private def c2054g9Quotes : List (ℕ×ℕ) := [(5,7230),(4,7232),(8,7233),(29,7235),(2,7246),(8,7247),(23,7248),(5,7250),(14,7253),(27,7255),(4,7260),(9,7261),(4,7264),(8,7266),(8,7268),(0,7272)]
private def c2054g9 := absTableU 2 27076 c2054g9Quotes
private theorem c2054g9OK : p109.wheel.CapTable c2054g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27076 c2054g9Quotes (by decide +kernel)
private def c2054g10Quotes : List (ℕ×ℕ) := [(1,7273),(1,7274),(27,7276),(29,7278),(2,7284),(15,7285),(1,7289),(0,7290),(11,7291),(2,7292),(14,7294),(1,7297),(29,7298),(29,7304),(5,7311),(0,7313)]
private def c2054g10 := absTableU 2 27250 c2054g10Quotes
private theorem c2054g10OK : p109.wheel.CapTable c2054g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27250 c2054g10Quotes (by decide +kernel)
private def c2054g11Quotes : List (ℕ×ℕ) := [(7,7314),(7,7318),(1,7322),(19,7323),(1,7326),(4,7328),(9,7329),(20,7331),(1,7333),(22,7334),(12,7341),(8,7347),(23,7350),(12,7359),(1,7361),(0,7362)]
private def c2054g11 := absTableU 2 27435 c2054g11Quotes
private theorem c2054g11OK : p109.wheel.CapTable c2054g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27435 c2054g11Quotes (by decide +kernel)
private def c2054g12Quotes : List (ℕ×ℕ) := [(33,7364),(0,7369),(14,7370),(0,7373),(25,7374),(19,7376),(12,7383),(16,7387),(9,7393),(7,7394),(1,7399),(21,7400),(40,7403),(9,7413),(12,7415),(0,7416)]
private def c2054g12 := absTableU 2 27623 c2054g12Quotes
private theorem c2054g12OK : p109.wheel.CapTable c2054g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27623 c2054g12Quotes (by decide +kernel)
private def c2054g13Quotes : List (ℕ×ℕ) := [(8,7422),(56,7426),(45,7439),(59,7445),(4,7458),(21,7460),(31,7466),(9,7474),(11,7477),(23,7483),(40,7485),(45,7496),(26,7507),(1,7516),(35,7517),(0,7523)]
private def c2054g13 := absTableU 2 27867 c2054g13Quotes
private theorem c2054g13OK : p109.wheel.CapTable c2054g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27867 c2054g13Quotes (by decide +kernel)
private def c2054g14Quotes : List (ℕ×ℕ) := [(27,7533),(78,7541),(36,7558),(26,7568),(30,7574),(86,7585),(85,7609),(0,7629),(0,7630)]
private def c2054g14 := absTableU 2 28330 c2054g14Quotes
private theorem c2054g14OK : p109.wheel.CapTable c2054g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28330 c2054g14Quotes (by decide +kernel)
def box2054 := (((c2054g0 ++ (c2054g1 ++ c2054g2)) ++ ((c2054g3 ++ c2054g4) ++ (c2054g5 ++ c2054g6))) ++ (((c2054g7 ++ c2054g8) ++ (c2054g9 ++ c2054g10)) ++ ((c2054g11 ++ c2054g12) ++ (c2054g13 ++ c2054g14))))
theorem paid2054 : PrimeHeightJob row job step2054 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2054g0OK (PhysicalCap.append c2054g1OK c2054g2OK)) (PhysicalCap.append (PhysicalCap.append c2054g3OK c2054g4OK) (PhysicalCap.append c2054g5OK c2054g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2054g7OK c2054g8OK) (PhysicalCap.append c2054g9OK c2054g10OK)) (PhysicalCap.append (PhysicalCap.append c2054g11OK c2054g12OK) (PhysicalCap.append c2054g13OK c2054g14OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1227090232817000000 223316000000 747284626000000
private def c2056g0Quotes : List (ℕ×ℕ) := [(69,6378),(63,6396),(4,6413),(68,6415),(1,6429),(5,6431),(70,6433),(16,6448),(7,6450),(44,6454),(3,6467),(22,6469),(32,6476),(16,6480),(7,6484),(0,6487)]
private def c2056g0 := absTableU 2 23676 c2056g0Quotes
private theorem c2056g0OK : p109.wheel.CapTable c2056g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23676 c2056g0Quotes (by decide +kernel)
private def c2056g1Quotes : List (ℕ×ℕ) := [(30,6489),(8,6498),(11,6502),(14,6505),(0,6508),(16,6509),(11,6513),(5,6517),(20,6519),(11,6523),(6,6527),(2,6530),(16,6532),(1,6534),(2,6535),(0,6536)]
private def c2056g1 := absTableU 2 24125 c2056g1Quotes
private theorem c2056g1OK : p109.wheel.CapTable c2056g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24125 c2056g1Quotes (by decide +kernel)
private def c2056g2Quotes : List (ℕ×ℕ) := [(23,6537),(2,6541),(4,6543),(8,6545),(3,6548),(1,6549),(3,6550),(25,6552),(12,6556),(15,6559),(10,6562),(13,6564),(17,6566),(5,6570),(11,6572),(0,6575)]
private def c2056g2 := absTableU 2 24301 c2056g2Quotes
private theorem c2056g2OK : p109.wheel.CapTable c2056g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24301 c2056g2Quotes (by decide +kernel)
private def c2056g3Quotes : List (ℕ×ℕ) := [(7,6582),(2,6585),(5,6586),(0,6588),(13,6590),(8,6593),(3,6594),(11,6596),(5,6599),(16,6601),(2,6606),(0,6607),(5,6608),(1,6610),(4,6611),(0,6613)]
private def c2056g3 := absTableU 2 24496 c2056g3Quotes
private theorem c2056g3OK : p109.wheel.CapTable c2056g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24496 c2056g3Quotes (by decide +kernel)
private def c2056g4Quotes : List (ℕ×ℕ) := [(1,6614),(23,6615),(8,6616),(12,6619),(2,6620),(8,6621),(8,6624),(3,6626),(1,6627),(7,6628),(9,6630),(7,6632),(5,6636),(13,6638),(1,6641),(0,6643)]
private def c2056g4 := absTableU 2 24595 c2056g4Quotes
private theorem c2056g4OK : p109.wheel.CapTable c2056g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24595 c2056g4Quotes (by decide +kernel)
private def c2056g5Quotes : List (ℕ×ℕ) := [(1,6644),(11,6645),(15,6647),(5,6650),(7,6652),(2,6654),(6,6655),(1,6657),(1,6658),(11,6659),(10,6661),(2,6663),(8,6664),(4,6665),(8,6666),(0,6669)]
private def c2056g5 := absTableU 2 24730 c2056g5Quotes
private theorem c2056g5OK : p109.wheel.CapTable c2056g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24730 c2056g5Quotes (by decide +kernel)
private def c2056g6Quotes : List (ℕ×ℕ) := [(29,6671),(5,6676),(2,6679),(23,6680),(11,6681),(0,6683),(13,6684),(0,6685),(5,6687),(2,6690),(2,6691),(6,6693),(11,6695),(0,6698),(6,6699),(0,6700)]
private def c2056g6 := absTableU 2 24840 c2056g6Quotes
private theorem c2056g6OK : p109.wheel.CapTable c2056g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24840 c2056g6Quotes (by decide +kernel)
private def c2056g7Quotes : List (ℕ×ℕ) := [(12,6702),(7,6706),(10,6708),(7,6711),(17,6714),(10,6717),(2,6722),(20,6724),(16,6727),(3,6730),(0,6731),(4,6732),(20,6734),(17,6737),(17,6742),(0,6748)]
private def c2056g7 := absTableU 2 24981 c2056g7Quotes
private theorem c2056g7OK : p109.wheel.CapTable c2056g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24981 c2056g7Quotes (by decide +kernel)
private def c2056g8Quotes : List (ℕ×ℕ) := [(1,6749),(1,6750),(2,6751),(14,6752),(2,6757),(2,6760),(12,6761),(7,6765),(10,6768),(12,6771),(12,6773),(8,6776),(1,6779),(2,6780),(9,6781),(0,6783)]
private def c2056g8 := absTableU 2 25163 c2056g8Quotes
private theorem c2056g8OK : p109.wheel.CapTable c2056g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25163 c2056g8Quotes (by decide +kernel)
private def c2056g9Quotes : List (ℕ×ℕ) := [(6,6784),(5,6786),(27,6788),(4,6795),(2,6796),(9,6797),(1,6800),(6,6801),(7,6803),(4,6806),(9,6807),(2,6810),(10,6811),(9,6814),(15,6815),(0,6820)]
private def c2056g9 := absTableU 2 25280 c2056g9Quotes
private theorem c2056g9OK : p109.wheel.CapTable c2056g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25280 c2056g9Quotes (by decide +kernel)
private def c2056g10Quotes : List (ℕ×ℕ) := [(10,6821),(2,6825),(23,6826),(14,6832),(4,6837),(1,6839),(8,6840),(1,6841),(1,6842),(7,6843),(4,6846),(7,6848),(4,6850),(1,6852),(4,6853),(0,6855)]
private def c2056g10 := absTableU 2 25417 c2056g10Quotes
private theorem c2056g10OK : p109.wheel.CapTable c2056g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25417 c2056g10Quotes (by decide +kernel)
private def c2056g11Quotes : List (ℕ×ℕ) := [(6,6860),(1,6861),(23,6862),(22,6864),(14,6866),(13,6872),(16,6874),(3,6877),(19,6878),(1,6882),(31,6883),(5,6889),(17,6891),(10,6895),(0,6902),(0,6903)]
private def c2056g11 := absTableU 2 25557 c2056g11Quotes
private theorem c2056g11OK : p109.wheel.CapTable c2056g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25557 c2056g11Quotes (by decide +kernel)
private def c2056g12Quotes : List (ℕ×ℕ) := [(13,6907),(2,6913),(3,6915),(35,6916),(35,6921),(6,6927),(25,6930),(4,6936),(17,6937),(0,6941),(40,6942),(3,6950),(15,6952),(45,6958),(3,6968),(0,6970)]
private def c2056g12 := absTableU 2 25774 c2056g12Quotes
private theorem c2056g12OK : p109.wheel.CapTable c2056g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25774 c2056g12Quotes (by decide +kernel)
private def c2056g13Quotes : List (ℕ×ℕ) := [(35,6974),(2,6978),(14,6979),(9,6982),(6,6986),(61,6989),(23,7001),(24,7007),(33,7016),(8,7025),(8,7027),(91,7028),(50,7055),(12,7069),(62,7073),(0,7085)]
private def c2056g13 := absTableU 2 26056 c2056g13Quotes
private theorem c2056g13OK : p109.wheel.CapTable c2056g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26056 c2056g13Quotes (by decide +kernel)
private def c2056g14Quotes : List (ℕ×ℕ) := [(56,7110),(0,7124)]
private def c2056g14 := absTableU 2 26613 c2056g14Quotes
private theorem c2056g14OK : p109.wheel.CapTable c2056g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26613 c2056g14Quotes (by decide +kernel)
def box2056 := (((c2056g0 ++ (c2056g1 ++ c2056g2)) ++ ((c2056g3 ++ c2056g4) ++ (c2056g5 ++ c2056g6))) ++ (((c2056g7 ++ c2056g8) ++ (c2056g9 ++ c2056g10)) ++ ((c2056g11 ++ c2056g12) ++ (c2056g13 ++ c2056g14))))
theorem paid2056 : PrimeHeightJob row job step2056 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2056g0OK (PhysicalCap.append c2056g1OK c2056g2OK)) (PhysicalCap.append (PhysicalCap.append c2056g3OK c2056g4OK) (PhysicalCap.append c2056g5OK c2056g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2056g7OK c2056g8OK) (PhysicalCap.append c2056g9OK c2056g10OK)) (PhysicalCap.append (PhysicalCap.append c2056g11OK c2056g12OK) (PhysicalCap.append c2056g13OK c2056g14OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2056 rfl (by decide +kernel) (by decide +kernel)
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1223798202724000000 222816000000 746726609000000
private def c2058g0Quotes : List (ℕ×ℕ) := [(52,5960),(11,5976),(79,5980),(1,5992),(11,5993),(37,5998),(30,6009),(2,6016),(13,6018),(2,6023),(16,6025),(48,6028),(3,6038),(1,6040),(15,6041),(0,6047)]
private def c2058g0 := absTableU 2 22018 c2058g0Quotes
private theorem c2058g0OK : p109.wheel.CapTable c2058g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22018 c2058g0Quotes (by decide +kernel)
private def c2058g1Quotes : List (ℕ×ℕ) := [(3,6058),(5,6059),(4,6062),(13,6065),(23,6066),(20,6071),(3,6074),(4,6076),(15,6078),(7,6084),(6,6087),(2,6090),(2,6092),(22,6094),(2,6097),(0,6099)]
private def c2058g1 := absTableU 2 22402 c2058g1Quotes
private theorem c2058g1OK : p109.wheel.CapTable c2058g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22402 c2058g1Quotes (by decide +kernel)
private def c2058g2Quotes : List (ℕ×ℕ) := [(9,6100),(13,6101),(2,6104),(2,6106),(3,6107),(13,6108),(3,6112),(19,6114),(9,6117),(2,6121),(1,6123),(12,6124),(21,6126),(18,6133),(2,6134),(0,6135)]
private def c2058g2 := absTableU 2 22566 c2058g2Quotes
private theorem c2058g2OK : p109.wheel.CapTable c2058g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22566 c2058g2Quotes (by decide +kernel)
private def c2058g3Quotes : List (ℕ×ℕ) := [(8,6140),(5,6144),(6,6145),(22,6149),(4,6152),(12,6153),(0,6156),(3,6158),(0,6160),(10,6161),(3,6164),(16,6166),(3,6168),(11,6169),(2,6171),(0,6172)]
private def c2058g3 := absTableU 2 22726 c2058g3Quotes
private theorem c2058g3OK : p109.wheel.CapTable c2058g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22726 c2058g3Quotes (by decide +kernel)
private def c2058g4Quotes : List (ℕ×ℕ) := [(6,6173),(4,6176),(9,6178),(20,6181),(2,6182),(1,6184),(5,6185),(3,6186),(4,6187),(5,6188),(0,6190),(1,6191),(5,6193),(3,6194),(24,6196),(0,6199)]
private def c2058g4 := absTableU 2 22848 c2058g4Quotes
private theorem c2058g4OK : p109.wheel.CapTable c2058g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22848 c2058g4Quotes (by decide +kernel)
private def c2058g5Quotes : List (ℕ×ℕ) := [(8,6200),(1,6202),(4,6203),(6,6205),(0,6207),(6,6209),(9,6210),(17,6213),(2,6214),(6,6215),(4,6217),(6,6218),(1,6220),(1,6221),(8,6222),(0,6224)]
private def c2058g5 := absTableU 2 22957 c2058g5Quotes
private theorem c2058g5OK : p109.wheel.CapTable c2058g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22957 c2058g5Quotes (by decide +kernel)
private def c2058g6Quotes : List (ℕ×ℕ) := [(4,6229),(6,6230),(8,6231),(11,6234),(2,6235),(3,6236),(1,6239),(2,6240),(1,6241),(5,6242),(2,6244),(10,6245),(10,6248),(3,6250),(19,6253),(0,6254)]
private def c2058g6 := absTableU 2 23068 c2058g6Quotes
private theorem c2058g6OK : p109.wheel.CapTable c2058g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23068 c2058g6Quotes (by decide +kernel)
private def c2058g7Quotes : List (ℕ×ℕ) := [(0,6256),(6,6257),(0,6258),(9,6259),(1,6260),(14,6261),(33,6263),(17,6269),(2,6272),(1,6273),(4,6274),(4,6276),(20,6278),(6,6283),(9,6284),(0,6285)]
private def c2058g7 := absTableU 2 23172 c2058g7Quotes
private theorem c2058g7OK : p109.wheel.CapTable c2058g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23172 c2058g7Quotes (by decide +kernel)
private def c2058g8Quotes : List (ℕ×ℕ) := [(0,6289),(2,6290),(4,6291),(0,6293),(11,6294),(1,6297),(17,6298),(24,6303),(2,6310),(5,6311),(2,6312),(1,6313),(5,6314),(35,6316),(2,6320),(0,6321)]
private def c2058g8 := absTableU 2 23331 c2058g8Quotes
private theorem c2058g8OK : p109.wheel.CapTable c2058g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23331 c2058g8Quotes (by decide +kernel)
private def c2058g9Quotes : List (ℕ×ℕ) := [(2,6323),(6,6325),(5,6328),(19,6329),(0,6333),(16,6334),(36,6339),(1,6349),(2,6350),(0,6351),(26,6352),(10,6355),(2,6358),(0,6359),(1,6360),(0,6361)]
private def c2058g9 := absTableU 2 23472 c2058g9Quotes
private theorem c2058g9OK : p109.wheel.CapTable c2058g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23472 c2058g9Quotes (by decide +kernel)
private def c2058g10Quotes : List (ℕ×ℕ) := [(16,6363),(22,6370),(19,6373),(23,6378),(20,6381),(2,6387),(5,6388),(3,6389),(10,6393),(0,6395),(1,6396),(24,6397),(1,6401),(3,6402),(8,6404),(0,6408)]
private def c2058g10 := absTableU 2 23616 c2058g10Quotes
private theorem c2058g10OK : p109.wheel.CapTable c2058g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23616 c2058g10Quotes (by decide +kernel)
private def c2058g11Quotes : List (ℕ×ℕ) := [(10,6417),(9,6421),(25,6423),(28,6431),(32,6439),(9,6444),(12,6446),(8,6449),(5,6450),(28,6453),(21,6460),(8,6469),(63,6473),(1,6484),(5,6485),(0,6487)]
private def c2058g11 := absTableU 2 23839 c2058g11Quotes
private theorem c2058g11OK : p109.wheel.CapTable c2058g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23839 c2058g11Quotes (by decide +kernel)
private def c2058g12Quotes : List (ℕ×ℕ) := [(4,6489),(34,6490),(26,6502),(2,6508),(41,6510),(10,6521),(16,6522),(14,6529),(46,6533),(14,6542),(9,6548),(15,6552),(22,6554),(40,6559),(49,6566),(0,6579)]
private def c2058g12 := absTableU 2 24125 c2058g12Quotes
private theorem c2058g12OK : p109.wheel.CapTable c2058g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24125 c2058g12Quotes (by decide +kernel)
private def c2058g13Quotes : List (ℕ×ℕ) := [(0,6588),(37,6590),(35,6598),(87,6611),(27,6629),(73,6639),(0,6656)]
private def c2058g13 := absTableU 2 24513 c2058g13Quotes
private theorem c2058g13OK : p109.wheel.CapTable c2058g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24513 c2058g13Quotes (by decide +kernel)
def box2058 := (((c2058g0 ++ (c2058g1 ++ c2058g2)) ++ ((c2058g3 ++ c2058g4) ++ (c2058g5 ++ c2058g6))) ++ ((c2058g7 ++ (c2058g8 ++ c2058g9)) ++ ((c2058g10 ++ c2058g11) ++ (c2058g12 ++ c2058g13))))
theorem paid2058 : PrimeHeightJob row job step2058 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2058g0OK (PhysicalCap.append c2058g1OK c2058g2OK)) (PhysicalCap.append (PhysicalCap.append c2058g3OK c2058g4OK) (PhysicalCap.append c2058g5OK c2058g6OK))) (PhysicalCap.append (PhysicalCap.append c2058g7OK (PhysicalCap.append c2058g8OK c2058g9OK)) (PhysicalCap.append (PhysicalCap.append c2058g10OK c2058g11OK) (PhysicalCap.append c2058g12OK c2058g13OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1219809928104000000 222317000000 746169424000000
private def c2060g0Quotes : List (ℕ×ℕ) := [(41,5566),(30,5572),(14,5581),(14,5584),(25,5591),(2,5596),(9,5597),(12,5599),(9,5605),(0,5608),(14,5610),(1,5611),(26,5612),(0,5616),(5,5617),(0,5618)]
private def c2060g0 := absTableU 2 20418 c2060g0Quotes
private theorem c2060g0OK : p109.wheel.CapTable c2060g0 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20418 c2060g0Quotes (by decide +kernel)
private def c2060g1Quotes : List (ℕ×ℕ) := [(22,5619),(6,5624),(10,5628),(7,5629),(6,5632),(27,5634),(0,5639),(4,5640),(0,5642),(7,5643),(21,5645),(18,5649),(5,5652),(12,5654),(14,5657),(0,5659)]
private def c2060g1 := absTableU 2 20637 c2060g1Quotes
private theorem c2060g1OK : p109.wheel.CapTable c2060g1 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20637 c2060g1Quotes (by decide +kernel)
private def c2060g2Quotes : List (ℕ×ℕ) := [(4,5666),(0,5667),(20,5668),(2,5671),(5,5672),(8,5673),(7,5675),(4,5679),(10,5680),(1,5682),(38,5683),(1,5687),(7,5688),(12,5691),(8,5696),(0,5701)]
private def c2060g2 := absTableU 2 20830 c2060g2Quotes
private theorem c2060g2OK : p109.wheel.CapTable c2060g2 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20830 c2060g2Quotes (by decide +kernel)
private def c2060g3Quotes : List (ℕ×ℕ) := [(12,5702),(11,5706),(0,5709),(8,5710),(5,5712),(19,5716),(6,5717),(10,5718),(5,5721),(7,5724),(6,5725),(29,5727),(2,5730),(1,5731),(0,5733),(0,5734)]
private def c2060g3 := absTableU 2 20975 c2060g3Quotes
private theorem c2060g3OK : p109.wheel.CapTable c2060g3 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20975 c2060g3Quotes (by decide +kernel)
private def c2060g4Quotes : List (ℕ×ℕ) := [(1,5735),(6,5737),(5,5740),(17,5743),(1,5748),(5,5749),(14,5750),(3,5752),(1,5754),(5,5756),(0,5757),(2,5758),(17,5759),(1,5760),(0,5761),(0,5762)]
private def c2060g4 := absTableU 2 21121 c2060g4Quotes
private theorem c2060g4OK : p109.wheel.CapTable c2060g4 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21121 c2060g4Quotes (by decide +kernel)
private def c2060g5Quotes : List (ℕ×ℕ) := [(7,5764),(11,5765),(11,5767),(3,5770),(10,5772),(2,5774),(11,5775),(11,5776),(0,5777),(1,5778),(5,5779),(1,5781),(0,5782),(26,5783),(6,5787),(0,5791)]
private def c2060g5 := absTableU 2 21226 c2060g5Quotes
private theorem c2060g5OK : p109.wheel.CapTable c2060g5 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21226 c2060g5Quotes (by decide +kernel)
private def c2060g6Quotes : List (ℕ×ℕ) := [(5,5792),(0,5794),(4,5795),(0,5796),(15,5797),(6,5800),(5,5802),(1,5803),(10,5804),(1,5805),(2,5806),(16,5807),(1,5810),(0,5811),(10,5812),(0,5814)]
private def c2060g6 := absTableU 2 21351 c2060g6Quotes
private theorem c2060g6OK : p109.wheel.CapTable c2060g6 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21351 c2060g6Quotes (by decide +kernel)
private def c2060g7Quotes : List (ℕ×ℕ) := [(9,5815),(1,5817),(20,5818),(0,5822),(8,5823),(5,5825),(4,5827),(4,5829),(8,5830),(16,5834),(7,5837),(3,5839),(8,5840),(1,5841),(2,5842),(0,5843)]
private def c2060g7 := absTableU 2 21444 c2060g7Quotes
private theorem c2060g7OK : p109.wheel.CapTable c2060g7 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21444 c2060g7Quotes (by decide +kernel)
private def c2060g8Quotes : List (ℕ×ℕ) := [(2,5844),(3,5845),(10,5847),(10,5850),(5,5853),(3,5856),(5,5857),(10,5859),(2,5860),(29,5861),(5,5865),(2,5867),(0,5869),(4,5870),(0,5871),(0,5872)]
private def c2060g8 := absTableU 2 21556 c2060g8Quotes
private theorem c2060g8OK : p109.wheel.CapTable c2060g8 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21556 c2060g8Quotes (by decide +kernel)
private def c2060g9Quotes : List (ℕ×ℕ) := [(4,5874),(3,5877),(5,5879),(1,5882),(2,5883),(8,5884),(33,5887),(7,5890),(17,5892),(3,5896),(13,5897),(0,5902),(1,5903),(11,5904),(6,5906),(0,5907)]
private def c2060g9 := absTableU 2 21676 c2060g9Quotes
private theorem c2060g9OK : p109.wheel.CapTable c2060g9 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21676 c2060g9Quotes (by decide +kernel)
private def c2060g10Quotes : List (ℕ×ℕ) := [(3,5909),(2,5911),(22,5912),(1,5915),(8,5917),(8,5921),(2,5926),(7,5927),(3,5928),(6,5930),(1,5931),(17,5932),(28,5935),(1,5939),(26,5940),(0,5943)]
private def c2060g10 := absTableU 2 21811 c2060g10Quotes
private theorem c2060g10OK : p109.wheel.CapTable c2060g10 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21811 c2060g10Quotes (by decide +kernel)
private def c2060g11Quotes : List (ℕ×ℕ) := [(4,5946),(9,5949),(1,5951),(2,5952),(0,5953),(1,5954),(17,5955),(39,5960),(16,5970),(2,5974),(2,5976),(33,5978),(21,5984),(6,5987),(3,5988),(0,5989)]
private def c2060g11 := absTableU 2 21970 c2060g11Quotes
private theorem c2060g11OK : p109.wheel.CapTable c2060g11 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21970 c2060g11Quotes (by decide +kernel)
private def c2060g12Quotes : List (ℕ×ℕ) := [(6,5991),(10,5993),(3,5997),(8,5999),(8,6002),(4,6003),(16,6004),(2,6011),(24,6013),(15,6017),(13,6024),(4,6026),(1,6028),(16,6029),(29,6033),(0,6038)]
private def c2060g12 := absTableU 2 22158 c2060g12Quotes
private theorem c2060g12OK : p109.wheel.CapTable c2060g12 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22158 c2060g12Quotes (by decide +kernel)
private def c2060g13Quotes : List (ℕ×ℕ) := [(41,6041),(14,6052),(0,6054),(5,6055),(5,6058),(5,6061),(26,6064),(34,6068),(6,6074),(22,6077),(9,6086),(10,6090),(38,6095),(44,6100),(5,6111),(0,6113)]
private def c2060g13 := absTableU 2 22338 c2060g13Quotes
private theorem c2060g13OK : p109.wheel.CapTable c2060g13 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22338 c2060g13Quotes (by decide +kernel)
private def c2060g14Quotes : List (ℕ×ℕ) := [(4,6116),(9,6117),(16,6121),(13,6125),(87,6131),(3,6151),(17,6152),(8,6156),(107,6163),(21,6187),(23,6195),(68,6199),(0,6216)]
private def c2060g14 := absTableU 2 22633 c2060g14Quotes
private theorem c2060g14OK : p109.wheel.CapTable c2060g14 :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22633 c2060g14Quotes (by decide +kernel)
def box2060 := (((c2060g0 ++ (c2060g1 ++ c2060g2)) ++ ((c2060g3 ++ c2060g4) ++ (c2060g5 ++ c2060g6))) ++ (((c2060g7 ++ c2060g8) ++ (c2060g9 ++ c2060g10)) ++ ((c2060g11 ++ c2060g12) ++ (c2060g13 ++ c2060g14))))
theorem paid2060 : PrimeHeightJob row job step2060 :=
  RowWheel.cap_paid (domain:=p109.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2060g0OK (PhysicalCap.append c2060g1OK c2060g2OK)) (PhysicalCap.append (PhysicalCap.append c2060g3OK c2060g4OK) (PhysicalCap.append c2060g5OK c2060g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2060g7OK c2060g8OK) (PhysicalCap.append c2060g9OK c2060g10OK)) (PhysicalCap.append (PhysicalCap.append c2060g11OK c2060g12OK) (PhysicalCap.append c2060g13OK c2060g14OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1216901099714000000 221820000000 745613070000000
private def c2062g0Quotes : List (ℕ×ℕ) := [(50,5203),(5,5217),(45,5219),(5,5231),(20,5232),(31,5235),(3,5244),(5,5245),(38,5247),(17,5255),(1,5259),(17,5260),(37,5265),(12,5273),(4,5276),(0,5277)]
private def c2062g0 := absTableU 2 19011 c2062g0Quotes
private theorem c2062g0OK : p97.wheel.CapTable c2062g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19011 c2062g0Quotes (by decide +kernel)
private def c2062g1Quotes : List (ℕ×ℕ) := [(4,5278),(20,5279),(2,5286),(4,5287),(18,5290),(21,5295),(1,5300),(8,5301),(8,5303),(11,5306),(19,5310),(3,5313),(0,5315),(17,5316),(1,5319),(0,5320)]
private def c2062g1 := absTableU 2 19321 c2062g1Quotes
private theorem c2062g1OK : p97.wheel.CapTable c2062g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19321 c2062g1Quotes (by decide +kernel)
private def c2062g2Quotes : List (ℕ×ℕ) := [(5,5322),(22,5323),(2,5328),(1,5329),(4,5330),(0,5332),(14,5333),(14,5336),(1,5341),(11,5342),(0,5344),(29,5345),(1,5352),(2,5353),(5,5355),(0,5356)]
private def c2062g2 := absTableU 2 19476 c2062g2Quotes
private theorem c2062g2OK : p97.wheel.CapTable c2062g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19476 c2062g2Quotes (by decide +kernel)
private def c2062g3Quotes : List (ℕ×ℕ) := [(1,5358),(4,5359),(10,5361),(11,5363),(1,5365),(0,5366),(19,5367),(13,5370),(3,5372),(3,5374),(3,5375),(3,5377),(12,5379),(4,5380),(14,5382),(0,5385)]
private def c2062g3 := absTableU 2 19606 c2062g3Quotes
private theorem c2062g3OK : p97.wheel.CapTable c2062g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19606 c2062g3Quotes (by decide +kernel)
private def c2062g4Quotes : List (ℕ×ℕ) := [(1,5387),(7,5388),(4,5390),(2,5391),(3,5393),(6,5395),(11,5397),(3,5399),(5,5401),(4,5404),(2,5406),(3,5407),(1,5408),(8,5409),(16,5411),(0,5413)]
private def c2062g4 := absTableU 2 19726 c2062g4Quotes
private theorem c2062g4OK : p97.wheel.CapTable c2062g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19726 c2062g4Quotes (by decide +kernel)
private def c2062g5Quotes : List (ℕ×ℕ) := [(6,5414),(15,5415),(1,5419),(0,5420),(1,5421),(4,5423),(4,5424),(1,5425),(6,5426),(17,5428),(1,5429),(0,5430),(11,5431),(4,5432),(4,5433),(0,5435)]
private def c2062g5 := absTableU 2 19820 c2062g5Quotes
private theorem c2062g5OK : p97.wheel.CapTable c2062g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19820 c2062g5Quotes (by decide +kernel)
private def c2062g6Quotes : List (ℕ×ℕ) := [(1,5436),(1,5437),(3,5438),(17,5439),(19,5441),(6,5443),(1,5445),(2,5446),(1,5447),(20,5448),(2,5453),(1,5455),(1,5456),(2,5457),(11,5459),(0,5460)]
private def c2062g6 := absTableU 2 19913 c2062g6Quotes
private theorem c2062g6OK : p97.wheel.CapTable c2062g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19913 c2062g6Quotes (by decide +kernel)
private def c2062g7Quotes : List (ℕ×ℕ) := [(1,5461),(0,5463),(7,5464),(3,5465),(5,5467),(2,5471),(10,5473),(0,5475),(1,5477),(33,5479),(7,5481),(2,5482),(0,5483),(2,5484),(2,5485),(0,5486)]
private def c2062g7 := absTableU 2 20020 c2062g7Quotes
private theorem c2062g7OK : p97.wheel.CapTable c2062g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20020 c2062g7Quotes (by decide +kernel)
private def c2062g8Quotes : List (ℕ×ℕ) := [(0,5489),(22,5490),(2,5493),(0,5494),(10,5495),(8,5497),(6,5499),(9,5500),(4,5501),(5,5503),(4,5506),(2,5507),(0,5508),(4,5509),(14,5511),(0,5514)]
private def c2062g8 := absTableU 2 20118 c2062g8Quotes
private theorem c2062g8OK : p97.wheel.CapTable c2062g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20118 c2062g8Quotes (by decide +kernel)
private def c2062g9Quotes : List (ℕ×ℕ) := [(3,5517),(5,5519),(12,5520),(4,5521),(2,5522),(5,5524),(2,5526),(12,5527),(7,5529),(17,5531),(0,5534),(1,5535),(3,5536),(7,5537),(0,5539),(0,5540)]
private def c2062g9 := absTableU 2 20228 c2062g9Quotes
private theorem c2062g9OK : p97.wheel.CapTable c2062g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20228 c2062g9Quotes (by decide +kernel)
private def c2062g10Quotes : List (ℕ×ℕ) := [(5,5543),(3,5545),(10,5547),(17,5549),(1,5552),(8,5553),(0,5556),(8,5557),(17,5561),(2,5565),(1,5566),(2,5567),(20,5569),(17,5571),(20,5573),(0,5577)]
private def c2062g10 := absTableU 2 20335 c2062g10Quotes
private theorem c2062g10OK : p97.wheel.CapTable c2062g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20335 c2062g10Quotes (by decide +kernel)
private def c2062g11Quotes : List (ℕ×ℕ) := [(5,5579),(13,5582),(4,5584),(8,5586),(1,5590),(8,5592),(14,5594),(16,5596),(5,5601),(0,5603),(3,5604),(6,5606),(0,5607),(1,5608),(17,5609),(0,5613)]
private def c2062g11 := absTableU 2 20485 c2062g11Quotes
private theorem c2062g11OK : p97.wheel.CapTable c2062g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20485 c2062g11Quotes (by decide +kernel)
private def c2062g12Quotes : List (ℕ×ℕ) := [(10,5617),(22,5621),(4,5626),(1,5629),(17,5630),(7,5633),(1,5636),(2,5637),(2,5638),(19,5639),(8,5641),(32,5646),(19,5652),(30,5656),(3,5664),(0,5666)]
private def c2062g12 := absTableU 2 20626 c2062g12Quotes
private theorem c2062g12OK : p97.wheel.CapTable c2062g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20626 c2062g12Quotes (by decide +kernel)
private def c2062g13Quotes : List (ℕ×ℕ) := [(24,5670),(16,5675),(10,5679),(33,5683),(5,5687),(21,5689),(12,5695),(24,5700),(2,5710),(1,5711),(42,5712),(41,5721),(42,5733),(6,5739),(15,5743),(0,5750)]
private def c2062g13 := absTableU 2 20835 c2062g13Quotes
private theorem c2062g13OK : p97.wheel.CapTable c2062g13 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 20835 c2062g13Quotes (by decide +kernel)
private def c2062g14Quotes : List (ℕ×ℕ) := [(48,5764),(11,5774),(13,5777),(114,5780),(0,5810)]
private def c2062g14 := absTableU 2 21198 c2062g14Quotes
private theorem c2062g14OK : p97.wheel.CapTable c2062g14 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 21198 c2062g14Quotes (by decide +kernel)
def box2062 := (((c2062g0 ++ (c2062g1 ++ c2062g2)) ++ ((c2062g3 ++ c2062g4) ++ (c2062g5 ++ c2062g6))) ++ (((c2062g7 ++ c2062g8) ++ (c2062g9 ++ c2062g10)) ++ ((c2062g11 ++ c2062g12) ++ (c2062g13 ++ c2062g14))))
theorem paid2062 : PrimeHeightJob row job step2062 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2062g0OK (PhysicalCap.append c2062g1OK c2062g2OK)) (PhysicalCap.append (PhysicalCap.append c2062g3OK c2062g4OK) (PhysicalCap.append c2062g5OK c2062g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2062g7OK c2062g8OK) (PhysicalCap.append c2062g9OK c2062g10OK)) (PhysicalCap.append (PhysicalCap.append c2062g11OK c2062g12OK) (PhysicalCap.append c2062g13OK c2062g14OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2062
end ClosedCusp.SmallWheel217
