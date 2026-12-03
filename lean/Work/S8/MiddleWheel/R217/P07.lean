import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
import Wheel.ShortShelves.U2
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1263950738443000000 229436000000 754046474000000
private def c2032g0Quotes : List (ℕ×ℕ) := [(83,14427),(98,14444),(25,14465),(88,14470),(5,14490),(67,14492),(8,14513),(13,14517),(33,14519),(15,14530),(56,14536),(34,14544),(11,14553),(18,14556),(55,14563),(0,14571)]
private def c2032g0 := absTableU 2 56931 c2032g0Quotes
private theorem c2032g0OK : p281.wheel.CapTable c2032g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 56931 c2032g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g1Quotes : List (ℕ×ℕ) := [(9,14576),(58,14580),(33,14590),(16,14599),(6,14602),(28,14603),(20,14612),(42,14617),(29,14629),(10,14634),(2,14635),(2,14636),(17,14638),(56,14643),(6,14655),(0,14658)]
private def c2032g1 := absTableU 2 57576 c2032g1Quotes
private theorem c2032g1OK : p281.wheel.CapTable c2032g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 57576 c2032g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g2Quotes : List (ℕ×ℕ) := [(45,14659),(28,14669),(7,14675),(14,14679),(12,14683),(2,14686),(33,14687),(26,14694),(1,14700),(9,14701),(22,14704),(15,14708),(4,14713),(59,14715),(8,14724),(0,14730)]
private def c2032g2 := absTableU 2 57927 c2032g2Quotes
private theorem c2032g2OK : p281.wheel.CapTable c2032g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 57927 c2032g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g3Quotes : List (ℕ×ℕ) := [(14,14733),(19,14737),(16,14740),(17,14743),(7,14747),(3,14751),(4,14755),(14,14757),(14,14761),(0,14769),(18,14770),(28,14774),(19,14779),(0,14781),(1,14782),(0,14783)]
private def c2032g3 := absTableU 2 58248 c2032g3Quotes
private theorem c2032g3OK : p281.wheel.CapTable c2032g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58248 c2032g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g4Quotes : List (ℕ×ℕ) := [(1,14786),(40,14787),(0,14794),(3,14795),(27,14796),(1,14799),(10,14800),(7,14805),(10,14808),(32,14810),(10,14816),(5,14818),(2,14820),(10,14822),(6,14825),(0,14828)]
private def c2032g4 := absTableU 2 58445 c2032g4Quotes
private theorem c2032g4OK : p281.wheel.CapTable c2032g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58445 c2032g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g5Quotes : List (ℕ×ℕ) := [(19,14830),(26,14835),(1,14840),(10,14841),(2,14842),(15,14843),(8,14847),(5,14848),(6,14850),(32,14852),(12,14858),(4,14859),(7,14860),(6,14862),(4,14863),(0,14864)]
private def c2032g5 := absTableU 2 58628 c2032g5Quotes
private theorem c2032g5OK : p281.wheel.CapTable c2032g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58628 c2032g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g6Quotes : List (ℕ×ℕ) := [(2,14865),(11,14866),(22,14870),(5,14874),(36,14877),(2,14882),(27,14885),(1,14893),(7,14894),(26,14897),(0,14898),(1,14899),(21,14900),(2,14903),(11,14905),(0,14906)]
private def c2032g6 := absTableU 2 58801 c2032g6Quotes
private theorem c2032g6OK : p281.wheel.CapTable c2032g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58801 c2032g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g7Quotes : List (ℕ×ℕ) := [(10,14907),(2,14908),(27,14909),(11,14914),(0,14918),(4,14919),(2,14921),(29,14923),(15,14929),(29,14933),(4,14939),(3,14940),(2,14942),(14,14943),(10,14947),(0,14948)]
private def c2032g7 := absTableU 2 58992 c2032g7Quotes
private theorem c2032g7OK : p281.wheel.CapTable c2032g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58992 c2032g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g8Quotes : List (ℕ×ℕ) := [(4,14951),(4,14954),(8,14956),(5,14960),(23,14961),(5,14963),(21,14965),(8,14973),(0,14975),(25,14976),(11,14982),(5,14984),(1,14985),(17,14986),(14,14990),(0,14991)]
private def c2032g8 := absTableU 2 59180 c2032g8Quotes
private theorem c2032g8OK : p281.wheel.CapTable c2032g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59180 c2032g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g9Quotes : List (ℕ×ℕ) := [(4,14992),(0,14993),(4,14994),(12,14996),(8,15001),(4,15004),(0,15006),(7,15007),(30,15009),(5,15013),(6,15014),(5,15017),(1,15018),(31,15019),(17,15023),(0,15030)]
private def c2032g9 := absTableU 2 59356 c2032g9Quotes
private theorem c2032g9OK : p281.wheel.CapTable c2032g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59356 c2032g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g10Quotes : List (ℕ×ℕ) := [(13,15031),(8,15032),(5,15036),(0,15037),(8,15038),(31,15041),(0,15046),(4,15047),(9,15049),(8,15054),(8,15055),(3,15058),(4,15059),(1,15060),(20,15061),(0,15063)]
private def c2032g10 := absTableU 2 59506 c2032g10Quotes
private theorem c2032g10OK : p281.wheel.CapTable c2032g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59506 c2032g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g11Quotes : List (ℕ×ℕ) := [(4,15065),(15,15068),(7,15071),(3,15074),(14,15075),(14,15079),(4,15083),(11,15084),(8,15087),(4,15090),(7,15093),(26,15094),(0,15101),(1,15102),(0,15103),(0,15104)]
private def c2032g11 := absTableU 2 59683 c2032g11Quotes
private theorem c2032g11OK : p281.wheel.CapTable c2032g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59683 c2032g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g12Quotes : List (ℕ×ℕ) := [(11,15106),(3,15108),(1,15110),(27,15112),(2,15114),(1,15116),(3,15117),(1,15119),(2,15120),(7,15121),(19,15124),(6,15127),(17,15129),(1,15135),(1,15136),(0,15137)]
private def c2032g12 := absTableU 2 59820 c2032g12Quotes
private theorem c2032g12OK : p281.wheel.CapTable c2032g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59820 c2032g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g13Quotes : List (ℕ×ℕ) := [(30,15138),(19,15141),(3,15145),(2,15146),(19,15147),(8,15149),(0,15150),(35,15151),(5,15160),(13,15162),(3,15164),(1,15166),(9,15167),(22,15170),(3,15175),(0,15176)]
private def c2032g13 := absTableU 2 59940 c2032g13Quotes
private theorem c2032g13OK : p281.wheel.CapTable c2032g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59940 c2032g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g14Quotes : List (ℕ×ℕ) := [(0,15178),(4,15179),(17,15181),(32,15185),(5,15189),(0,15190),(19,15191),(23,15195),(15,15201),(1,15206),(11,15208),(2,15209),(4,15211),(7,15214),(11,15216),(0,15218)]
private def c2032g14 := absTableU 2 60132 c2032g14Quotes
private theorem c2032g14OK : p281.wheel.CapTable c2032g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 60132 c2032g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g15Quotes : List (ℕ×ℕ) := [(11,15222),(13,15226),(9,15231),(5,15233),(47,15236),(9,15243),(1,15246),(0,15247),(10,15249),(5,15253),(15,15255),(14,15257),(20,15261),(19,15266),(8,15269),(0,15271)]
private def c2032g15 := absTableU 2 60312 c2032g15Quotes
private theorem c2032g15OK : p281.wheel.CapTable c2032g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 60312 c2032g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g16Quotes : List (ℕ×ℕ) := [(3,15274),(1,15275),(20,15276),(11,15279),(13,15283),(9,15284),(11,15288),(3,15291),(33,15293),(1,15302),(4,15303),(15,15305),(2,15308),(1,15311),(6,15312),(0,15313)]
private def c2032g16 := absTableU 2 60540 c2032g16Quotes
private theorem c2032g16OK : p281.wheel.CapTable c2032g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 60540 c2032g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g17Quotes : List (ℕ×ℕ) := [(32,15315),(12,15319),(2,15325),(10,15326),(16,15331),(6,15333),(29,15336),(25,15344),(21,15347),(5,15353),(13,15356),(35,15359),(3,15363),(7,15364),(1,15366),(0,15367)]
private def c2032g17 := absTableU 2 60693 c2032g17Quotes
private theorem c2032g17OK : p281.wheel.CapTable c2032g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 60693 c2032g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g18Quotes : List (ℕ×ℕ) := [(16,15374),(4,15379),(4,15380),(1,15383),(0,15384),(10,15385),(13,15388),(22,15390),(37,15391),(22,15398),(9,15405),(2,15409),(24,15412),(2,15413),(1,15416),(0,15417)]
private def c2032g18 := absTableU 2 60946 c2032g18Quotes
private theorem c2032g18OK : p281.wheel.CapTable c2032g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 60946 c2032g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g19Quotes : List (ℕ×ℕ) := [(16,15418),(39,15421),(20,15428),(9,15436),(14,15441),(17,15443),(3,15447),(36,15449),(56,15457),(5,15467),(9,15469),(5,15472),(8,15473),(9,15476),(15,15480),(0,15483)]
private def c2032g19 := absTableU 2 61140 c2032g19Quotes
private theorem c2032g19OK : p281.wheel.CapTable c2032g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 61140 c2032g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g20Quotes : List (ℕ×ℕ) := [(10,15486),(26,15489),(31,15500),(2,15506),(15,15508),(16,15511),(14,15517),(1,15520),(25,15521),(13,15526),(37,15528),(16,15534),(1,15539),(17,15540),(3,15544),(0,15545)]
private def c2032g20 := absTableU 2 61430 c2032g20Quotes
private theorem c2032g20OK : p281.wheel.CapTable c2032g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 61430 c2032g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g21Quotes : List (ℕ×ℕ) := [(2,15558),(8,15559),(44,15563),(24,15573),(6,15578),(6,15581),(56,15582),(23,15596),(18,15602),(1,15604),(2,15605),(39,15606),(4,15613),(15,15616),(2,15618),(0,15620)]
private def c2032g21 := absTableU 2 61734 c2032g21Quotes
private theorem c2032g21OK : p281.wheel.CapTable c2032g21 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 61734 c2032g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g22Quotes : List (ℕ×ℕ) := [(0,15633),(24,15634),(55,15643),(5,15654),(49,15658),(33,15666),(3,15673),(3,15675),(4,15677),(22,15678),(27,15684),(2,15691),(70,15692),(24,15707),(46,15717),(0,15724)]
private def c2032g22 := absTableU 2 62060 c2032g22Quotes
private theorem c2032g22OK : p281.wheel.CapTable c2032g22 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 62060 c2032g22Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g23Quotes : List (ℕ×ℕ) := [(29,15740),(16,15748),(6,15751),(3,15753),(44,15754),(4,15765),(44,15767),(161,15774),(21,15809),(37,15816),(14,15822),(0,15825),(3,15827),(22,15829),(94,15837),(0,15857)]
private def c2032g23 := absTableU 2 62508 c2032g23Quotes
private theorem c2032g23OK : p281.wheel.CapTable c2032g23 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 62508 c2032g23Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g24Quotes : List (ℕ×ℕ) := [(1,15888),(0,15889),(40,15890),(45,15897),(191,15912),(28,15954),(20,15958),(9,15966),(9,15970),(189,15973),(42,16024),(41,16036),(187,16051),(77,16090),(20,16105),(0,16109)]
private def c2032g24 := absTableU 2 63151 c2032g24Quotes
private theorem c2032g24OK : p281.wheel.CapTable c2032g24 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 63151 c2032g24Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2032g25Quotes : List (ℕ×ℕ) := [(199,16159),(0,16204)]
private def c2032g25 := absTableU 2 64287 c2032g25Quotes
private theorem c2032g25OK : p281.wheel.CapTable c2032g25 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 64287 c2032g25Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2032 := ((((c2032g0 ++ (c2032g1 ++ c2032g2)) ++ (c2032g3 ++ (c2032g4 ++ c2032g5))) ++ ((c2032g6 ++ (c2032g7 ++ c2032g8)) ++ ((c2032g9 ++ c2032g10) ++ (c2032g11 ++ c2032g12)))) ++ (((c2032g13 ++ (c2032g14 ++ c2032g15)) ++ (c2032g16 ++ (c2032g17 ++ c2032g18))) ++ ((c2032g19 ++ (c2032g20 ++ c2032g21)) ++ ((c2032g22 ++ c2032g23) ++ (c2032g24 ++ c2032g25)))))
theorem paid2032 : PrimeHeightJob row job step2032 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2032g0OK (PhysicalCap.append c2032g1OK c2032g2OK)) (PhysicalCap.append c2032g3OK (PhysicalCap.append c2032g4OK c2032g5OK))) (PhysicalCap.append (PhysicalCap.append c2032g6OK (PhysicalCap.append c2032g7OK c2032g8OK)) (PhysicalCap.append (PhysicalCap.append c2032g9OK c2032g10OK) (PhysicalCap.append c2032g11OK c2032g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2032g13OK (PhysicalCap.append c2032g14OK c2032g15OK)) (PhysicalCap.append c2032g16OK (PhysicalCap.append c2032g17OK c2032g18OK))) (PhysicalCap.append (PhysicalCap.append c2032g19OK (PhysicalCap.append c2032g20OK c2032g21OK)) (PhysicalCap.append (PhysicalCap.append c2032g22OK c2032g23OK) (PhysicalCap.append c2032g24OK c2032g25OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1261590365492000000 228917000000 753478317000000
private def c2034g0Quotes : List (ℕ×ℕ) := [(166,13482),(18,13513),(137,13522),(13,13555),(18,13556),(133,13562),(0,13595),(25,13596),(129,13602),(8,13631),(14,13633),(7,13638),(111,13641),(1,13669),(0,13670),(0,13671)]
private def c2034g0 := absTableU 2 52969 c2034g0Quotes
private theorem c2034g0OK : p281.wheel.CapTable c2034g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52969 c2034g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g1Quotes : List (ℕ×ℕ) := [(26,13677),(6,13683),(54,13684),(14,13700),(35,13703),(1,13708),(32,13710),(10,13719),(17,13723),(5,13729),(29,13731),(2,13737),(22,13739),(13,13746),(40,13750),(0,13759)]
private def c2034g1 := absTableU 2 53791 c2034g1Quotes
private theorem c2034g1OK : p281.wheel.CapTable c2034g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 53791 c2034g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g2Quotes : List (ℕ×ℕ) := [(1,13763),(5,13764),(6,13765),(17,13767),(14,13772),(33,13776),(4,13783),(25,13786),(11,13789),(5,13792),(46,13794),(1,13804),(10,13805),(32,13808),(16,13820),(0,13824)]
private def c2034g2 := absTableU 2 54140 c2034g2Quotes
private theorem c2034g2OK : p281.wheel.CapTable c2034g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54140 c2034g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g3Quotes : List (ℕ×ℕ) := [(0,13825),(6,13826),(44,13830),(5,13841),(6,13845),(1,13847),(24,13848),(1,13852),(5,13853),(2,13855),(9,13856),(14,13857),(5,13861),(16,13862),(9,13864),(0,13866)]
private def c2034g3 := absTableU 2 54382 c2034g3Quotes
private theorem c2034g3OK : p281.wheel.CapTable c2034g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54382 c2034g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g4Quotes : List (ℕ×ℕ) := [(15,13867),(18,13870),(11,13873),(8,13878),(2,13879),(21,13880),(5,13884),(4,13886),(38,13888),(2,13896),(6,13898),(14,13901),(2,13903),(22,13905),(3,13907),(0,13908)]
private def c2034g4 := absTableU 2 54550 c2034g4Quotes
private theorem c2034g4OK : p281.wheel.CapTable c2034g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54550 c2034g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g5Quotes : List (ℕ×ℕ) := [(12,13910),(7,13916),(6,13918),(5,13922),(16,13925),(2,13927),(27,13928),(3,13932),(18,13934),(5,13941),(0,13943),(24,13944),(6,13946),(0,13949),(6,13950),(0,13951)]
private def c2034g5 := absTableU 2 54741 c2034g5Quotes
private theorem c2034g5OK : p281.wheel.CapTable c2034g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54741 c2034g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g6Quotes : List (ℕ×ℕ) := [(5,13955),(2,13956),(1,13957),(8,13958),(28,13960),(3,13966),(0,13968),(26,13969),(1,13973),(2,13974),(0,13975),(25,13976),(3,13980),(8,13982),(4,13984),(0,13987)]
private def c2034g6 := absTableU 2 54919 c2034g6Quotes
private theorem c2034g6OK : p281.wheel.CapTable c2034g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54919 c2034g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g7Quotes : List (ℕ×ℕ) := [(7,13992),(6,13994),(10,13995),(0,14000),(1,14001),(1,14002),(25,14004),(8,14007),(4,14008),(2,14010),(11,14011),(15,14014),(0,14017),(20,14018),(3,14021),(0,14022)]
private def c2034g7 := absTableU 2 55069 c2034g7Quotes
private theorem c2034g7OK : p281.wheel.CapTable c2034g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55069 c2034g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g8Quotes : List (ℕ×ℕ) := [(1,14025),(0,14026),(1,14027),(0,14028),(15,14029),(3,14031),(2,14032),(18,14033),(15,14036),(10,14039),(3,14042),(34,14043),(2,14047),(2,14048),(10,14049),(0,14052)]
private def c2034g8 := absTableU 2 55231 c2034g8Quotes
private theorem c2034g8OK : p281.wheel.CapTable c2034g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55231 c2034g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g9Quotes : List (ℕ×ℕ) := [(5,14053),(5,14057),(8,14060),(11,14062),(12,14065),(13,14067),(29,14071),(0,14079),(13,14080),(27,14081),(1,14086),(2,14087),(8,14088),(17,14090),(17,14093),(0,14097)]
private def c2034g9 := absTableU 2 55365 c2034g9Quotes
private theorem c2034g9OK : p281.wheel.CapTable c2034g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55365 c2034g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g10Quotes : List (ℕ×ℕ) := [(0,14098),(10,14099),(2,14100),(20,14101),(6,14105),(5,14106),(31,14107),(5,14112),(5,14115),(10,14116),(10,14120),(5,14123),(19,14124),(29,14130),(3,14137),(0,14138)]
private def c2034g10 := absTableU 2 55551 c2034g10Quotes
private theorem c2034g10OK : p281.wheel.CapTable c2034g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55551 c2034g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g11Quotes : List (ℕ×ℕ) := [(1,14142),(3,14143),(7,14145),(33,14147),(5,14151),(4,14152),(8,14154),(24,14155),(23,14159),(17,14164),(10,14169),(6,14171),(23,14172),(13,14179),(17,14184),(0,14187)]
private def c2034g11 := absTableU 2 55738 c2034g11Quotes
private theorem c2034g11OK : p281.wheel.CapTable c2034g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55738 c2034g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g12Quotes : List (ℕ×ℕ) := [(8,14191),(6,14192),(9,14194),(19,14197),(31,14203),(0,14211),(14,14212),(7,14215),(9,14219),(10,14221),(0,14222),(19,14223),(5,14229),(44,14231),(25,14240),(0,14246)]
private def c2034g12 := absTableU 2 55962 c2034g12Quotes
private theorem c2034g12OK : p281.wheel.CapTable c2034g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55962 c2034g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g13Quotes : List (ℕ×ℕ) := [(3,14247),(10,14248),(6,14251),(2,14252),(7,14253),(7,14257),(35,14260),(26,14267),(2,14271),(11,14272),(10,14276),(4,14278),(17,14281),(22,14288),(2,14292),(0,14293)]
private def c2034g13 := absTableU 2 56191 c2034g13Quotes
private theorem c2034g13OK : p281.wheel.CapTable c2034g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 56191 c2034g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g14Quotes : List (ℕ×ℕ) := [(10,14300),(27,14302),(8,14308),(7,14310),(15,14312),(13,14313),(32,14316),(16,14323),(14,14330),(3,14335),(14,14337),(11,14339),(5,14343),(2,14345),(6,14347),(0,14349)]
private def c2034g14 := absTableU 2 56386 c2034g14Quotes
private theorem c2034g14OK : p281.wheel.CapTable c2034g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 56386 c2034g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g15Quotes : List (ℕ×ℕ) := [(13,14353),(0,14357),(31,14358),(18,14361),(21,14370),(30,14375),(8,14378),(41,14382),(30,14390),(14,14400),(17,14403),(22,14410),(3,14411),(11,14412),(1,14415),(0,14416)]
private def c2034g15 := absTableU 2 56620 c2034g15Quotes
private theorem c2034g15OK : p281.wheel.CapTable c2034g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 56620 c2034g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g16Quotes : List (ℕ×ℕ) := [(8,14429),(0,14431),(4,14432),(38,14434),(11,14441),(32,14444),(11,14452),(32,14454),(6,14460),(44,14462),(34,14472),(2,14478),(8,14479),(13,14482),(22,14484),(0,14490)]
private def c2034g16 := absTableU 2 56949 c2034g16Quotes
private theorem c2034g16OK : p281.wheel.CapTable c2034g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 56949 c2034g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g17Quotes : List (ℕ×ℕ) := [(15,14491),(6,14498),(20,14502),(30,14506),(57,14515),(4,14533),(4,14535),(16,14536),(19,14538),(19,14541),(65,14544),(41,14563),(34,14569),(5,14576),(3,14579),(0,14580)]
private def c2034g17 := absTableU 2 57233 c2034g17Quotes
private theorem c2034g17OK : p281.wheel.CapTable c2034g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 57233 c2034g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g18Quotes : List (ℕ×ℕ) := [(24,14588),(33,14595),(15,14601),(16,14605),(64,14609),(5,14627),(43,14629),(20,14636),(65,14643),(40,14659),(4,14667),(28,14669),(7,14675),(16,14679),(2,14684),(0,14685)]
private def c2034g18 := absTableU 2 57633 c2034g18Quotes
private theorem c2034g18OK : p281.wheel.CapTable c2034g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 57633 c2034g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g19Quotes : List (ℕ×ℕ) := [(30,14688),(26,14694),(154,14700),(56,14735),(2,14744),(3,14746),(2,14748),(30,14750),(4,14764),(4,14767),(146,14769),(81,14798),(41,14817),(4,14832),(6,14833),(0,14835)]
private def c2034g19 := absTableU 2 58044 c2034g19Quotes
private theorem c2034g19OK : p281.wheel.CapTable c2034g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58044 c2034g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g20Quotes : List (ℕ×ℕ) := [(62,14836),(69,14851),(110,14863),(70,14888),(33,14904),(22,14911),(71,14914),(29,14935),(101,14940),(89,14967),(0,14989),(110,14990),(149,15014),(127,15052),(87,15076),(0,15099)]
private def c2034g20 := absTableU 2 58662 c2034g20Quotes
private theorem c2034g20OK : p281.wheel.CapTable c2034g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 58662 c2034g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2034g21Quotes : List (ℕ×ℕ) := [(0,15129)]
private def c2034g21 := absTableU 2 59913 c2034g21Quotes
private theorem c2034g21OK : p281.wheel.CapTable c2034g21 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 59913 c2034g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2034 := ((((c2034g0 ++ c2034g1) ++ (c2034g2 ++ (c2034g3 ++ c2034g4))) ++ ((c2034g5 ++ (c2034g6 ++ c2034g7)) ++ (c2034g8 ++ (c2034g9 ++ c2034g10)))) ++ (((c2034g11 ++ c2034g12) ++ (c2034g13 ++ (c2034g14 ++ c2034g15))) ++ ((c2034g16 ++ (c2034g17 ++ c2034g18)) ++ (c2034g19 ++ (c2034g20 ++ c2034g21)))))
theorem paid2034 : PrimeHeightJob row job step2034 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2034g0OK c2034g1OK) (PhysicalCap.append c2034g2OK (PhysicalCap.append c2034g3OK c2034g4OK))) (PhysicalCap.append (PhysicalCap.append c2034g5OK (PhysicalCap.append c2034g6OK c2034g7OK)) (PhysicalCap.append c2034g8OK (PhysicalCap.append c2034g9OK c2034g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2034g11OK c2034g12OK) (PhysicalCap.append c2034g13OK (PhysicalCap.append c2034g14OK c2034g15OK))) (PhysicalCap.append (PhysicalCap.append c2034g16OK (PhysicalCap.append c2034g17OK c2034g18OK)) (PhysicalCap.append c2034g19OK (PhysicalCap.append c2034g20OK c2034g21OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1257428884004000000 228400000000 752911015000000
private def c2036g0Quotes : List (ℕ×ℕ) := [(39,12582),(41,12589),(53,12599),(52,12610),(11,12619),(36,12624),(31,12633),(14,12640),(51,12646),(4,12656),(36,12658),(23,12668),(19,12673),(8,12676),(35,12678),(0,12687)]
private def c2036g0 := absTableU 2 49143 c2036g0Quotes
private theorem c2036g0OK : p281.wheel.CapTable c2036g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49143 c2036g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g1Quotes : List (ℕ×ℕ) := [(1,12692),(29,12693),(29,12697),(1,12704),(4,12705),(49,12708),(5,12720),(9,12722),(6,12725),(7,12728),(18,12730),(19,12734),(7,12739),(19,12742),(3,12747),(0,12748)]
private def c2036g1 := absTableU 2 49636 c2036g1Quotes
private theorem c2036g1OK : p281.wheel.CapTable c2036g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49636 c2036g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g2Quotes : List (ℕ×ℕ) := [(38,12749),(4,12758),(41,12760),(24,12768),(4,12771),(8,12773),(2,12775),(8,12776),(44,12780),(30,12787),(14,12791),(8,12793),(10,12797),(12,12801),(52,12805),(0,12816)]
private def c2036g2 := absTableU 2 49861 c2036g2Quotes
private theorem c2036g2OK : p281.wheel.CapTable c2036g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49861 c2036g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g3Quotes : List (ℕ×ℕ) := [(1,12817),(21,12818),(9,12823),(18,12826),(11,12831),(8,12835),(3,12836),(7,12838),(7,12842),(5,12843),(54,12845),(8,12851),(3,12855),(7,12856),(15,12857),(0,12864)]
private def c2036g3 := absTableU 2 50176 c2036g3Quotes
private theorem c2036g3OK : p281.wheel.CapTable c2036g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50176 c2036g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g4Quotes : List (ℕ×ℕ) := [(7,12867),(1,12872),(6,12874),(20,12876),(12,12880),(14,12884),(11,12888),(1,12890),(8,12891),(5,12892),(2,12893),(16,12894),(18,12897),(35,12900),(12,12908),(0,12911)]
private def c2036g4 := absTableU 2 50398 c2036g4Quotes
private theorem c2036g4OK : p281.wheel.CapTable c2036g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50398 c2036g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g5Quotes : List (ℕ×ℕ) := [(19,12912),(2,12914),(6,12915),(0,12917),(11,12918),(4,12919),(38,12920),(4,12931),(6,12932),(0,12934),(13,12935),(5,12937),(29,12939),(15,12947),(9,12948),(0,12953)]
private def c2036g5 := absTableU 2 50583 c2036g5Quotes
private theorem c2036g5OK : p281.wheel.CapTable c2036g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50583 c2036g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g6Quotes : List (ℕ×ℕ) := [(4,12956),(1,12957),(10,12958),(3,12961),(13,12962),(2,12966),(15,12967),(14,12973),(4,12976),(6,12977),(8,12980),(4,12983),(3,12986),(23,12987),(7,12989),(0,12992)]
private def c2036g6 := absTableU 2 50766 c2036g6Quotes
private theorem c2036g6OK : p281.wheel.CapTable c2036g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50766 c2036g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g7Quotes : List (ℕ×ℕ) := [(16,12994),(0,13000),(11,13001),(1,13002),(2,13003),(0,13004),(14,13005),(9,13006),(1,13008),(5,13009),(35,13010),(1,13017),(2,13018),(1,13019),(42,13020),(0,13023)]
private def c2036g7 := absTableU 2 50911 c2036g7Quotes
private theorem c2036g7OK : p281.wheel.CapTable c2036g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50911 c2036g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g8Quotes : List (ℕ×ℕ) := [(8,13025),(6,13028),(9,13030),(0,13032),(5,13033),(2,13035),(21,13036),(11,13042),(1,13043),(38,13044),(17,13051),(9,13055),(4,13057),(44,13059),(5,13066),(0,13068)]
private def c2036g8 := absTableU 2 51069 c2036g8Quotes
private theorem c2036g8OK : p281.wheel.CapTable c2036g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51069 c2036g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g9Quotes : List (ℕ×ℕ) := [(0,13070),(1,13071),(2,13072),(0,13075),(10,13076),(3,13078),(10,13080),(5,13084),(8,13085),(2,13088),(29,13089),(3,13095),(17,13097),(14,13101),(7,13105),(0,13107)]
private def c2036g9 := absTableU 2 51270 c2036g9Quotes
private theorem c2036g9OK : p281.wheel.CapTable c2036g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51270 c2036g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g10Quotes : List (ℕ×ℕ) := [(24,13109),(5,13114),(9,13115),(5,13118),(6,13120),(38,13124),(1,13126),(6,13127),(12,13129),(12,13132),(6,13137),(1,13138),(2,13139),(0,13140),(13,13141),(0,13144)]
private def c2036g10 := absTableU 2 51400 c2036g10Quotes
private theorem c2036g10OK : p281.wheel.CapTable c2036g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51400 c2036g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g11Quotes : List (ℕ×ℕ) := [(18,13148),(27,13152),(1,13154),(8,13156),(11,13157),(4,13162),(1,13163),(4,13164),(2,13165),(2,13167),(4,13168),(11,13171),(4,13173),(21,13175),(2,13178),(0,13179)]
private def c2036g11 := absTableU 2 51563 c2036g11Quotes
private theorem c2036g11OK : p281.wheel.CapTable c2036g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51563 c2036g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g12Quotes : List (ℕ×ℕ) := [(2,13182),(0,13183),(14,13184),(1,13186),(8,13187),(5,13189),(35,13192),(5,13194),(4,13196),(1,13199),(0,13201),(16,13202),(22,13207),(8,13212),(0,13213),(0,13214)]
private def c2036g12 := absTableU 2 51702 c2036g12Quotes
private theorem c2036g12OK : p281.wheel.CapTable c2036g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51702 c2036g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g13Quotes : List (ℕ×ℕ) := [(7,13215),(14,13219),(12,13220),(1,13222),(1,13223),(13,13224),(9,13229),(4,13232),(3,13235),(1,13236),(5,13237),(4,13239),(1,13240),(4,13241),(8,13243),(0,13244)]
private def c2036g13 := absTableU 2 51840 c2036g13Quotes
private theorem c2036g13OK : p281.wheel.CapTable c2036g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51840 c2036g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g14Quotes : List (ℕ×ℕ) := [(16,13245),(1,13246),(1,13247),(19,13248),(8,13253),(2,13255),(16,13256),(7,13259),(1,13263),(23,13264),(6,13266),(0,13267),(9,13269),(2,13270),(11,13272),(0,13274)]
private def c2036g14 := absTableU 2 51943 c2036g14Quotes
private theorem c2036g14OK : p281.wheel.CapTable c2036g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51943 c2036g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g15Quotes : List (ℕ×ℕ) := [(0,13276),(26,13277),(7,13284),(9,13285),(1,13287),(18,13288),(2,13292),(13,13293),(8,13294),(11,13295),(9,13299),(8,13304),(7,13306),(12,13307),(1,13310),(0,13311)]
private def c2036g15 := absTableU 2 52083 c2036g15Quotes
private theorem c2036g15OK : p281.wheel.CapTable c2036g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52083 c2036g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g16Quotes : List (ℕ×ℕ) := [(19,13312),(15,13316),(5,13318),(3,13320),(26,13321),(8,13327),(5,13328),(56,13330),(5,13340),(3,13341),(10,13342),(1,13344),(6,13345),(23,13347),(17,13356),(0,13362)]
private def c2036g16 := absTableU 2 52233 c2036g16Quotes
private theorem c2036g16OK : p281.wheel.CapTable c2036g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52233 c2036g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g17Quotes : List (ℕ×ℕ) := [(6,13365),(5,13369),(36,13372),(16,13377),(17,13380),(1,13383),(3,13384),(1,13386),(5,13387),(18,13388),(6,13390),(6,13391),(15,13393),(2,13397),(19,13398),(0,13404)]
private def c2036g17 := absTableU 2 52458 c2036g17Quotes
private theorem c2036g17OK : p281.wheel.CapTable c2036g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52458 c2036g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g18Quotes : List (ℕ×ℕ) := [(2,13407),(23,13408),(0,13417),(13,13418),(8,13419),(8,13423),(30,13425),(2,13432),(3,13433),(6,13435),(3,13436),(33,13440),(3,13444),(10,13445),(13,13451),(0,13456)]
private def c2036g18 := absTableU 2 52650 c2036g18Quotes
private theorem c2036g18OK : p281.wheel.CapTable c2036g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52650 c2036g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g19Quotes : List (ℕ×ℕ) := [(1,13457),(34,13458),(32,13461),(0,13465),(7,13466),(23,13468),(14,13473),(3,13477),(23,13479),(23,13482),(62,13485),(2,13497),(16,13499),(4,13502),(33,13503),(0,13507)]
private def c2036g19 := absTableU 2 52823 c2036g19Quotes
private theorem c2036g19OK : p281.wheel.CapTable c2036g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 52823 c2036g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g20Quotes : List (ℕ×ℕ) := [(11,13510),(9,13512),(5,13517),(26,13520),(18,13526),(0,13530),(1,13532),(67,13533),(1,13551),(1,13552),(20,13553),(16,13555),(20,13557),(9,13564),(28,13569),(0,13579)]
private def c2036g20 := absTableU 2 53123 c2036g20Quotes
private theorem c2036g20OK : p281.wheel.CapTable c2036g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 53123 c2036g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g21Quotes : List (ℕ×ℕ) := [(28,13584),(7,13591),(18,13592),(1,13596),(8,13598),(11,13599),(17,13601),(0,13604),(50,13605),(62,13617),(8,13631),(13,13633),(29,13636),(1,13647),(13,13648),(0,13650)]
private def c2036g21 := absTableU 2 53405 c2036g21Quotes
private theorem c2036g21OK : p281.wheel.CapTable c2036g21 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 53405 c2036g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g22Quotes : List (ℕ×ℕ) := [(32,13663),(12,13670),(21,13674),(13,13679),(20,13682),(37,13689),(9,13697),(10,13701),(6,13702),(31,13705),(63,13708),(5,13729),(3,13731),(39,13732),(30,13741),(0,13751)]
private def c2036g22 := absTableU 2 53730 c2036g22Quotes
private theorem c2036g22OK : p281.wheel.CapTable c2036g22 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 53730 c2036g22Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g23Quotes : List (ℕ×ℕ) := [(4,13756),(60,13758),(16,13771),(4,13774),(39,13776),(81,13787),(2,13801),(6,13802),(21,13805),(14,13812),(6,13815),(17,13820),(47,13825),(77,13840),(35,13860),(0,13866)]
private def c2036g23 := absTableU 2 54100 c2036g23Quotes
private theorem c2036g23OK : p281.wheel.CapTable c2036g23 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54100 c2036g23Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g24Quotes : List (ℕ×ℕ) := [(3,13873),(19,13875),(138,13880),(46,13911),(34,13928),(36,13935),(96,13945),(30,13964),(36,13972),(55,13980),(35,13997),(48,14007),(104,14019),(21,14035),(2,14041),(0,14042)]
private def c2036g24 := absTableU 2 54585 c2036g24Quotes
private theorem c2036g24OK : p281.wheel.CapTable c2036g24 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 54585 c2036g24Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2036g25Quotes : List (ℕ×ℕ) := [(39,14073),(179,14083),(0,14122)]
private def c2036g25 := absTableU 2 55443 c2036g25Quotes
private theorem c2036g25OK : p281.wheel.CapTable c2036g25 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 55443 c2036g25Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2036 := ((((c2036g0 ++ (c2036g1 ++ c2036g2)) ++ (c2036g3 ++ (c2036g4 ++ c2036g5))) ++ ((c2036g6 ++ (c2036g7 ++ c2036g8)) ++ ((c2036g9 ++ c2036g10) ++ (c2036g11 ++ c2036g12)))) ++ (((c2036g13 ++ (c2036g14 ++ c2036g15)) ++ (c2036g16 ++ (c2036g17 ++ c2036g18))) ++ ((c2036g19 ++ (c2036g20 ++ c2036g21)) ++ ((c2036g22 ++ c2036g23) ++ (c2036g24 ++ c2036g25)))))
theorem paid2036 : PrimeHeightJob row job step2036 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2036g0OK (PhysicalCap.append c2036g1OK c2036g2OK)) (PhysicalCap.append c2036g3OK (PhysicalCap.append c2036g4OK c2036g5OK))) (PhysicalCap.append (PhysicalCap.append c2036g6OK (PhysicalCap.append c2036g7OK c2036g8OK)) (PhysicalCap.append (PhysicalCap.append c2036g9OK c2036g10OK) (PhysicalCap.append c2036g11OK c2036g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2036g13OK (PhysicalCap.append c2036g14OK c2036g15OK)) (PhysicalCap.append c2036g16OK (PhysicalCap.append c2036g17OK c2036g18OK))) (PhysicalCap.append (PhysicalCap.append c2036g19OK (PhysicalCap.append c2036g20OK c2036g21OK)) (PhysicalCap.append (PhysicalCap.append c2036g22OK c2036g23OK) (PhysicalCap.append c2036g24OK c2036g25OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1255440632747000000 227885000000 752344566000000
private def c2038g0Quotes : List (ℕ×ℕ) := [(104,11761),(63,11782),(33,11797),(47,11809),(63,11822),(13,11831),(24,11835),(68,11843),(32,11857),(1,11866),(6,11867),(48,11870),(28,11884),(25,11889),(2,11898),(0,11900)]
private def c2038g0 := absTableU 2 45724 c2038g0Quotes
private theorem c2038g0OK : p281.wheel.CapTable c2038g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45724 c2038g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g1Quotes : List (ℕ×ℕ) := [(10,11908),(8,11912),(54,11916),(8,11925),(2,11929),(1,11931),(0,11932),(13,11933),(45,11935),(1,11949),(15,11950),(14,11953),(16,11956),(5,11962),(35,11965),(0,11970)]
private def c2038g1 := absTableU 2 46336 c2038g1Quotes
private theorem c2038g1OK : p281.wheel.CapTable c2038g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46336 c2038g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g2Quotes : List (ℕ×ℕ) := [(7,11973),(16,11974),(1,11979),(10,11980),(11,11982),(36,11984),(1,11990),(8,11991),(11,11994),(23,11997),(8,12005),(1,12009),(21,12010),(0,12014),(16,12015),(0,12019)]
private def c2038g2 := absTableU 2 46588 c2038g2Quotes
private theorem c2038g2OK : p281.wheel.CapTable c2038g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46588 c2038g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g3Quotes : List (ℕ×ℕ) := [(5,12020),(30,12021),(3,12024),(8,12025),(21,12028),(14,12031),(23,12034),(1,12038),(0,12039),(8,12040),(2,12042),(16,12044),(24,12046),(7,12054),(27,12057),(0,12064)]
private def c2038g3 := absTableU 2 46774 c2038g3Quotes
private theorem c2038g3OK : p281.wheel.CapTable c2038g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46774 c2038g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g4Quotes : List (ℕ×ℕ) := [(2,12066),(7,12068),(6,12072),(1,12074),(26,12075),(2,12079),(16,12080),(21,12082),(4,12085),(10,12088),(4,12090),(3,12092),(7,12093),(2,12098),(3,12099),(0,12100)]
private def c2038g4 := absTableU 2 46981 c2038g4Quotes
private theorem c2038g4OK : p281.wheel.CapTable c2038g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46981 c2038g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g5Quotes : List (ℕ×ℕ) := [(8,12105),(0,12106),(4,12107),(9,12110),(21,12112),(7,12115),(1,12117),(8,12118),(7,12120),(7,12122),(31,12123),(2,12129),(9,12131),(1,12132),(23,12133),(0,12141)]
private def c2038g5 := absTableU 2 47136 c2038g5Quotes
private theorem c2038g5OK : p281.wheel.CapTable c2038g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47136 c2038g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g6Quotes : List (ℕ×ℕ) := [(1,12143),(3,12144),(33,12145),(4,12148),(3,12150),(11,12151),(6,12152),(6,12156),(2,12158),(14,12160),(6,12161),(16,12165),(7,12168),(1,12169),(5,12170),(0,12172)]
private def c2038g6 := absTableU 2 47295 c2038g6Quotes
private theorem c2038g6OK : p281.wheel.CapTable c2038g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47295 c2038g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g7Quotes : List (ℕ×ℕ) := [(3,12181),(6,12182),(22,12185),(1,12186),(15,12187),(13,12190),(6,12192),(1,12195),(17,12197),(5,12202),(0,12204),(15,12205),(4,12211),(16,12212),(5,12213),(0,12216)]
private def c2038g7 := absTableU 2 47457 c2038g7Quotes
private theorem c2038g7OK : p281.wheel.CapTable c2038g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47457 c2038g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g8Quotes : List (ℕ×ℕ) := [(22,12218),(9,12220),(2,12223),(11,12225),(0,12227),(17,12228),(5,12234),(14,12235),(9,12238),(1,12239),(7,12240),(1,12241),(33,12242),(6,12247),(4,12251),(0,12252)]
private def c2038g8 := absTableU 2 47607 c2038g8Quotes
private theorem c2038g8OK : p281.wheel.CapTable c2038g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47607 c2038g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g9Quotes : List (ℕ×ℕ) := [(14,12253),(5,12256),(5,12258),(10,12259),(9,12260),(11,12262),(10,12264),(8,12266),(0,12268),(10,12269),(11,12273),(28,12274),(2,12282),(2,12283),(0,12284),(0,12285)]
private def c2038g9 := absTableU 2 47764 c2038g9Quotes
private theorem c2038g9OK : p281.wheel.CapTable c2038g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47764 c2038g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g10Quotes : List (ℕ×ℕ) := [(17,12288),(0,12292),(7,12293),(25,12294),(2,12295),(12,12297),(3,12300),(2,12301),(1,12303),(0,12305),(3,12306),(3,12307),(7,12308),(4,12311),(5,12313),(0,12315)]
private def c2038g10 := absTableU 2 47910 c2038g10Quotes
private theorem c2038g10OK : p281.wheel.CapTable c2038g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47910 c2038g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g11Quotes : List (ℕ×ℕ) := [(21,12318),(9,12322),(2,12323),(3,12324),(18,12325),(4,12331),(23,12333),(15,12336),(1,12340),(19,12341),(32,12347),(4,12350),(4,12352),(11,12353),(2,12357),(0,12358)]
private def c2038g11 := absTableU 2 48033 c2038g11Quotes
private theorem c2038g11OK : p281.wheel.CapTable c2038g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48033 c2038g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g12Quotes : List (ℕ×ℕ) := [(16,12360),(3,12361),(10,12362),(0,12364),(11,12365),(2,12366),(43,12368),(2,12378),(0,12379),(2,12380),(5,12381),(12,12383),(10,12387),(7,12393),(22,12397),(0,12401)]
private def c2038g12 := absTableU 2 48220 c2038g12Quotes
private theorem c2038g12OK : p281.wheel.CapTable c2038g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48220 c2038g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g13Quotes : List (ℕ×ℕ) := [(2,12403),(14,12405),(14,12407),(0,12412),(17,12413),(7,12416),(0,12419),(19,12420),(16,12422),(4,12425),(29,12426),(5,12427),(7,12430),(5,12434),(2,12437),(0,12438)]
private def c2038g13 := absTableU 2 48387 c2038g13Quotes
private theorem c2038g13OK : p281.wheel.CapTable c2038g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48387 c2038g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g14Quotes : List (ℕ×ℕ) := [(2,12441),(11,12442),(5,12448),(9,12449),(24,12450),(2,12455),(29,12456),(8,12463),(10,12465),(13,12469),(7,12475),(14,12476),(7,12479),(18,12482),(15,12485),(0,12489)]
private def c2038g14 := absTableU 2 48552 c2038g14Quotes
private theorem c2038g14OK : p281.wheel.CapTable c2038g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48552 c2038g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g15Quotes : List (ℕ×ℕ) := [(14,12491),(21,12494),(6,12497),(2,12498),(2,12499),(2,12501),(29,12502),(16,12508),(3,12511),(2,12513),(0,12514),(7,12515),(5,12517),(12,12518),(35,12522),(0,12534)]
private def c2038g15 := absTableU 2 48748 c2038g15Quotes
private theorem c2038g15OK : p281.wheel.CapTable c2038g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48748 c2038g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g16Quotes : List (ℕ×ℕ) := [(0,12535),(1,12536),(6,12539),(2,12541),(62,12543),(8,12550),(8,12552),(14,12553),(6,12555),(20,12557),(2,12562),(2,12564),(7,12566),(8,12567),(11,12570),(0,12573)]
private def c2038g16 := absTableU 2 48923 c2038g16Quotes
private theorem c2038g16OK : p281.wheel.CapTable c2038g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 48923 c2038g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g17Quotes : List (ℕ×ℕ) := [(3,12576),(28,12577),(20,12583),(4,12584),(18,12586),(26,12592),(8,12595),(5,12599),(14,12601),(64,12603),(1,12616),(18,12617),(5,12619),(4,12620),(31,12623),(0,12631)]
private def c2038g17 := absTableU 2 49111 c2038g17Quotes
private theorem c2038g17OK : p281.wheel.CapTable c2038g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49111 c2038g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g18Quotes : List (ℕ×ℕ) := [(9,12632),(1,12635),(15,12636),(13,12639),(12,12644),(22,12647),(41,12650),(21,12661),(4,12668),(45,12670),(2,12677),(28,12679),(5,12682),(44,12687),(41,12695),(0,12704)]
private def c2038g18 := absTableU 2 49380 c2038g18Quotes
private theorem c2038g18OK : p281.wheel.CapTable c2038g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49380 c2038g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g19Quotes : List (ℕ×ℕ) := [(9,12706),(36,12713),(1,12717),(23,12718),(63,12727),(20,12745),(9,12749),(16,12752),(2,12755),(11,12757),(31,12759),(4,12765),(48,12766),(6,12776),(78,12779),(0,12792)]
private def c2038g19 := absTableU 2 49703 c2038g19Quotes
private theorem c2038g19OK : p281.wheel.CapTable c2038g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 49703 c2038g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g20Quotes : List (ℕ×ℕ) := [(4,12796),(20,12798),(39,12804),(10,12813),(25,12815),(22,12822),(4,12828),(14,12830),(11,12835),(83,12837),(29,12853),(30,12863),(99,12867),(10,12895),(10,12896),(0,12898)]
private def c2038g20 := absTableU 2 50095 c2038g20Quotes
private theorem c2038g20OK : p281.wheel.CapTable c2038g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50095 c2038g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g21Quotes : List (ℕ×ℕ) := [(12,12900),(60,12905),(52,12915),(153,12927),(34,12970),(1,12980),(7,12981),(82,12984),(203,13002),(20,13045),(41,13049),(8,13057),(55,13061),(224,13072),(49,13128),(0,13142)]
private def c2038g21 := absTableU 2 50532 c2038g21Quotes
private theorem c2038g21OK : p281.wheel.CapTable c2038g21 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 50532 c2038g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2038g22Quotes : List (ℕ×ℕ) := [(0,13185)]
private def c2038g22 := absTableU 2 51714 c2038g22Quotes
private theorem c2038g22OK : p281.wheel.CapTable c2038g22 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 51714 c2038g22Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2038 := ((((c2038g0 ++ c2038g1) ++ (c2038g2 ++ (c2038g3 ++ c2038g4))) ++ ((c2038g5 ++ (c2038g6 ++ c2038g7)) ++ (c2038g8 ++ (c2038g9 ++ c2038g10)))) ++ (((c2038g11 ++ (c2038g12 ++ c2038g13)) ++ (c2038g14 ++ (c2038g15 ++ c2038g16))) ++ ((c2038g17 ++ (c2038g18 ++ c2038g19)) ++ (c2038g20 ++ (c2038g21 ++ c2038g22)))))
theorem paid2038 : PrimeHeightJob row job step2038 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2038g0OK c2038g1OK) (PhysicalCap.append c2038g2OK (PhysicalCap.append c2038g3OK c2038g4OK))) (PhysicalCap.append (PhysicalCap.append c2038g5OK (PhysicalCap.append c2038g6OK c2038g7OK)) (PhysicalCap.append c2038g8OK (PhysicalCap.append c2038g9OK c2038g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2038g11OK (PhysicalCap.append c2038g12OK c2038g13OK)) (PhysicalCap.append c2038g14OK (PhysicalCap.append c2038g15OK c2038g16OK))) (PhysicalCap.append (PhysicalCap.append c2038g17OK (PhysicalCap.append c2038g18OK c2038g19OK)) (PhysicalCap.append c2038g20OK (PhysicalCap.append c2038g21OK c2038g22OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1252702284897000000 227371000000 751778969000000
private def c2040g0Quotes : List (ℕ×ℕ) := [(96,10990),(32,11015),(59,11022),(8,11040),(42,11044),(41,11054),(5,11063),(24,11064),(64,11071),(4,11085),(11,11086),(60,11090),(43,11105),(0,11110),(17,11111),(0,11118)]
private def c2040g0 := absTableU 2 42518 c2040g0Quotes
private theorem c2040g0OK : p281.wheel.CapTable c2040g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42518 c2040g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g1Quotes : List (ℕ×ℕ) := [(39,11124),(4,11137),(5,11139),(53,11142),(5,11149),(20,11150),(39,11156),(22,11163),(13,11168),(7,11171),(13,11176),(6,11180),(13,11183),(51,11187),(13,11196),(0,11201)]
private def c2040g1 := absTableU 2 43071 c2040g1Quotes
private theorem c2040g1OK : p281.wheel.CapTable c2040g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43071 c2040g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g2Quotes : List (ℕ×ℕ) := [(0,11205),(31,11206),(30,11215),(13,11221),(17,11224),(11,11231),(5,11235),(34,11239),(9,11246),(14,11248),(9,11250),(29,11254),(16,11264),(29,11268),(12,11269),(0,11274)]
private def c2040g2 := absTableU 2 43422 c2040g2Quotes
private theorem c2040g2OK : p281.wheel.CapTable c2040g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43422 c2040g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g3Quotes : List (ℕ×ℕ) := [(1,11278),(1,11279),(29,11280),(11,11285),(4,11290),(12,11292),(12,11297),(21,11300),(14,11303),(23,11307),(28,11309),(12,11313),(1,11317),(1,11318),(22,11319),(0,11326)]
private def c2040g3 := absTableU 2 43716 c2040g3Quotes
private theorem c2040g3OK : p281.wheel.CapTable c2040g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43716 c2040g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g4Quotes : List (ℕ×ℕ) := [(24,11331),(5,11335),(12,11339),(0,11344),(3,11345),(1,11346),(14,11347),(4,11350),(12,11353),(17,11355),(2,11358),(22,11360),(4,11366),(12,11368),(14,11370),(0,11372)]
private def c2040g4 := absTableU 2 43932 c2040g4Quotes
private theorem c2040g4OK : p281.wheel.CapTable c2040g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43932 c2040g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g5Quotes : List (ℕ×ℕ) := [(4,11375),(2,11377),(2,11378),(4,11379),(6,11380),(16,11383),(3,11386),(10,11387),(48,11390),(4,11399),(6,11401),(1,11403),(28,11404),(3,11411),(5,11412),(0,11414)]
private def c2040g5 := absTableU 2 44105 c2040g5Quotes
private theorem c2040g5OK : p281.wheel.CapTable c2040g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44105 c2040g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g6Quotes : List (ℕ×ℕ) := [(21,11415),(7,11418),(2,11422),(2,11423),(14,11424),(10,11425),(0,11428),(1,11430),(5,11431),(11,11433),(6,11437),(1,11440),(3,11441),(19,11443),(0,11444),(0,11445)]
private def c2040g6 := absTableU 2 44263 c2040g6Quotes
private theorem c2040g6OK : p281.wheel.CapTable c2040g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44263 c2040g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g7Quotes : List (ℕ×ℕ) := [(2,11446),(12,11448),(8,11451),(15,11452),(1,11457),(1,11458),(7,11459),(4,11462),(7,11463),(5,11464),(0,11465),(5,11466),(13,11467),(14,11469),(20,11473),(0,11475)]
private def c2040g7 := absTableU 2 44385 c2040g7Quotes
private theorem c2040g7OK : p281.wheel.CapTable c2040g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44385 c2040g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g8Quotes : List (ℕ×ℕ) := [(2,11476),(1,11477),(5,11478),(8,11480),(17,11483),(1,11486),(3,11487),(10,11489),(4,11491),(6,11493),(7,11496),(27,11500),(27,11503),(2,11507),(10,11508),(0,11512)]
private def c2040g8 := absTableU 2 44525 c2040g8Quotes
private theorem c2040g8OK : p281.wheel.CapTable c2040g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44525 c2040g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g9Quotes : List (ℕ×ℕ) := [(0,11515),(15,11516),(3,11519),(0,11520),(8,11521),(2,11523),(9,11524),(4,11527),(2,11528),(28,11529),(4,11532),(0,11533),(0,11534),(5,11535),(29,11538),(0,11544)]
private def c2040g9 := absTableU 2 44674 c2040g9Quotes
private theorem c2040g9OK : p281.wheel.CapTable c2040g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44674 c2040g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g10Quotes : List (ℕ×ℕ) := [(7,11549),(6,11551),(10,11552),(3,11553),(2,11554),(8,11556),(1,11558),(18,11559),(4,11566),(17,11568),(7,11572),(33,11575),(8,11580),(5,11585),(17,11586),(0,11590)]
private def c2040g10 := absTableU 2 44839 c2040g10Quotes
private theorem c2040g10OK : p281.wheel.CapTable c2040g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44839 c2040g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g11Quotes : List (ℕ×ℕ) := [(9,11591),(2,11592),(8,11593),(44,11595),(7,11604),(11,11605),(8,11609),(5,11612),(2,11615),(3,11616),(17,11618),(1,11621),(3,11622),(17,11623),(26,11625),(0,11631)]
private def c2040g11 := absTableU 2 45003 c2040g11Quotes
private theorem c2040g11OK : p281.wheel.CapTable c2040g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45003 c2040g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g12Quotes : List (ℕ×ℕ) := [(5,11635),(18,11638),(27,11643),(4,11653),(6,11655),(35,11656),(8,11663),(41,11664),(6,11669),(7,11673),(15,11674),(1,11677),(6,11678),(28,11681),(2,11686),(0,11687)]
private def c2040g12 := absTableU 2 45193 c2040g12Quotes
private theorem c2040g12OK : p281.wheel.CapTable c2040g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45193 c2040g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g13Quotes : List (ℕ×ℕ) := [(14,11693),(1,11698),(11,11699),(5,11703),(2,11704),(5,11705),(9,11708),(37,11711),(3,11719),(32,11720),(1,11728),(18,11729),(1,11731),(11,11732),(21,11737),(0,11742)]
private def c2040g13 := absTableU 2 45454 c2040g13Quotes
private theorem c2040g13OK : p281.wheel.CapTable c2040g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45454 c2040g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g14Quotes : List (ℕ×ℕ) := [(30,11745),(6,11749),(13,11752),(5,11754),(10,11756),(20,11759),(23,11765),(3,11771),(47,11772),(43,11780),(1,11787),(17,11788),(14,11793),(1,11797),(5,11798),(0,11800)]
private def c2040g14 := absTableU 2 45648 c2040g14Quotes
private theorem c2040g14OK : p281.wheel.CapTable c2040g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45648 c2040g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g15Quotes : List (ℕ×ℕ) := [(2,11809),(0,11810),(14,11811),(1,11816),(14,11817),(51,11819),(31,11829),(2,11833),(32,11834),(38,11845),(8,11853),(15,11855),(34,11857),(6,11867),(14,11870),(0,11873)]
private def c2040g15 := absTableU 2 45927 c2040g15Quotes
private theorem c2040g15OK : p281.wheel.CapTable c2040g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 45927 c2040g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g16Quotes : List (ℕ×ℕ) := [(0,11879),(3,11880),(16,11881),(48,11885),(4,11896),(29,11900),(58,11906),(9,11921),(19,11923),(2,11927),(7,11928),(61,11933),(2,11950),(12,11951),(16,11953),(0,11957)]
private def c2040g16 := absTableU 2 46220 c2040g16Quotes
private theorem c2040g16OK : p281.wheel.CapTable c2040g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46220 c2040g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g17Quotes : List (ℕ×ℕ) := [(39,11961),(15,11968),(11,11973),(25,11976),(39,11982),(5,11987),(24,11989),(15,11996),(14,12003),(24,12007),(19,12013),(37,12019),(19,12024),(83,12030),(22,12045),(0,12051)]
private def c2040g17 := absTableU 2 46532 c2040g17Quotes
private theorem c2040g17OK : p281.wheel.CapTable c2040g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46532 c2040g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g18Quotes : List (ℕ×ℕ) := [(5,12060),(3,12061),(4,12063),(46,12066),(154,12079),(10,12115),(15,12119),(10,12122),(4,12124),(44,12125),(11,12135),(143,12140),(71,12171),(23,12188),(8,12192),(0,12197)]
private def c2040g18 := absTableU 2 46966 c2040g18Quotes
private theorem c2040g18OK : p281.wheel.CapTable c2040g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 46966 c2040g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2040g19Quotes : List (ℕ×ℕ) := [(64,12234),(92,12245),(141,12265),(71,12298),(0,12321)]
private def c2040g19 := absTableU 2 47674 c2040g19Quotes
private theorem c2040g19OK : p281.wheel.CapTable c2040g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 47674 c2040g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2040 := ((((c2040g0 ++ c2040g1) ++ (c2040g2 ++ (c2040g3 ++ c2040g4))) ++ ((c2040g5 ++ c2040g6) ++ (c2040g7 ++ (c2040g8 ++ c2040g9)))) ++ (((c2040g10 ++ c2040g11) ++ (c2040g12 ++ (c2040g13 ++ c2040g14))) ++ ((c2040g15 ++ c2040g16) ++ (c2040g17 ++ (c2040g18 ++ c2040g19)))))
theorem paid2040 : PrimeHeightJob row job step2040 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2040g0OK c2040g1OK) (PhysicalCap.append c2040g2OK (PhysicalCap.append c2040g3OK c2040g4OK))) (PhysicalCap.append (PhysicalCap.append c2040g5OK c2040g6OK) (PhysicalCap.append c2040g7OK (PhysicalCap.append c2040g8OK c2040g9OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2040g10OK c2040g11OK) (PhysicalCap.append c2040g12OK (PhysicalCap.append c2040g13OK c2040g14OK))) (PhysicalCap.append (PhysicalCap.append c2040g15OK c2040g16OK) (PhysicalCap.append c2040g17OK (PhysicalCap.append c2040g18OK c2040g19OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1248993011633000000 226859000000 751214222000000
private def c2042g0Quotes : List (ℕ×ℕ) := [(62,10262),(77,10279),(10,10291),(68,10295),(11,10313),(11,10318),(42,10321),(14,10333),(4,10337),(50,10339),(10,10350),(1,10351),(22,10352),(21,10359),(31,10363),(0,10370)]
private def c2042g0 := absTableU 2 39493 c2042g0Quotes
private theorem c2042g0OK : p281.wheel.CapTable c2042g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39493 c2042g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g1Quotes : List (ℕ×ℕ) := [(26,10372),(7,10378),(6,10380),(42,10382),(10,10390),(1,10393),(2,10394),(60,10395),(6,10407),(8,10410),(9,10413),(18,10414),(25,10418),(14,10424),(44,10428),(0,10436)]
private def c2042g1 := absTableU 2 39945 c2042g1Quotes
private theorem c2042g1OK : p281.wheel.CapTable c2042g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39945 c2042g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g2Quotes : List (ℕ×ℕ) := [(10,10437),(2,10439),(20,10442),(4,10447),(45,10449),(9,10458),(13,10462),(8,10464),(9,10467),(8,10470),(14,10472),(4,10476),(1,10478),(17,10479),(14,10483),(0,10486)]
private def c2042g2 := absTableU 2 40240 c2042g2Quotes
private theorem c2042g2OK : p281.wheel.CapTable c2042g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40240 c2042g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g3Quotes : List (ℕ×ℕ) := [(11,10492),(24,10496),(7,10497),(4,10498),(6,10500),(2,10502),(47,10504),(1,10512),(5,10513),(9,10514),(3,10518),(3,10520),(25,10522),(6,10526),(0,10529),(0,10530)]
private def c2042g3 := absTableU 2 40453 c2042g3Quotes
private theorem c2042g3OK : p281.wheel.CapTable c2042g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40453 c2042g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g4Quotes : List (ℕ×ℕ) := [(12,10534),(14,10537),(4,10541),(6,10542),(28,10545),(3,10553),(7,10554),(3,10556),(1,10557),(3,10558),(2,10560),(13,10561),(21,10564),(8,10566),(7,10571),(0,10573)]
private def c2042g4 := absTableU 2 40638 c2042g4Quotes
private theorem c2042g4OK : p281.wheel.CapTable c2042g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40638 c2042g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g5Quotes : List (ℕ×ℕ) := [(52,10574),(5,10583),(2,10584),(1,10586),(3,10587),(7,10588),(2,10591),(2,10592),(32,10593),(11,10599),(17,10602),(3,10606),(1,10607),(5,10610),(22,10611),(0,10615)]
private def c2042g5 := absTableU 2 40787 c2042g5Quotes
private theorem c2042g5OK : p281.wheel.CapTable c2042g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40787 c2042g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g6Quotes : List (ℕ×ℕ) := [(4,10616),(5,10618),(1,10620),(9,10621),(5,10623),(10,10626),(2,10629),(6,10630),(25,10632),(16,10634),(9,10638),(5,10640),(6,10643),(7,10646),(8,10648),(0,10651)]
private def c2042g6 := absTableU 2 40970 c2042g6Quotes
private theorem c2042g6OK : p281.wheel.CapTable c2042g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40970 c2042g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g7Quotes : List (ℕ×ℕ) := [(7,10652),(7,10654),(1,10656),(4,10658),(0,10660),(6,10661),(2,10662),(3,10663),(20,10664),(0,10667),(1,10668),(29,10669),(4,10674),(7,10675),(7,10677),(0,10680)]
private def c2042g7 := absTableU 2 41104 c2042g7Quotes
private theorem c2042g7OK : p281.wheel.CapTable c2042g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41104 c2042g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g8Quotes : List (ℕ×ℕ) := [(1,10681),(5,10683),(17,10685),(0,10687),(1,10688),(21,10689),(2,10693),(4,10694),(2,10695),(9,10697),(19,10700),(33,10704),(1,10710),(2,10711),(0,10712),(0,10713)]
private def c2042g8 := absTableU 2 41224 c2042g8Quotes
private theorem c2042g8OK : p281.wheel.CapTable c2042g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41224 c2042g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g9Quotes : List (ℕ×ℕ) := [(12,10717),(2,10719),(2,10720),(0,10721),(12,10722),(9,10724),(2,10726),(1,10727),(13,10728),(7,10731),(4,10733),(6,10734),(4,10735),(15,10737),(8,10741),(0,10743)]
private def c2042g9 := absTableU 2 41373 c2042g9Quotes
private theorem c2042g9OK : p281.wheel.CapTable c2042g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41373 c2042g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g10Quotes : List (ℕ×ℕ) := [(4,10744),(12,10747),(1,10748),(1,10749),(11,10751),(1,10755),(1,10756),(28,10757),(8,10762),(0,10764),(14,10765),(0,10769),(2,10770),(3,10771),(4,10773),(0,10774)]
private def c2042g10 := absTableU 2 41488 c2042g10Quotes
private theorem c2042g10OK : p281.wheel.CapTable c2042g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41488 c2042g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g11Quotes : List (ℕ×ℕ) := [(24,10775),(12,10778),(3,10780),(5,10782),(1,10783),(0,10785),(28,10787),(0,10793),(2,10795),(3,10796),(21,10797),(0,10802),(1,10803),(1,10804),(19,10805),(0,10807)]
private def c2042g11 := absTableU 2 41605 c2042g11Quotes
private theorem c2042g11OK : p281.wheel.CapTable c2042g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41605 c2042g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g12Quotes : List (ℕ×ℕ) := [(3,10809),(4,10810),(30,10811),(1,10820),(2,10821),(1,10822),(5,10823),(53,10826),(7,10829),(5,10833),(5,10834),(6,10835),(1,10839),(2,10840),(6,10841),(0,10843)]
private def c2042g12 := absTableU 2 41753 c2042g12Quotes
private theorem c2042g12OK : p281.wheel.CapTable c2042g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41753 c2042g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g13Quotes : List (ℕ×ℕ) := [(5,10846),(9,10850),(6,10851),(38,10855),(2,10861),(3,10862),(2,10864),(16,10866),(12,10871),(20,10876),(7,10878),(2,10880),(0,10882),(10,10883),(2,10885),(0,10886)]
private def c2042g13 := absTableU 2 41914 c2042g13Quotes
private theorem c2042g13OK : p281.wheel.CapTable c2042g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41914 c2042g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g14Quotes : List (ℕ×ℕ) := [(1,10888),(6,10889),(1,10890),(14,10891),(38,10895),(6,10906),(4,10907),(0,10910),(15,10911),(10,10913),(3,10916),(5,10918),(26,10919),(1,10924),(10,10925),(0,10926)]
private def c2042g14 := absTableU 2 42076 c2042g14Quotes
private theorem c2042g14OK : p281.wheel.CapTable c2042g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42076 c2042g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g15Quotes : List (ℕ×ℕ) := [(20,10927),(30,10932),(3,10938),(0,10940),(29,10941),(1,10945),(3,10946),(10,10947),(6,10950),(0,10951),(4,10953),(8,10956),(0,10959),(44,10960),(6,10969),(0,10970)]
private def c2042g15 := absTableU 2 42234 c2042g15Quotes
private theorem c2042g15OK : p281.wheel.CapTable c2042g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42234 c2042g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g16Quotes : List (ℕ×ℕ) := [(33,10972),(1,10975),(3,10976),(8,10978),(49,10980),(3,10991),(7,10995),(3,10996),(2,10998),(7,10999),(2,11002),(9,11003),(10,11005),(13,11007),(19,11009),(0,11014)]
private def c2042g16 := absTableU 2 42426 c2042g16Quotes
private theorem c2042g16OK : p281.wheel.CapTable c2042g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42426 c2042g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g17Quotes : List (ℕ×ℕ) := [(11,11019),(23,11020),(5,11028),(14,11031),(15,11035),(21,11039),(19,11046),(11,11049),(16,11054),(14,11058),(7,11061),(7,11062),(1,11064),(35,11065),(35,11073),(0,11080)]
private def c2042g17 := absTableU 2 42633 c2042g17Quotes
private theorem c2042g17OK : p281.wheel.CapTable c2042g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42633 c2042g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g18Quotes : List (ℕ×ℕ) := [(4,11085),(20,11086),(8,11093),(56,11095),(29,11107),(4,11110),(13,11113),(26,11118),(8,11123),(37,11126),(8,11138),(53,11142),(15,11149),(19,11153),(35,11160),(0,11165)]
private def c2042g18 := absTableU 2 42898 c2042g18Quotes
private theorem c2042g18OK : p281.wheel.CapTable c2042g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 42898 c2042g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g19Quotes : List (ℕ×ℕ) := [(6,11166),(83,11167),(2,11192),(26,11193),(44,11197),(5,11206),(13,11208),(7,11212),(11,11213),(36,11218),(20,11224),(78,11233),(35,11252),(13,11264),(33,11266),(0,11270)]
private def c2042g19 := absTableU 2 43257 c2042g19Quotes
private theorem c2042g19OK : p281.wheel.CapTable c2042g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43257 c2042g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g20Quotes : List (ℕ×ℕ) := [(37,11279),(122,11288),(18,11312),(16,11318),(7,11325),(4,11326),(5,11330),(170,11332),(24,11375),(14,11384),(13,11386),(174,11389),(6,11433),(13,11436),(224,11441),(0,11491)]
private def c2042g20 := absTableU 2 43718 c2042g20Quotes
private theorem c2042g20OK : p281.wheel.CapTable c2042g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 43718 c2042g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2042g21Quotes : List (ℕ×ℕ) := [(0,11505)]
private def c2042g21 := absTableU 2 44638 c2042g21Quotes
private theorem c2042g21OK : p281.wheel.CapTable c2042g21 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 44638 c2042g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2042 := ((((c2042g0 ++ c2042g1) ++ (c2042g2 ++ (c2042g3 ++ c2042g4))) ++ ((c2042g5 ++ (c2042g6 ++ c2042g7)) ++ (c2042g8 ++ (c2042g9 ++ c2042g10)))) ++ (((c2042g11 ++ c2042g12) ++ (c2042g13 ++ (c2042g14 ++ c2042g15))) ++ ((c2042g16 ++ (c2042g17 ++ c2042g18)) ++ (c2042g19 ++ (c2042g20 ++ c2042g21)))))
theorem paid2042 : PrimeHeightJob row job step2042 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2042g0OK c2042g1OK) (PhysicalCap.append c2042g2OK (PhysicalCap.append c2042g3OK c2042g4OK))) (PhysicalCap.append (PhysicalCap.append c2042g5OK (PhysicalCap.append c2042g6OK c2042g7OK)) (PhysicalCap.append c2042g8OK (PhysicalCap.append c2042g9OK c2042g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2042g11OK c2042g12OK) (PhysicalCap.append c2042g13OK (PhysicalCap.append c2042g14OK c2042g15OK))) (PhysicalCap.append (PhysicalCap.append c2042g16OK (PhysicalCap.append c2042g17OK c2042g18OK)) (PhysicalCap.append c2042g19OK (PhysicalCap.append c2042g20OK c2042g21OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1246109156492000000 226348000000 750650323000000
private def c2044g0Quotes : List (ℕ×ℕ) := [(68,9588),(43,9603),(23,9615),(35,9620),(39,9629),(7,9639),(9,9643),(36,9646),(29,9655),(3,9659),(42,9661),(5,9668),(19,9669),(1,9679),(30,9681),(0,9687)]
private def c2044g0 := absTableU 2 36700 c2044g0Quotes
private theorem c2044g0OK : p281.wheel.CapTable c2044g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36700 c2044g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g1Quotes : List (ℕ×ℕ) := [(33,9688),(4,9697),(5,9698),(4,9700),(28,9701),(22,9706),(9,9711),(22,9715),(33,9718),(7,9725),(4,9726),(21,9727),(42,9733),(5,9744),(26,9745),(0,9748)]
private def c2044g1 := absTableU 2 37116 c2044g1Quotes
private theorem c2044g1OK : p281.wheel.CapTable c2044g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37116 c2044g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g2Quotes : List (ℕ×ℕ) := [(4,9753),(2,9754),(2,9756),(23,9757),(40,9763),(1,9774),(32,9775),(16,9781),(2,9785),(16,9786),(2,9793),(12,9794),(4,9799),(37,9800),(7,9808),(0,9811)]
private def c2044g2 := absTableU 2 37417 c2044g2Quotes
private theorem c2044g2OK : p281.wheel.CapTable c2044g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37417 c2044g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g3Quotes : List (ℕ×ℕ) := [(12,9813),(6,9815),(12,9816),(9,9819),(19,9822),(12,9829),(13,9831),(34,9833),(0,9836),(14,9837),(9,9842),(9,9845),(4,9848),(8,9851),(12,9855),(0,9857)]
private def c2044g3 := absTableU 2 37635 c2044g3Quotes
private theorem c2044g3OK : p281.wheel.CapTable c2044g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37635 c2044g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g4Quotes : List (ℕ×ℕ) := [(44,9858),(1,9864),(14,9865),(2,9868),(7,9870),(2,9874),(11,9875),(10,9879),(3,9881),(1,9882),(20,9883),(2,9886),(19,9888),(0,9894),(9,9895),(0,9900)]
private def c2044g4 := absTableU 2 37825 c2044g4Quotes
private theorem c2044g4OK : p281.wheel.CapTable c2044g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37825 c2044g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g5Quotes : List (ℕ×ℕ) := [(3,9905),(10,9906),(2,9908),(5,9909),(0,9911),(2,9912),(4,9914),(3,9916),(22,9917),(6,9921),(13,9923),(21,9925),(4,9929),(14,9932),(5,9936),(0,9937)]
private def c2044g5 := absTableU 2 38016 c2044g5Quotes
private theorem c2044g5OK : p281.wheel.CapTable c2044g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38016 c2044g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g6Quotes : List (ℕ×ℕ) := [(1,9939),(16,9940),(5,9941),(26,9945),(0,9949),(1,9950),(4,9951),(2,9952),(19,9953),(4,9958),(2,9960),(10,9961),(11,9963),(17,9966),(21,9969),(0,9973)]
private def c2044g6 := absTableU 2 38153 c2044g6Quotes
private theorem c2044g6OK : p281.wheel.CapTable c2044g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38153 c2044g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g7Quotes : List (ℕ×ℕ) := [(6,9976),(2,9977),(4,9978),(3,9979),(0,9981),(24,9982),(2,9987),(4,9989),(5,9990),(11,9992),(2,9996),(2,9998),(14,9999),(2,10003),(9,10004),(0,10006)]
private def c2044g7 := absTableU 2 38311 c2044g7Quotes
private theorem c2044g7OK : p281.wheel.CapTable c2044g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38311 c2044g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g8Quotes : List (ℕ×ℕ) := [(1,10007),(8,10008),(0,10011),(4,10012),(9,10014),(3,10015),(1,10016),(9,10017),(3,10020),(2,10022),(5,10023),(5,10025),(5,10026),(0,10028),(7,10029),(0,10030)]
private def c2044g8 := absTableU 2 38434 c2044g8Quotes
private theorem c2044g8OK : p281.wheel.CapTable c2044g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38434 c2044g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g9Quotes : List (ℕ×ℕ) := [(0,10031),(13,10032),(7,10034),(11,10035),(0,10038),(7,10040),(6,10041),(1,10043),(11,10044),(3,10045),(7,10046),(2,10047),(3,10049),(4,10050),(0,10052),(0,10053)]
private def c2044g9 := absTableU 2 38515 c2044g9Quotes
private theorem c2044g9OK : p281.wheel.CapTable c2044g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38515 c2044g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g10Quotes : List (ℕ×ℕ) := [(5,10056),(2,10058),(1,10059),(14,10060),(6,10064),(1,10066),(2,10067),(11,10068),(2,10073),(20,10075),(12,10077),(4,10081),(9,10083),(8,10084),(13,10086),(0,10088)]
private def c2044g10 := absTableU 2 38644 c2044g10Quotes
private theorem c2044g10OK : p281.wheel.CapTable c2044g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38644 c2044g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g11Quotes : List (ℕ×ℕ) := [(4,10090),(8,10092),(19,10093),(6,10094),(3,10095),(1,10097),(6,10098),(5,10100),(19,10104),(1,10105),(7,10106),(14,10107),(23,10108),(1,10117),(6,10118),(0,10119)]
private def c2044g11 := absTableU 2 38776 c2044g11Quotes
private theorem c2044g11OK : p281.wheel.CapTable c2044g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38776 c2044g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g12Quotes : List (ℕ×ℕ) := [(25,10120),(2,10129),(23,10130),(12,10133),(3,10135),(22,10136),(28,10140),(3,10145),(6,10146),(10,10147),(7,10150),(6,10153),(5,10155),(4,10157),(6,10158),(0,10163)]
private def c2044g12 := absTableU 2 38920 c2044g12Quotes
private theorem c2044g12OK : p281.wheel.CapTable c2044g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38920 c2044g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g13Quotes : List (ℕ×ℕ) := [(4,10165),(41,10167),(26,10179),(26,10185),(4,10190),(15,10193),(2,10194),(13,10195),(4,10196),(20,10198),(2,10206),(2,10207),(8,10208),(18,10211),(14,10216),(0,10219)]
private def c2044g13 := absTableU 2 39106 c2044g13Quotes
private theorem c2044g13OK : p281.wheel.CapTable c2044g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39106 c2044g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g14Quotes : List (ℕ×ℕ) := [(38,10220),(11,10227),(4,10230),(22,10233),(5,10235),(1,10237),(35,10238),(9,10247),(1,10249),(3,10250),(21,10252),(1,10260),(19,10261),(3,10265),(23,10268),(0,10275)]
private def c2044g14 := absTableU 2 39327 c2044g14Quotes
private theorem c2044g14OK : p281.wheel.CapTable c2044g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39327 c2044g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g15Quotes : List (ℕ×ℕ) := [(41,10280),(0,10281),(28,10282),(35,10289),(16,10299),(1,10304),(5,10305),(11,10307),(2,10309),(19,10311),(8,10318),(14,10320),(2,10323),(2,10325),(24,10327),(0,10333)]
private def c2044g15 := absTableU 2 39558 c2044g15Quotes
private theorem c2044g15OK : p281.wheel.CapTable c2044g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39558 c2044g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g16Quotes : List (ℕ×ℕ) := [(7,10347),(27,10348),(0,10352),(3,10353),(0,10355),(1,10356),(34,10357),(1,10361),(32,10363),(28,10371),(0,10378),(17,10379),(17,10383),(15,10386),(2,10388),(0,10389)]
private def c2044g16 := absTableU 2 39829 c2044g16Quotes
private theorem c2044g16OK : p281.wheel.CapTable c2044g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 39829 c2044g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g17Quotes : List (ℕ×ℕ) := [(50,10391),(27,10404),(2,10409),(58,10410),(4,10422),(18,10424),(5,10429),(14,10430),(0,10433),(20,10434),(94,10437),(11,10461),(30,10463),(1,10472),(2,10473),(0,10474)]
private def c2044g17 := absTableU 2 40032 c2044g17Quotes
private theorem c2044g17OK : p281.wheel.CapTable c2044g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40032 c2044g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g18Quotes : List (ℕ×ℕ) := [(33,10481),(6,10490),(131,10492),(19,10521),(9,10524),(15,10527),(61,10532),(13,10549),(79,10553),(67,10574),(2,10588),(4,10589),(80,10591),(6,10611),(53,10613),(0,10627)]
private def c2044g18 := absTableU 2 40412 c2044g18Quotes
private theorem c2044g18OK : p281.wheel.CapTable c2044g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 40412 c2044g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2044g19Quotes : List (ℕ×ℕ) := [(8,10648),(124,10651),(112,10684),(129,10709),(0,10740)]
private def c2044g19 := absTableU 2 41094 c2044g19Quotes
private theorem c2044g19OK : p281.wheel.CapTable c2044g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 41094 c2044g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2044 := ((((c2044g0 ++ c2044g1) ++ (c2044g2 ++ (c2044g3 ++ c2044g4))) ++ ((c2044g5 ++ c2044g6) ++ (c2044g7 ++ (c2044g8 ++ c2044g9)))) ++ (((c2044g10 ++ c2044g11) ++ (c2044g12 ++ (c2044g13 ++ c2044g14))) ++ ((c2044g15 ++ c2044g16) ++ (c2044g17 ++ (c2044g18 ++ c2044g19)))))
theorem paid2044 : PrimeHeightJob row job step2044 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2044g0OK c2044g1OK) (PhysicalCap.append c2044g2OK (PhysicalCap.append c2044g3OK c2044g4OK))) (PhysicalCap.append (PhysicalCap.append c2044g5OK c2044g6OK) (PhysicalCap.append c2044g7OK (PhysicalCap.append c2044g8OK c2044g9OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2044g10OK c2044g11OK) (PhysicalCap.append c2044g12OK (PhysicalCap.append c2044g13OK c2044g14OK))) (PhysicalCap.append (PhysicalCap.append c2044g15OK c2044g16OK) (PhysicalCap.append c2044g17OK (PhysicalCap.append c2044g18OK c2044g19OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1243107151439000000 225839000000 750087270000000
private def c2046g0Quotes : List (ℕ×ℕ) := [(24,8958),(46,8969),(41,8976),(20,8984),(18,8988),(34,8997),(1,9005),(8,9007),(51,9009),(2,9017),(41,9019),(7,9030),(16,9033),(1,9035),(22,9036),(0,9042)]
private def c2046g0 := absTableU 2 34096 c2046g0Quotes
private theorem c2046g0OK : p281.wheel.CapTable c2046g0 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 34096 c2046g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g1Quotes : List (ℕ×ℕ) := [(16,9045),(28,9047),(2,9053),(4,9054),(19,9055),(12,9060),(17,9063),(6,9066),(14,9070),(18,9074),(10,9080),(4,9081),(33,9082),(8,9086),(22,9089),(0,9095)]
private def c2046g1 := absTableU 2 34446 c2046g1Quotes
private theorem c2046g1OK : p281.wheel.CapTable c2046g1 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 34446 c2046g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g2Quotes : List (ℕ×ℕ) := [(2,9100),(11,9101),(25,9105),(5,9108),(0,9111),(1,9112),(10,9113),(11,9118),(2,9121),(1,9122),(40,9123),(1,9128),(3,9129),(4,9130),(19,9132),(0,9138)]
private def c2046g2 := absTableU 2 34685 c2046g2Quotes
private theorem c2046g2OK : p281.wheel.CapTable c2046g2 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 34685 c2046g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g3Quotes : List (ℕ×ℕ) := [(4,9140),(0,9142),(4,9143),(29,9145),(0,9147),(11,9149),(7,9152),(5,9155),(29,9158),(6,9160),(2,9163),(1,9164),(11,9165),(6,9167),(13,9168),(0,9171)]
private def c2046g3 := absTableU 2 34840 c2046g3Quotes
private theorem c2046g3OK : p281.wheel.CapTable c2046g3 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 34840 c2046g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g4Quotes : List (ℕ×ℕ) := [(3,9174),(17,9175),(8,9181),(7,9183),(3,9186),(5,9187),(1,9189),(15,9190),(20,9191),(8,9194),(1,9197),(2,9198),(6,9200),(4,9202),(27,9204),(0,9209)]
private def c2046g4 := absTableU 2 34992 c2046g4Quotes
private theorem c2046g4OK : p281.wheel.CapTable c2046g4 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 34992 c2046g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g5Quotes : List (ℕ×ℕ) := [(4,9211),(5,9212),(29,9215),(3,9218),(0,9220),(13,9221),(13,9223),(3,9226),(13,9227),(5,9229),(4,9230),(9,9232),(11,9235),(2,9239),(2,9241),(0,9242)]
private def c2046g5 := absTableU 2 35140 c2046g5Quotes
private theorem c2046g5OK : p281.wheel.CapTable c2046g5 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35140 c2046g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g6Quotes : List (ℕ×ℕ) := [(1,9246),(15,9247),(23,9249),(0,9251),(1,9252),(25,9253),(0,9258),(4,9259),(4,9261),(1,9264),(0,9265),(4,9267),(1,9268),(7,9270),(2,9272),(0,9274)]
private def c2046g6 := absTableU 2 35286 c2046g6Quotes
private theorem c2046g6OK : p281.wheel.CapTable c2046g6 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35286 c2046g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g7Quotes : List (ℕ×ℕ) := [(21,9276),(0,9277),(2,9278),(28,9279),(0,9284),(5,9285),(5,9286),(1,9287),(4,9288),(29,9290),(6,9291),(2,9292),(6,9293),(8,9294),(3,9296),(0,9298)]
private def c2046g7 := absTableU 2 35393 c2046g7Quotes
private theorem c2046g7OK : p281.wheel.CapTable c2046g7 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35393 c2046g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g8Quotes : List (ℕ×ℕ) := [(1,9299),(9,9300),(20,9303),(8,9306),(1,9307),(3,9308),(4,9309),(11,9311),(0,9316),(20,9318),(16,9320),(3,9324),(13,9325),(12,9328),(17,9333),(0,9335)]
private def c2046g8 := absTableU 2 35533 c2046g8Quotes
private theorem c2046g8OK : p281.wheel.CapTable c2046g8 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35533 c2046g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g9Quotes : List (ℕ×ℕ) := [(9,9337),(6,9338),(10,9339),(8,9345),(0,9347),(19,9348),(8,9356),(2,9358),(8,9359),(35,9361),(0,9367),(10,9368),(2,9370),(2,9372),(11,9373),(0,9377)]
private def c2046g9 := absTableU 2 35693 c2046g9Quotes
private theorem c2046g9OK : p281.wheel.CapTable c2046g9 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35693 c2046g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g10Quotes : List (ℕ×ℕ) := [(4,9379),(15,9381),(0,9384),(2,9385),(1,9387),(0,9388),(4,9389),(14,9390),(2,9396),(0,9397),(10,9398),(12,9399),(1,9403),(11,9404),(0,9405),(0,9407)]
private def c2046g10 := absTableU 2 35850 c2046g10Quotes
private theorem c2046g10OK : p281.wheel.CapTable c2046g10 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35850 c2046g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g11Quotes : List (ℕ×ℕ) := [(18,9409),(1,9414),(4,9415),(13,9416),(1,9420),(11,9422),(0,9423),(11,9424),(2,9428),(22,9430),(2,9432),(2,9433),(3,9434),(25,9435),(1,9438),(0,9440)]
private def c2046g11 := absTableU 2 35961 c2046g11Quotes
private theorem c2046g11OK : p281.wheel.CapTable c2046g11 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 35961 c2046g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g12Quotes : List (ℕ×ℕ) := [(5,9443),(7,9445),(8,9446),(9,9447),(13,9450),(6,9452),(11,9454),(1,9457),(0,9458),(19,9459),(0,9461),(10,9462),(9,9465),(5,9467),(20,9468),(0,9474)]
private def c2046g12 := absTableU 2 36103 c2046g12Quotes
private theorem c2046g12OK : p281.wheel.CapTable c2046g12 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36103 c2046g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g13Quotes : List (ℕ×ℕ) := [(20,9476),(12,9479),(1,9482),(8,9485),(8,9486),(20,9488),(14,9493),(13,9499),(4,9504),(29,9505),(4,9508),(2,9509),(1,9510),(4,9511),(5,9513),(0,9516)]
private def c2046g13 := absTableU 2 36246 c2046g13Quotes
private theorem c2046g13OK : p281.wheel.CapTable c2046g13 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36246 c2046g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g14Quotes : List (ℕ×ℕ) := [(16,9520),(27,9527),(5,9531),(0,9533),(1,9534),(2,9535),(21,9537),(7,9541),(1,9544),(25,9545),(6,9549),(14,9551),(1,9555),(12,9556),(9,9560),(0,9561)]
private def c2046g14 := absTableU 2 36426 c2046g14Quotes
private theorem c2046g14OK : p281.wheel.CapTable c2046g14 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36426 c2046g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g15Quotes : List (ℕ×ℕ) := [(5,9565),(18,9566),(4,9572),(3,9574),(4,9575),(12,9577),(5,9579),(37,9580),(6,9586),(1,9588),(8,9589),(24,9591),(14,9596),(2,9600),(14,9601),(0,9603)]
private def c2046g15 := absTableU 2 36597 c2046g15Quotes
private theorem c2046g15OK : p281.wheel.CapTable c2046g15 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36597 c2046g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g16Quotes : List (ℕ×ℕ) := [(1,9604),(4,9605),(5,9606),(48,9608),(4,9619),(22,9622),(6,9624),(2,9627),(11,9629),(12,9633),(16,9635),(12,9641),(16,9645),(10,9649),(9,9652),(0,9654)]
private def c2046g16 := absTableU 2 36773 c2046g16Quotes
private theorem c2046g16OK : p281.wheel.CapTable c2046g16 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 36773 c2046g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g17Quotes : List (ℕ×ℕ) := [(3,9661),(36,9663),(21,9667),(0,9673),(1,9674),(3,9676),(16,9680),(2,9683),(23,9684),(41,9688),(16,9699),(37,9705),(8,9709),(23,9713),(11,9717),(0,9721)]
private def c2046g17 := absTableU 2 37002 c2046g17Quotes
private theorem c2046g17OK : p281.wheel.CapTable c2046g17 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37002 c2046g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g18Quotes : List (ℕ×ℕ) := [(12,9725),(3,9727),(28,9729),(1,9735),(19,9737),(32,9740),(26,9747),(38,9752),(42,9763),(32,9775),(4,9781),(0,9783),(15,9784),(12,9787),(11,9792),(0,9795)]
private def c2046g18 := absTableU 2 37285 c2046g18Quotes
private theorem c2046g18OK : p281.wheel.CapTable c2046g18 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37285 c2046g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g19Quotes : List (ℕ×ℕ) := [(5,9818),(27,9819),(66,9827),(3,9838),(7,9839),(10,9841),(9,9845),(99,9848),(16,9873),(16,9879),(39,9883),(3,9892),(45,9894),(28,9906),(86,9916),(0,9935)]
private def c2046g19 := absTableU 2 37662 c2046g19Quotes
private theorem c2046g19OK : p281.wheel.CapTable c2046g19 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 37662 c2046g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
private def c2046g20Quotes : List (ℕ×ℕ) := [(38,9936),(26,9945),(83,9949),(105,9971),(13,10000),(120,10005),(0,10034)]
private def c2046g20 := absTableU 2 38139 c2046g20Quotes
private theorem c2046g20OK : p281.wheel.CapTable c2046g20 :=
  QuotientTable.certify_fast p281 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book281 38139 c2046g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered281 (by decide +kernel)
def box2046 := ((((c2046g0 ++ c2046g1) ++ (c2046g2 ++ (c2046g3 ++ c2046g4))) ++ ((c2046g5 ++ c2046g6) ++ (c2046g7 ++ (c2046g8 ++ c2046g9)))) ++ (((c2046g10 ++ c2046g11) ++ (c2046g12 ++ (c2046g13 ++ c2046g14))) ++ ((c2046g15 ++ (c2046g16 ++ c2046g17)) ++ (c2046g18 ++ (c2046g19 ++ c2046g20)))))
theorem paid2046 : PrimeHeightJob row job step2046 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2046g0OK c2046g1OK) (PhysicalCap.append c2046g2OK (PhysicalCap.append c2046g3OK c2046g4OK))) (PhysicalCap.append (PhysicalCap.append c2046g5OK c2046g6OK) (PhysicalCap.append c2046g7OK (PhysicalCap.append c2046g8OK c2046g9OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2046g10OK c2046g11OK) (PhysicalCap.append c2046g12OK (PhysicalCap.append c2046g13OK c2046g14OK))) (PhysicalCap.append (PhysicalCap.append c2046g15OK (PhysicalCap.append c2046g16OK c2046g17OK)) (PhysicalCap.append c2046g18OK (PhysicalCap.append c2046g19OK c2046g20OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2046
end ClosedCusp.SmallWheel217
