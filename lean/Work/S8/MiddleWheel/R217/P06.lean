import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
import Wheel.ShortShelves.U4
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1291831098219000000 233640000000 758622769000000
private def c2016g0Quotes : List (ℕ×ℕ) := [(71,25019),(86,25053),(11,25089),(62,25098),(0,25130),(72,25131),(22,25161),(13,25169),(38,25178),(28,25197),(16,25208),(49,25216),(6,25234),(40,25241),(18,25257),(0,25264)]
private def c2016g0 := absTableU 4 51150 c2016g0Quotes
private theorem c2016g0OK : p281.wheel.CapTable c2016g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51150 c2016g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g1Quotes : List (ℕ×ℕ) := [(5,25277),(20,25280),(58,25290),(0,25320),(10,25321),(17,25325),(12,25330),(59,25337),(1,25360),(14,25362),(17,25369),(13,25377),(38,25384),(5,25405),(9,25406),(0,25413)]
private def c2016g1 := absTableU 4 51724 c2016g1Quotes
private theorem c2016g1OK : p281.wheel.CapTable c2016g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51724 c2016g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g2Quotes : List (ℕ×ℕ) := [(64,25416),(0,25443),(5,25444),(32,25447),(27,25462),(24,25475),(19,25483),(15,25493),(4,25497),(4,25505),(6,25508),(9,25512),(37,25516),(7,25528),(26,25530),(0,25542)]
private def c2016g2 := absTableU 4 52020 c2016g2Quotes
private theorem c2016g2OK : p281.wheel.CapTable c2016g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52020 c2016g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g3Quotes : List (ℕ×ℕ) := [(29,25545),(8,25566),(2,25569),(6,25573),(11,25577),(14,25583),(21,25587),(6,25600),(5,25602),(33,25607),(9,25624),(1,25629),(3,25630),(3,25633),(13,25635),(0,25641)]
private def c2016g3 := absTableU 4 52326 c2016g3Quotes
private theorem c2016g3OK : p281.wheel.CapTable c2016g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52326 c2016g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g4Quotes : List (ℕ×ℕ) := [(30,25654),(7,25657),(2,25659),(7,25662),(8,25664),(1,25669),(2,25671),(24,25675),(38,25683),(24,25695),(0,25706),(2,25707),(2,25710),(21,25711),(7,25719),(0,25725)]
private def c2016g4 := absTableU 4 52525 c2016g4Quotes
private theorem c2016g4OK : p281.wheel.CapTable c2016g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52525 c2016g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g5Quotes : List (ℕ×ℕ) := [(30,25727),(12,25738),(9,25746),(9,25750),(25,25758),(5,25770),(10,25775),(7,25779),(25,25784),(11,25792),(5,25796),(0,25798),(22,25799),(17,25809),(23,25819),(0,25833)]
private def c2016g5 := absTableU 4 52719 c2016g5Quotes
private theorem c2016g5OK : p281.wheel.CapTable c2016g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52719 c2016g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g6Quotes : List (ℕ×ℕ) := [(14,25837),(3,25842),(2,25845),(12,25846),(9,25854),(4,25861),(12,25865),(13,25867),(2,25875),(29,25877),(24,25889),(9,25896),(12,25901),(46,25902),(6,25925),(0,25928)]
private def c2016g6 := absTableU 4 52958 c2016g6Quotes
private theorem c2016g6OK : p281.wheel.CapTable c2016g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52958 c2016g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g7Quotes : List (ℕ×ℕ) := [(11,25931),(4,25938),(6,25941),(3,25942),(4,25946),(3,25950),(5,25953),(10,25956),(34,25961),(8,25979),(0,25981),(1,25982),(2,25983),(4,25984),(22,25988),(0,25994)]
private def c2016g7 := absTableU 4 53173 c2016g7Quotes
private theorem c2016g7OK : p281.wheel.CapTable c2016g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53173 c2016g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g8Quotes : List (ℕ×ℕ) := [(1,26001),(13,26002),(3,26010),(2,26014),(18,26017),(1,26024),(26,26025),(9,26038),(5,26041),(0,26043),(11,26044),(5,26050),(4,26053),(12,26058),(6,26064),(0,26066)]
private def c2016g8 := absTableU 4 53314 c2016g8Quotes
private theorem c2016g8OK : p281.wheel.CapTable c2016g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53314 c2016g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g9Quotes : List (ℕ×ℕ) := [(6,26069),(11,26070),(23,26076),(1,26087),(13,26088),(0,26092),(14,26093),(4,26101),(13,26105),(0,26110),(27,26111),(0,26125),(0,26126),(5,26127),(6,26129),(0,26133)]
private def c2016g9 := absTableU 4 53450 c2016g9Quotes
private theorem c2016g9OK : p281.wheel.CapTable c2016g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53450 c2016g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g10Quotes : List (ℕ×ℕ) := [(5,26134),(21,26136),(20,26146),(5,26156),(0,26158),(1,26159),(1,26161),(2,26163),(6,26165),(2,26167),(25,26168),(7,26177),(14,26179),(3,26186),(10,26187),(0,26191)]
private def c2016g10 := absTableU 4 53589 c2016g10Quotes
private theorem c2016g10OK : p281.wheel.CapTable c2016g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53589 c2016g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g11Quotes : List (ℕ×ℕ) := [(6,26193),(6,26196),(2,26199),(4,26202),(3,26203),(4,26207),(10,26210),(2,26215),(9,26217),(14,26225),(1,26227),(7,26229),(14,26232),(2,26237),(21,26239),(0,26246)]
private def c2016g11 := absTableU 4 53730 c2016g11Quotes
private theorem c2016g11OK : p281.wheel.CapTable c2016g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53730 c2016g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g12Quotes : List (ℕ×ℕ) := [(8,26248),(9,26252),(8,26253),(10,26257),(11,26262),(1,26269),(12,26270),(8,26277),(1,26279),(4,26280),(5,26284),(0,26287),(1,26288),(21,26289),(16,26298),(0,26307)]
private def c2016g12 := absTableU 4 53854 c2016g12Quotes
private theorem c2016g12OK : p281.wheel.CapTable c2016g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53854 c2016g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g13Quotes : List (ℕ×ℕ) := [(1,26308),(21,26310),(3,26321),(9,26324),(0,26327),(5,26328),(0,26330),(11,26332),(2,26338),(10,26341),(12,26347),(10,26354),(8,26357),(9,26362),(6,26366),(0,26368)]
private def c2016g13 := absTableU 4 53985 c2016g13Quotes
private theorem c2016g13OK : p281.wheel.CapTable c2016g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53985 c2016g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g14Quotes : List (ℕ×ℕ) := [(3,26373),(5,26377),(4,26380),(4,26381),(15,26383),(4,26390),(4,26393),(14,26396),(39,26401),(0,26414),(3,26415),(12,26417),(2,26422),(13,26424),(2,26429),(0,26431)]
private def c2016g14 := absTableU 4 54114 c2016g14Quotes
private theorem c2016g14OK : p281.wheel.CapTable c2016g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 54114 c2016g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g15Quotes : List (ℕ×ℕ) := [(8,26435),(40,26440),(0,26456),(20,26457),(3,26462),(0,26465),(22,26466),(4,26475),(19,26477),(0,26485),(5,26488),(7,26493),(12,26499),(0,26504),(15,26506),(0,26514)]
private def c2016g15 := absTableU 4 54258 c2016g15Quotes
private theorem c2016g15OK : p281.wheel.CapTable c2016g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 54258 c2016g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g16Quotes : List (ℕ×ℕ) := [(11,26519),(2,26530),(42,26532),(15,26544),(5,26550),(2,26553),(4,26554),(0,26556),(12,26557),(14,26560),(7,26567),(16,26573),(6,26579),(0,26585),(4,26586),(0,26589)]
private def c2016g16 := absTableU 4 54439 c2016g16Quotes
private theorem c2016g16OK : p281.wheel.CapTable c2016g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 54439 c2016g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g17Quotes : List (ℕ×ℕ) := [(3,26593),(7,26594),(13,26597),(24,26603),(4,26615),(36,26618),(6,26631),(6,26634),(49,26638),(14,26659),(8,26671),(2,26676),(7,26678),(5,26684),(24,26689),(0,26698)]
private def c2016g17 := absTableU 4 54605 c2016g17Quotes
private theorem c2016g17OK : p281.wheel.CapTable c2016g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 54605 c2016g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g18Quotes : List (ℕ×ℕ) := [(9,26702),(14,26708),(4,26714),(9,26717),(2,26719),(1,26721),(19,26722),(2,26730),(51,26732),(11,26758),(2,26765),(21,26767),(4,26773),(19,26776),(12,26786),(0,26791)]
private def c2016g18 := absTableU 4 54840 c2016g18Quotes
private theorem c2016g18OK : p281.wheel.CapTable c2016g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 54840 c2016g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g19Quotes : List (ℕ×ℕ) := [(18,26801),(14,26805),(2,26810),(13,26813),(37,26822),(0,26834),(11,26835),(4,26842),(17,26845),(24,26856),(2,26865),(10,26866),(48,26868),(17,26894),(21,26897),(0,26907)]
private def c2016g19 := absTableU 4 55053 c2016g19Quotes
private theorem c2016g19OK : p281.wheel.CapTable c2016g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55053 c2016g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g20Quotes : List (ℕ×ℕ) := [(10,26911),(26,26916),(0,26924),(38,26926),(12,26951),(42,26960),(2,26976),(17,26979),(25,26986),(17,26995),(11,27001),(6,27005),(25,27010),(2,27023),(23,27025),(0,27038)]
private def c2016g20 := absTableU 4 55313 c2016g20Quotes
private theorem c2016g20OK : p281.wheel.CapTable c2016g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55313 c2016g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g21Quotes : List (ℕ×ℕ) := [(29,27051),(60,27064),(5,27088),(5,27092),(0,27096),(5,27098),(19,27102),(43,27112),(2,27125),(8,27128),(8,27133),(71,27137),(12,27164),(24,27170),(16,27185),(0,27195)]
private def c2016g21 := absTableU 4 55605 c2016g21Quotes
private theorem c2016g21OK : p281.wheel.CapTable c2016g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55605 c2016g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g22Quotes : List (ℕ×ℕ) := [(1,27209),(0,27210),(25,27211),(3,27221),(22,27222),(12,27236),(96,27244),(18,27283),(3,27297),(25,27299),(16,27307),(0,27318),(64,27319),(13,27345),(16,27351),(0,27356)]
private def c2016g22 := absTableU 4 55972 c2016g22Quotes
private theorem c2016g22OK : p281.wheel.CapTable c2016g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 55972 c2016g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g23Quotes : List (ℕ×ℕ) := [(42,27368),(8,27388),(29,27394),(3,27410),(94,27413),(65,27458),(60,27489),(9,27510),(13,27516),(29,27524),(113,27534),(59,27589),(13,27621),(4,27629),(4,27632),(0,27635)]
private def c2016g23 := absTableU 4 56323 c2016g23Quotes
private theorem c2016g23OK : p281.wheel.CapTable c2016g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56323 c2016g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2016g24Quotes : List (ℕ×ℕ) := [(81,27636),(67,27669),(104,27701),(20,27747),(16,27758),(113,27762),(17,27807),(125,27816),(46,27875),(3,27894),(117,27895),(159,27950),(155,28019),(164,28094),(0,28172)]
private def c2016g24 := absTableU 4 56886 c2016g24Quotes
private theorem c2016g24OK : p281.wheel.CapTable c2016g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 56886 c2016g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2016 := ((((c2016g0 ++ (c2016g1 ++ c2016g2)) ++ (c2016g3 ++ (c2016g4 ++ c2016g5))) ++ ((c2016g6 ++ (c2016g7 ++ c2016g8)) ++ (c2016g9 ++ (c2016g10 ++ c2016g11)))) ++ (((c2016g12 ++ (c2016g13 ++ c2016g14)) ++ (c2016g15 ++ (c2016g16 ++ c2016g17))) ++ ((c2016g18 ++ (c2016g19 ++ c2016g20)) ++ ((c2016g21 ++ c2016g22) ++ (c2016g23 ++ c2016g24)))))
theorem paid2016 : PrimeHeightJob row job step2016 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2016g0OK (PhysicalCap.append c2016g1OK c2016g2OK)) (PhysicalCap.append c2016g3OK (PhysicalCap.append c2016g4OK c2016g5OK))) (PhysicalCap.append (PhysicalCap.append c2016g6OK (PhysicalCap.append c2016g7OK c2016g8OK)) (PhysicalCap.append c2016g9OK (PhysicalCap.append c2016g10OK c2016g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2016g12OK (PhysicalCap.append c2016g13OK c2016g14OK)) (PhysicalCap.append c2016g15OK (PhysicalCap.append c2016g16OK c2016g17OK))) (PhysicalCap.append (PhysicalCap.append c2016g18OK (PhysicalCap.append c2016g19OK c2016g20OK)) (PhysicalCap.append (PhysicalCap.append c2016g21OK c2016g22OK) (PhysicalCap.append c2016g23OK c2016g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2016 rfl (by decide +kernel) (by decide +kernel)
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1289427588112000000 233109000000 758047697000000
private def c2018g0Quotes : List (ℕ×ℕ) := [(98,23372),(47,23423),(52,23445),(32,23472),(50,23489),(4,23518),(31,23522),(37,23531),(42,23549),(16,23565),(24,23574),(16,23586),(63,23592),(3,23621),(11,23623),(0,23628)]
private def c2018g0 := absTableU 4 47578 c2018g0Quotes
private theorem c2018g0OK : p281.wheel.CapTable c2018g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 47578 c2018g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g1Quotes : List (ℕ×ℕ) := [(78,23630),(7,23666),(4,23670),(0,23676),(5,23677),(52,23682),(19,23702),(21,23713),(12,23722),(16,23728),(6,23738),(37,23740),(25,23754),(1,23770),(1,23772),(0,23773)]
private def c2018g1 := absTableU 4 48121 c2018g1Quotes
private theorem c2018g1OK : p281.wheel.CapTable c2018g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48121 c2018g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g2Quotes : List (ℕ×ℕ) := [(36,23785),(3,23801),(27,23802),(5,23809),(10,23814),(17,23823),(15,23834),(4,23843),(6,23845),(13,23850),(25,23856),(2,23866),(2,23868),(12,23870),(18,23878),(0,23889)]
private def c2018g2 := absTableU 4 48445 c2018g2Quotes
private theorem c2018g2OK : p281.wheel.CapTable c2018g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48445 c2018g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g3Quotes : List (ℕ×ℕ) := [(0,23894),(10,23896),(4,23899),(2,23902),(30,23905),(11,23916),(14,23919),(2,23928),(7,23930),(0,23936),(4,23937),(1,23940),(40,23941),(8,23956),(6,23959),(0,23961)]
private def c2018g3 := absTableU 4 48663 c2018g3Quotes
private theorem c2018g3OK : p281.wheel.CapTable c2018g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48663 c2018g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g4Quotes : List (ℕ×ℕ) := [(16,23964),(24,23970),(2,23977),(4,23979),(2,23981),(22,23983),(13,23993),(4,23999),(10,24001),(9,24006),(18,24015),(8,24023),(3,24026),(26,24030),(1,24038),(0,24039)]
private def c2018g4 := absTableU 4 48820 c2018g4Quotes
private theorem c2018g4OK : p281.wheel.CapTable c2018g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48820 c2018g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g5Quotes : List (ℕ×ℕ) := [(8,24044),(2,24047),(26,24050),(8,24058),(4,24064),(16,24066),(7,24071),(5,24077),(1,24081),(17,24083),(6,24089),(5,24094),(16,24100),(2,24106),(12,24109),(0,24111)]
private def c2018g5 := absTableU 4 49006 c2018g5Quotes
private theorem c2018g5OK : p281.wheel.CapTable c2018g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49006 c2018g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g6Quotes : List (ℕ×ℕ) := [(4,24112),(4,24114),(9,24117),(16,24122),(8,24130),(11,24133),(9,24138),(8,24143),(2,24152),(1,24154),(10,24156),(9,24158),(14,24162),(5,24167),(6,24170),(0,24172)]
private def c2018g6 := absTableU 4 49157 c2018g6Quotes
private theorem c2018g6OK : p281.wheel.CapTable c2018g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49157 c2018g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g7Quotes : List (ℕ×ℕ) := [(13,24174),(5,24178),(15,24182),(1,24189),(9,24190),(11,24192),(3,24199),(10,24204),(5,24209),(14,24212),(16,24222),(2,24228),(17,24229),(13,24238),(15,24245),(0,24247)]
private def c2018g7 := absTableU 4 49294 c2018g7Quotes
private theorem c2018g7OK : p281.wheel.CapTable c2018g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49294 c2018g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g8Quotes : List (ℕ×ℕ) := [(0,24249),(20,24250),(1,24257),(7,24259),(0,24261),(1,24263),(11,24265),(0,24271),(0,24272),(12,24273),(4,24278),(11,24283),(17,24285),(7,24294),(0,24297),(0,24299)]
private def c2018g8 := absTableU 4 49461 c2018g8Quotes
private theorem c2018g8OK : p281.wheel.CapTable c2018g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49461 c2018g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g9Quotes : List (ℕ×ℕ) := [(1,24303),(27,24304),(1,24318),(7,24319),(1,24323),(21,24325),(6,24331),(6,24335),(6,24336),(0,24340),(6,24341),(8,24342),(13,24349),(6,24356),(1,24357),(0,24359)]
private def c2018g9 := absTableU 4 49573 c2018g9Quotes
private theorem c2018g9OK : p281.wheel.CapTable c2018g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49573 c2018g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g10Quotes : List (ℕ×ℕ) := [(2,24360),(12,24362),(0,24370),(22,24371),(5,24378),(3,24384),(30,24385),(1,24395),(2,24397),(4,24398),(1,24402),(2,24406),(9,24407),(17,24411),(11,24417),(0,24422)]
private def c2018g10 := absTableU 4 49701 c2018g10Quotes
private theorem c2018g10OK : p281.wheel.CapTable c2018g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49701 c2018g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g11Quotes : List (ℕ×ℕ) := [(20,24431),(0,24443),(2,24444),(3,24446),(1,24448),(2,24449),(3,24452),(7,24454),(1,24460),(7,24461),(4,24462),(14,24465),(5,24470),(2,24472),(3,24475),(0,24478)]
private def c2018g11 := absTableU 4 49859 c2018g11Quotes
private theorem c2018g11OK : p281.wheel.CapTable c2018g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49859 c2018g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g12Quotes : List (ℕ×ℕ) := [(1,24479),(13,24481),(3,24484),(6,24486),(14,24489),(6,24494),(13,24498),(1,24505),(0,24506),(3,24507),(13,24513),(0,24516),(10,24517),(1,24519),(7,24520),(0,24523)]
private def c2018g12 := absTableU 4 49950 c2018g12Quotes
private theorem c2018g12OK : p281.wheel.CapTable c2018g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49950 c2018g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g13Quotes : List (ℕ×ℕ) := [(3,24527),(1,24530),(18,24532),(4,24542),(12,24544),(8,24548),(1,24551),(0,24553),(0,24554),(7,24555),(4,24558),(3,24562),(7,24564),(4,24566),(21,24569),(0,24579)]
private def c2018g13 := absTableU 4 50066 c2018g13Quotes
private theorem c2018g13OK : p281.wheel.CapTable c2018g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50066 c2018g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g14Quotes : List (ℕ×ℕ) := [(0,24583),(3,24584),(3,24585),(0,24587),(2,24590),(20,24591),(34,24599),(3,24608),(7,24610),(2,24615),(15,24616),(9,24624),(1,24630),(1,24631),(21,24632),(0,24638)]
private def c2018g14 := absTableU 4 50181 c2018g14Quotes
private theorem c2018g14OK : p281.wheel.CapTable c2018g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50181 c2018g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g15Quotes : List (ℕ×ℕ) := [(26,24640),(4,24654),(3,24656),(0,24659),(7,24660),(1,24663),(11,24665),(3,24667),(3,24669),(12,24672),(5,24674),(5,24677),(8,24683),(1,24688),(5,24689),(0,24693)]
private def c2018g15 := absTableU 4 50318 c2018g15Quotes
private theorem c2018g15OK : p281.wheel.CapTable c2018g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50318 c2018g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g16Quotes : List (ℕ×ℕ) := [(3,24703),(29,24705),(2,24716),(28,24718),(6,24733),(5,24736),(3,24739),(8,24740),(7,24747),(17,24750),(0,24758),(27,24759),(5,24770),(6,24773),(0,24775),(0,24777)]
private def c2018g16 := absTableU 4 50450 c2018g16Quotes
private theorem c2018g16OK : p281.wheel.CapTable c2018g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50450 c2018g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g17Quotes : List (ℕ×ℕ) := [(40,24780),(21,24797),(7,24804),(15,24808),(0,24815),(12,24816),(3,24822),(0,24823),(4,24824),(29,24828),(8,24837),(7,24839),(12,24846),(15,24852),(0,24861),(0,24862)]
private def c2018g17 := absTableU 4 50617 c2018g17Quotes
private theorem c2018g17OK : p281.wheel.CapTable c2018g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50617 c2018g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g18Quotes : List (ℕ×ℕ) := [(21,24867),(21,24878),(9,24884),(0,24890),(22,24891),(2,24901),(16,24904),(35,24911),(13,24924),(0,24932),(0,24933),(16,24934),(10,24943),(1,24951),(0,24953),(0,24954)]
private def c2018g18 := absTableU 4 50812 c2018g18Quotes
private theorem c2018g18OK : p281.wheel.CapTable c2018g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 50812 c2018g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g19Quotes : List (ℕ×ℕ) := [(3,24960),(22,24963),(23,24970),(10,24980),(5,24986),(11,24990),(1,24993),(33,24995),(12,25009),(1,25015),(9,25017),(19,25021),(6,25031),(16,25033),(13,25039),(0,25045)]
private def c2018g19 := absTableU 4 51016 c2018g19Quotes
private theorem c2018g19OK : p281.wheel.CapTable c2018g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51016 c2018g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g20Quotes : List (ℕ×ℕ) := [(7,25057),(29,25062),(9,25068),(14,25072),(9,25079),(10,25084),(4,25090),(49,25093),(16,25116),(37,25129),(14,25144),(2,25147),(4,25149),(5,25152),(12,25155),(0,25163)]
private def c2018g20 := absTableU 4 51227 c2018g20Quotes
private theorem c2018g20OK : p281.wheel.CapTable c2018g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51227 c2018g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g21Quotes : List (ℕ×ℕ) := [(12,25176),(15,25184),(4,25190),(12,25192),(2,25200),(40,25202),(25,25217),(46,25222),(34,25250),(3,25259),(2,25262),(14,25264),(8,25271),(8,25276),(6,25280),(0,25285)]
private def c2018g21 := absTableU 4 51491 c2018g21Quotes
private theorem c2018g21OK : p281.wheel.CapTable c2018g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51491 c2018g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g22Quotes : List (ℕ×ℕ) := [(20,25298),(5,25305),(39,25308),(26,25329),(50,25338),(6,25357),(1,25360),(21,25362),(21,25372),(11,25382),(24,25390),(27,25400),(67,25417),(44,25447),(8,25470),(0,25471)]
private def c2018g22 := absTableU 4 51761 c2018g22Quotes
private theorem c2018g22OK : p281.wheel.CapTable c2018g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 51761 c2018g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g23Quotes : List (ℕ×ℕ) := [(14,25474),(10,25480),(36,25483),(78,25498),(10,25535),(20,25538),(2,25545),(52,25547),(16,25579),(45,25585),(26,25609),(17,25625),(139,25634),(16,25691),(2,25692),(0,25693)]
private def c2018g23 := absTableU 4 52152 c2018g23Quotes
private theorem c2018g23OK : p281.wheel.CapTable c2018g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52152 c2018g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g24Quotes : List (ℕ×ℕ) := [(6,25694),(64,25699),(38,25730),(11,25745),(138,25751),(13,25816),(17,25822),(30,25835),(123,25844),(99,25899),(24,25945),(13,25959),(16,25968),(157,25976),(75,26050),(0,26086)]
private def c2018g24 := absTableU 4 52651 c2018g24Quotes
private theorem c2018g24OK : p281.wheel.CapTable c2018g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 52651 c2018g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2018g25Quotes : List (ℕ×ℕ) := [(10,26097),(250,26106),(31,26223),(151,26235),(0,26298)]
private def c2018g25 := absTableU 4 53520 c2018g25Quotes
private theorem c2018g25OK : p281.wheel.CapTable c2018g25 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 53520 c2018g25Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2018 := ((((c2018g0 ++ (c2018g1 ++ c2018g2)) ++ (c2018g3 ++ (c2018g4 ++ c2018g5))) ++ ((c2018g6 ++ (c2018g7 ++ c2018g8)) ++ ((c2018g9 ++ c2018g10) ++ (c2018g11 ++ c2018g12)))) ++ (((c2018g13 ++ (c2018g14 ++ c2018g15)) ++ (c2018g16 ++ (c2018g17 ++ c2018g18))) ++ ((c2018g19 ++ (c2018g20 ++ c2018g21)) ++ ((c2018g22 ++ c2018g23) ++ (c2018g24 ++ c2018g25)))))
theorem paid2018 : PrimeHeightJob row job step2018 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2018g0OK (PhysicalCap.append c2018g1OK c2018g2OK)) (PhysicalCap.append c2018g3OK (PhysicalCap.append c2018g4OK c2018g5OK))) (PhysicalCap.append (PhysicalCap.append c2018g6OK (PhysicalCap.append c2018g7OK c2018g8OK)) (PhysicalCap.append (PhysicalCap.append c2018g9OK c2018g10OK) (PhysicalCap.append c2018g11OK c2018g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2018g13OK (PhysicalCap.append c2018g14OK c2018g15OK)) (PhysicalCap.append c2018g16OK (PhysicalCap.append c2018g17OK c2018g18OK))) (PhysicalCap.append (PhysicalCap.append c2018g19OK (PhysicalCap.append c2018g20OK c2018g21OK)) (PhysicalCap.append (PhysicalCap.append c2018g22OK c2018g23OK) (PhysicalCap.append c2018g24OK c2018g25OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2018 rfl (by decide +kernel) (by decide +kernel)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1286567730008000000 232579000000 757473496000000
private def c2020g0Quotes : List (ℕ×ℕ) := [(57,21826),(49,21857),(11,21886),(34,21894),(35,21911),(10,21927),(42,21934),(24,21945),(16,21957),(19,21962),(42,21972),(6,21987),(27,21991),(35,22003),(30,22018),(0,22030)]
private def c2020g0 := absTableU 4 44185 c2020g0Quotes
private theorem c2020g0OK : p281.wheel.CapTable c2020g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44185 c2020g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g1Quotes : List (ℕ×ℕ) := [(7,22034),(18,22041),(23,22053),(49,22062),(2,22083),(9,22085),(6,22092),(52,22098),(5,22123),(18,22125),(23,22129),(5,22137),(24,22144),(11,22152),(9,22162),(0,22167)]
private def c2020g1 := absTableU 4 44647 c2020g1Quotes
private theorem c2020g1OK : p281.wheel.CapTable c2020g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44647 c2020g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g2Quotes : List (ℕ×ℕ) := [(9,22174),(27,22178),(8,22192),(14,22196),(24,22205),(34,22215),(0,22228),(19,22229),(11,22235),(7,22241),(13,22248),(16,22253),(32,22262),(5,22270),(18,22274),(0,22284)]
private def c2020g2 := absTableU 4 44938 c2020g2Quotes
private theorem c2020g2OK : p281.wheel.CapTable c2020g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44938 c2020g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g3Quotes : List (ℕ×ℕ) := [(16,22286),(12,22298),(25,22305),(0,22316),(17,22318),(4,22322),(50,22326),(0,22348),(2,22349),(0,22350),(11,22351),(25,22358),(9,22372),(9,22378),(17,22384),(0,22390)]
private def c2020g3 := absTableU 4 45193 c2020g3Quotes
private theorem c2020g3OK : p281.wheel.CapTable c2020g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45193 c2020g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g4Quotes : List (ℕ×ℕ) := [(5,22402),(18,22403),(3,22410),(18,22414),(3,22423),(24,22426),(4,22432),(10,22437),(3,22441),(19,22444),(1,22452),(27,22454),(7,22465),(7,22470),(9,22476),(0,22481)]
private def c2020g4 := absTableU 4 45438 c2020g4Quotes
private theorem c2020g4OK : p281.wheel.CapTable c2020g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45438 c2020g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g5Quotes : List (ℕ×ℕ) := [(35,22485),(23,22498),(5,22508),(5,22510),(20,22514),(15,22521),(19,22526),(8,22533),(4,22535),(11,22537),(3,22543),(10,22545),(18,22551),(23,22560),(4,22573),(0,22578)]
private def c2020g5 := absTableU 4 45619 c2020g5Quotes
private theorem c2020g5OK : p281.wheel.CapTable c2020g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45619 c2020g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g6Quotes : List (ℕ×ℕ) := [(2,22579),(10,22582),(25,22584),(16,22598),(2,22605),(8,22606),(21,22611),(5,22622),(19,22624),(2,22632),(1,22635),(0,22637),(5,22638),(2,22640),(0,22643),(0,22645)]
private def c2020g6 := absTableU 4 45840 c2020g6Quotes
private theorem c2020g6OK : p281.wheel.CapTable c2020g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45840 c2020g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g7Quotes : List (ℕ×ℕ) := [(3,22654),(21,22658),(9,22664),(1,22669),(6,22671),(10,22674),(26,22678),(9,22689),(13,22698),(0,22703),(11,22706),(13,22709),(8,22712),(2,22715),(10,22718),(0,22721)]
private def c2020g7 := absTableU 4 45988 c2020g7Quotes
private theorem c2020g7OK : p281.wheel.CapTable c2020g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45988 c2020g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g8Quotes : List (ℕ×ℕ) := [(28,22724),(2,22735),(11,22737),(8,22743),(8,22749),(8,22756),(16,22762),(4,22765),(19,22767),(7,22776),(2,22779),(18,22782),(5,22787),(2,22793),(0,22794),(0,22795)]
private def c2020g8 := absTableU 4 46148 c2020g8Quotes
private theorem c2020g8OK : p281.wheel.CapTable c2020g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46148 c2020g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g9Quotes : List (ℕ×ℕ) := [(16,22803),(1,22813),(10,22814),(6,22816),(7,22820),(0,22821),(13,22823),(9,22829),(13,22837),(1,22842),(10,22844),(2,22851),(1,22854),(0,22856),(2,22857),(0,22860)]
private def c2020g9 := absTableU 4 46320 c2020g9Quotes
private theorem c2020g9OK : p281.wheel.CapTable c2020g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46320 c2020g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g10Quotes : List (ℕ×ℕ) := [(13,22869),(7,22870),(2,22876),(3,22877),(5,22880),(9,22883),(8,22885),(4,22891),(29,22892),(14,22904),(3,22908),(22,22910),(2,22919),(14,22921),(9,22928),(0,22932)]
private def c2020g10 := absTableU 4 46450 c2020g10Quotes
private theorem c2020g10OK : p281.wheel.CapTable c2020g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46450 c2020g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g11Quotes : List (ℕ×ℕ) := [(11,22937),(15,22942),(5,22949),(26,22954),(1,22962),(3,22963),(2,22965),(3,22967),(15,22968),(22,22976),(46,22984),(0,23004),(3,23005),(6,23013),(5,23014),(0,23018)]
private def c2020g11 := absTableU 4 46617 c2020g11Quotes
private theorem c2020g11OK : p281.wheel.CapTable c2020g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46617 c2020g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g12Quotes : List (ℕ×ℕ) := [(23,23020),(18,23031),(2,23037),(14,23043),(6,23047),(16,23055),(1,23065),(7,23066),(13,23068),(6,23074),(26,23077),(27,23089),(3,23101),(6,23104),(2,23105),(0,23106)]
private def c2020g12 := absTableU 4 46802 c2020g12Quotes
private theorem c2020g12OK : p281.wheel.CapTable c2020g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46802 c2020g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g13Quotes : List (ℕ×ℕ) := [(9,23107),(32,23115),(15,23129),(21,23135),(6,23143),(19,23146),(15,23155),(4,23163),(12,23167),(3,23169),(10,23172),(17,23178),(2,23184),(13,23186),(6,23192),(0,23195)]
private def c2020g13 := absTableU 4 46989 c2020g13Quotes
private theorem c2020g13OK : p281.wheel.CapTable c2020g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 46989 c2020g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g14Quotes : List (ℕ×ℕ) := [(8,23209),(7,23211),(17,23215),(16,23223),(11,23231),(7,23232),(39,23234),(14,23248),(10,23255),(1,23260),(4,23261),(13,23262),(12,23271),(4,23278),(2,23279),(0,23281)]
private def c2020g14 := absTableU 4 47211 c2020g14Quotes
private theorem c2020g14OK : p281.wheel.CapTable c2020g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 47211 c2020g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g15Quotes : List (ℕ×ℕ) := [(32,23296),(2,23309),(34,23312),(9,23329),(20,23333),(6,23341),(3,23345),(12,23350),(21,23354),(6,23365),(0,23369),(45,23370),(13,23393),(4,23401),(2,23405),(0,23408)]
private def c2020g15 := absTableU 4 47419 c2020g15Quotes
private theorem c2020g15OK : p281.wheel.CapTable c2020g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 47419 c2020g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g16Quotes : List (ℕ×ℕ) := [(6,23410),(0,23416),(16,23417),(47,23423),(28,23445),(2,23454),(4,23458),(9,23463),(11,23469),(5,23476),(1,23480),(7,23482),(11,23486),(8,23490),(7,23493),(0,23496)]
private def c2020g16 := absTableU 4 47652 c2020g16Quotes
private theorem c2020g16OK : p281.wheel.CapTable c2020g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 47652 c2020g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g17Quotes : List (ℕ×ℕ) := [(43,23525),(17,23541),(2,23546),(24,23549),(2,23554),(21,23555),(1,23571),(11,23572),(1,23577),(18,23579),(14,23586),(19,23590),(36,23602),(2,23615),(34,23617),(0,23634)]
private def c2020g17 := absTableU 4 47872 c2020g17Quotes
private theorem c2020g17OK : p281.wheel.CapTable c2020g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 47872 c2020g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g18Quotes : List (ℕ×ℕ) := [(0,23644),(12,23645),(40,23651),(5,23670),(21,23677),(31,23686),(3,23696),(18,23701),(14,23711),(21,23717),(16,23728),(7,23738),(30,23741),(18,23750),(14,23762),(0,23772)]
private def c2020g18 := absTableU 4 48153 c2020g18Quotes
private theorem c2020g18OK : p281.wheel.CapTable c2020g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48153 c2020g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g19Quotes : List (ℕ×ℕ) := [(19,23781),(9,23789),(66,23793),(2,23824),(12,23826),(28,23833),(32,23850),(15,23863),(7,23871),(29,23876),(31,23896),(30,23907),(19,23920),(38,23933),(0,23950),(0,23951)]
private def c2020g19 := absTableU 4 48435 c2020g19Quotes
private theorem c2020g19OK : p281.wheel.CapTable c2020g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48435 c2020g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g20Quotes : List (ℕ×ℕ) := [(20,23952),(52,23961),(64,23981),(19,24014),(9,24023),(2,24027),(0,24030),(22,24031),(96,24036),(32,24079),(44,24099),(3,24117),(43,24119),(5,24138),(68,24140),(0,24174)]
private def c2020g20 := absTableU 4 48796 c2020g20Quotes
private theorem c2020g20OK : p281.wheel.CapTable c2020g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 48796 c2020g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2020g21Quotes : List (ℕ×ℕ) := [(3,24219),(19,24223),(47,24231),(36,24248),(129,24265),(1,24326),(52,24328),(32,24351),(165,24368),(87,24443),(169,24486),(0,24563)]
private def c2020g21 := absTableU 4 49387 c2020g21Quotes
private theorem c2020g21OK : p281.wheel.CapTable c2020g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 49387 c2020g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2020 := ((((c2020g0 ++ c2020g1) ++ (c2020g2 ++ (c2020g3 ++ c2020g4))) ++ ((c2020g5 ++ (c2020g6 ++ c2020g7)) ++ (c2020g8 ++ (c2020g9 ++ c2020g10)))) ++ (((c2020g11 ++ c2020g12) ++ (c2020g13 ++ (c2020g14 ++ c2020g15))) ++ ((c2020g16 ++ (c2020g17 ++ c2020g18)) ++ (c2020g19 ++ (c2020g20 ++ c2020g21)))))
theorem paid2020 : PrimeHeightJob row job step2020 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2020g0OK c2020g1OK) (PhysicalCap.append c2020g2OK (PhysicalCap.append c2020g3OK c2020g4OK))) (PhysicalCap.append (PhysicalCap.append c2020g5OK (PhysicalCap.append c2020g6OK c2020g7OK)) (PhysicalCap.append c2020g8OK (PhysicalCap.append c2020g9OK c2020g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2020g11OK c2020g12OK) (PhysicalCap.append c2020g13OK (PhysicalCap.append c2020g14OK c2020g15OK))) (PhysicalCap.append (PhysicalCap.append c2020g16OK (PhysicalCap.append c2020g17OK c2020g18OK)) (PhysicalCap.append c2020g19OK (PhysicalCap.append c2020g20OK c2020g21OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2020 rfl (by decide +kernel) (by decide +kernel)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1283711556685000000 232051000000 756900164000000
private def c2022g0Quotes : List (ℕ×ℕ) := [(77,20383),(57,20425),(39,20446),(38,20464),(48,20487),(10,20509),(22,20513),(47,20526),(38,20545),(11,20561),(9,20568),(21,20570),(55,20586),(11,20610),(16,20617),(0,20627)]
private def c2022g0 := absTableU 4 41091 c2022g0Quotes
private theorem c2022g0OK : p281.wheel.CapTable c2022g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41091 c2022g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g1Quotes : List (ℕ×ℕ) := [(30,20636),(34,20649),(0,20667),(8,20669),(0,20670),(45,20672),(13,20691),(16,20699),(8,20706),(11,20715),(24,20720),(13,20732),(18,20736),(26,20746),(1,20762),(0,20763)]
private def c2022g1 := absTableU 4 41630 c2022g1Quotes
private theorem c2022g1OK : p281.wheel.CapTable c2022g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41630 c2022g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g2Quotes : List (ℕ×ℕ) := [(16,20774),(8,20782),(5,20785),(10,20788),(0,20793),(28,20794),(22,20811),(17,20819),(0,20827),(0,20828),(5,20829),(3,20830),(42,20832),(6,20851),(10,20854),(0,20860)]
private def c2022g2 := absTableU 4 41923 c2022g2Quotes
private theorem c2022g2OK : p281.wheel.CapTable c2022g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41923 c2022g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g3Quotes : List (ℕ×ℕ) := [(11,20863),(2,20869),(20,20872),(10,20878),(3,20884),(4,20887),(7,20892),(26,20896),(7,20907),(0,20914),(4,20915),(14,20917),(0,20922),(20,20923),(2,20932),(0,20934)]
private def c2022g3 := absTableU 4 42114 c2022g3Quotes
private theorem c2022g3OK : p281.wheel.CapTable c2022g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42114 c2022g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g4Quotes : List (ℕ×ℕ) := [(19,20935),(16,20941),(10,20949),(14,20956),(1,20958),(1,20960),(23,20962),(5,20973),(12,20975),(8,20982),(15,20988),(9,20995),(5,21000),(1,21002),(7,21005),(0,21009)]
private def c2022g4 := absTableU 4 42260 c2022g4Quotes
private theorem c2022g4OK : p281.wheel.CapTable c2022g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42260 c2022g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g5Quotes : List (ℕ×ℕ) := [(12,21016),(5,21017),(3,21021),(20,21024),(12,21033),(4,21038),(1,21043),(0,21044),(1,21045),(1,21047),(0,21048),(21,21049),(12,21058),(7,21066),(13,21069),(0,21075)]
private def c2022g5 := absTableU 4 42428 c2022g5Quotes
private theorem c2022g5OK : p281.wheel.CapTable c2022g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42428 c2022g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g6Quotes : List (ℕ×ℕ) := [(4,21076),(6,21079),(13,21083),(13,21086),(6,21090),(11,21092),(24,21099),(0,21105),(7,21106),(0,21113),(3,21114),(7,21115),(19,21122),(7,21130),(16,21135),(0,21141)]
private def c2022g6 := absTableU 4 42556 c2022g6Quotes
private theorem c2022g6OK : p281.wheel.CapTable c2022g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42556 c2022g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g7Quotes : List (ℕ×ℕ) := [(14,21143),(2,21147),(9,21151),(0,21152),(10,21153),(2,21157),(12,21160),(0,21167),(18,21168),(1,21177),(0,21178),(8,21180),(6,21185),(0,21188),(0,21189),(0,21190)]
private def c2022g7 := absTableU 4 42711 c2022g7Quotes
private theorem c2022g7OK : p281.wheel.CapTable c2022g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42711 c2022g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g8Quotes : List (ℕ×ℕ) := [(13,21198),(1,21200),(6,21201),(11,21202),(12,21208),(3,21216),(8,21219),(1,21223),(6,21224),(1,21229),(3,21230),(14,21233),(1,21237),(6,21240),(8,21244),(0,21250)]
private def c2022g8 := absTableU 4 42819 c2022g8Quotes
private theorem c2022g8OK : p281.wheel.CapTable c2022g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42819 c2022g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g9Quotes : List (ℕ×ℕ) := [(0,21251),(2,21252),(2,21254),(10,21256),(4,21259),(14,21261),(1,21266),(2,21267),(10,21269),(0,21271),(0,21272),(13,21273),(0,21277),(1,21280),(9,21282),(0,21285)]
private def c2022g9 := absTableU 4 42929 c2022g9Quotes
private theorem c2022g9OK : p281.wheel.CapTable c2022g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42929 c2022g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g10Quotes : List (ℕ×ℕ) := [(2,21287),(6,21290),(2,21294),(11,21295),(17,21299),(11,21304),(1,21308),(2,21310),(6,21313),(5,21316),(13,21320),(7,21326),(1,21329),(3,21331),(6,21335),(0,21338)]
private def c2022g10 := absTableU 4 43019 c2022g10Quotes
private theorem c2022g10OK : p281.wheel.CapTable c2022g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43019 c2022g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g11Quotes : List (ℕ×ℕ) := [(0,21340),(5,21341),(12,21343),(0,21346),(11,21347),(7,21352),(6,21357),(0,21361),(1,21362),(0,21363),(2,21364),(8,21367),(6,21374),(1,21377),(11,21379),(0,21382)]
private def c2022g11 := absTableU 4 43137 c2022g11Quotes
private theorem c2022g11OK : p281.wheel.CapTable c2022g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43137 c2022g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g12Quotes : List (ℕ×ℕ) := [(0,21388),(9,21389),(0,21392),(6,21394),(2,21397),(1,21399),(4,21400),(5,21402),(10,21403),(6,21409),(13,21415),(0,21420),(0,21421),(1,21423),(2,21424),(0,21426)]
private def c2022g12 := absTableU 4 43232 c2022g12Quotes
private theorem c2022g12OK : p281.wheel.CapTable c2022g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43232 c2022g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g13Quotes : List (ℕ×ℕ) := [(3,21432),(2,21434),(3,21437),(7,21439),(5,21440),(2,21442),(0,21443),(5,21444),(7,21449),(0,21453),(22,21454),(0,21458),(5,21460),(6,21465),(5,21467),(0,21468)]
private def c2022g13 := absTableU 4 43316 c2022g13Quotes
private theorem c2022g13OK : p281.wheel.CapTable c2022g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43316 c2022g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g14Quotes : List (ℕ×ℕ) := [(0,21473),(8,21474),(10,21482),(0,21485),(3,21486),(1,21488),(20,21489),(11,21500),(3,21503),(4,21506),(17,21507),(7,21514),(2,21519),(7,21520),(12,21528),(0,21533)]
private def c2022g14 := absTableU 4 43418 c2022g14Quotes
private theorem c2022g14OK : p281.wheel.CapTable c2022g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43418 c2022g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g15Quotes : List (ℕ×ℕ) := [(4,21534),(9,21538),(0,21543),(1,21544),(14,21545),(8,21548),(17,21552),(26,21559),(1,21569),(0,21570),(5,21571),(0,21573),(1,21575),(42,21576),(0,21592),(0,21593)]
private def c2022g15 := absTableU 4 43539 c2022g15Quotes
private theorem c2022g15OK : p281.wheel.CapTable c2022g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43539 c2022g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g16Quotes : List (ℕ×ℕ) := [(8,21600),(1,21606),(12,21607),(4,21611),(5,21614),(8,21616),(3,21619),(5,21623),(7,21625),(2,21630),(14,21634),(6,21641),(6,21646),(29,21650),(5,21660),(0,21661)]
private def c2022g16 := absTableU 4 43691 c2022g16Quotes
private theorem c2022g16OK : p281.wheel.CapTable c2022g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43691 c2022g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g17Quotes : List (ℕ×ℕ) := [(1,21663),(1,21666),(3,21668),(8,21671),(12,21673),(3,21676),(0,21679),(40,21680),(2,21692),(9,21693),(10,21699),(26,21704),(7,21716),(3,21720),(7,21723),(0,21727)]
private def c2022g17 := absTableU 4 43823 c2022g17Quotes
private theorem c2022g17OK : p281.wheel.CapTable c2022g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43823 c2022g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g18Quotes : List (ℕ×ℕ) := [(4,21729),(4,21733),(2,21735),(46,21738),(1,21757),(4,21758),(0,21763),(8,21764),(2,21766),(9,21768),(3,21775),(10,21778),(11,21784),(20,21785),(1,21796),(0,21797)]
private def c2022g18 := absTableU 4 43972 c2022g18Quotes
private theorem c2022g18OK : p281.wheel.CapTable c2022g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 43972 c2022g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g19Quotes : List (ℕ×ℕ) := [(26,21801),(2,21810),(2,21812),(26,21814),(15,21825),(6,21833),(2,21839),(4,21841),(6,21843),(27,21845),(10,21861),(13,21865),(4,21870),(4,21872),(1,21876),(0,21878)]
private def c2022g19 := absTableU 4 44124 c2022g19Quotes
private theorem c2022g19OK : p281.wheel.CapTable c2022g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44124 c2022g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g20Quotes : List (ℕ×ℕ) := [(3,21895),(3,21896),(16,21898),(1,21906),(19,21907),(1,21918),(31,21919),(9,21934),(32,21938),(3,21945),(3,21949),(39,21952),(3,21966),(18,21969),(0,21975),(0,21976)]
private def c2022g20 := absTableU 4 44306 c2022g20Quotes
private theorem c2022g20OK : p281.wheel.CapTable c2022g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44306 c2022g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g21Quotes : List (ℕ×ℕ) := [(2,21987),(6,21990),(6,21992),(7,21994),(4,21995),(44,21999),(6,22019),(11,22022),(21,22027),(9,22039),(9,22043),(23,22051),(4,22061),(11,22063),(28,22070),(0,22082)]
private def c2022g21 := absTableU 4 44535 c2022g21Quotes
private theorem c2022g21OK : p281.wheel.CapTable c2022g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44535 c2022g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g22Quotes : List (ℕ×ℕ) := [(21,22083),(19,22101),(0,22108),(8,22111),(26,22114),(19,22125),(24,22130),(52,22139),(9,22168),(2,22171),(13,22174),(44,22182),(2,22203),(19,22205),(39,22212),(0,22228)]
private def c2022g22 := absTableU 4 44748 c2022g22Quotes
private theorem c2022g22OK : p281.wheel.CapTable c2022g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 44748 c2022g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g23Quotes : List (ℕ×ℕ) := [(19,22235),(13,22248),(63,22253),(13,22277),(28,22286),(8,22304),(6,22308),(19,22311),(48,22321),(52,22342),(44,22366),(51,22390),(7,22406),(1,22411),(12,22414),(0,22419)]
private def c2022g23 := absTableU 4 45081 c2022g23Quotes
private theorem c2022g23OK : p281.wheel.CapTable c2022g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45081 c2022g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2022g24Quotes : List (ℕ×ℕ) := [(46,22437),(27,22457),(145,22473),(1,22528),(16,22529),(13,22536),(32,22543),(11,22559),(189,22567),(13,22660),(20,22668),(248,22678),(12,22788),(262,22796),(12,22912),(0,22920)]
private def c2022g24 := absTableU 4 45520 c2022g24Quotes
private theorem c2022g24OK : p281.wheel.CapTable c2022g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 45520 c2022g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2022 := ((((c2022g0 ++ (c2022g1 ++ c2022g2)) ++ (c2022g3 ++ (c2022g4 ++ c2022g5))) ++ ((c2022g6 ++ (c2022g7 ++ c2022g8)) ++ (c2022g9 ++ (c2022g10 ++ c2022g11)))) ++ (((c2022g12 ++ (c2022g13 ++ c2022g14)) ++ (c2022g15 ++ (c2022g16 ++ c2022g17))) ++ ((c2022g18 ++ (c2022g19 ++ c2022g20)) ++ ((c2022g21 ++ c2022g22) ++ (c2022g23 ++ c2022g24)))))
theorem paid2022 : PrimeHeightJob row job step2022 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2022g0OK (PhysicalCap.append c2022g1OK c2022g2OK)) (PhysicalCap.append c2022g3OK (PhysicalCap.append c2022g4OK c2022g5OK))) (PhysicalCap.append (PhysicalCap.append c2022g6OK (PhysicalCap.append c2022g7OK c2022g8OK)) (PhysicalCap.append c2022g9OK (PhysicalCap.append c2022g10OK c2022g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2022g12OK (PhysicalCap.append c2022g13OK c2022g14OK)) (PhysicalCap.append c2022g15OK (PhysicalCap.append c2022g16OK c2022g17OK))) (PhysicalCap.append (PhysicalCap.append c2022g18OK (PhysicalCap.append c2022g19OK c2022g20OK)) (PhysicalCap.append (PhysicalCap.append c2022g21OK c2022g22OK) (PhysicalCap.append c2022g23OK c2022g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2022 rfl (by decide +kernel) (by decide +kernel)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1280822061949000000 231525000000 756327699000000
private def c2024g0Quotes : List (ℕ×ℕ) := [(30,19036),(44,19050),(53,19066),(11,19088),(40,19094),(4,19115),(56,19116),(6,19139),(14,19142),(38,19153),(6,19167),(10,19173),(46,19176),(4,19196),(23,19198),(0,19211)]
private def c2024g0 := absTableU 4 38139 c2024g0Quotes
private theorem c2024g0OK : p281.wheel.CapTable c2024g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38139 c2024g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g1Quotes : List (ℕ×ℕ) := [(18,19212),(16,19225),(0,19233),(36,19234),(3,19250),(11,19251),(23,19253),(15,19264),(21,19270),(0,19277),(16,19278),(7,19290),(15,19294),(17,19303),(9,19311),(0,19316)]
private def c2024g1 := absTableU 4 38541 c2024g1Quotes
private theorem c2024g1OK : p281.wheel.CapTable c2024g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38541 c2024g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g2Quotes : List (ℕ×ℕ) := [(26,19318),(7,19329),(9,19336),(1,19340),(2,19342),(10,19343),(0,19350),(27,19351),(0,19366),(2,19367),(37,19370),(2,19382),(0,19384),(8,19385),(12,19389),(0,19395)]
private def c2024g2 := absTableU 4 38768 c2024g2Quotes
private theorem c2024g2OK : p281.wheel.CapTable c2024g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38768 c2024g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g3Quotes : List (ℕ×ℕ) := [(2,19403),(10,19404),(16,19410),(4,19421),(0,19425),(0,19426),(11,19427),(13,19431),(5,19435),(5,19438),(13,19443),(6,19448),(6,19451),(2,19454),(11,19457),(0,19459)]
private def c2024g3 := absTableU 4 38945 c2024g3Quotes
private theorem c2024g3OK : p281.wheel.CapTable c2024g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38945 c2024g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g4Quotes : List (ℕ×ℕ) := [(2,19462),(4,19465),(7,19468),(6,19473),(18,19478),(8,19485),(0,19487),(13,19488),(2,19495),(4,19496),(24,19498),(4,19508),(3,19512),(8,19514),(10,19520),(0,19526)]
private def c2024g4 := absTableU 4 39072 c2024g4Quotes
private theorem c2024g4OK : p281.wheel.CapTable c2024g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39072 c2024g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g5Quotes : List (ℕ×ℕ) := [(2,19528),(0,19530),(0,19531),(18,19532),(5,19537),(15,19542),(9,19544),(2,19548),(14,19550),(6,19558),(7,19563),(2,19564),(1,19567),(17,19568),(1,19576),(0,19577)]
private def c2024g5 := absTableU 4 39201 c2024g5Quotes
private theorem c2024g5OK : p281.wheel.CapTable c2024g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39201 c2024g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g6Quotes : List (ℕ×ℕ) := [(0,19580),(1,19581),(3,19582),(27,19586),(1,19592),(8,19595),(10,19600),(5,19604),(0,19607),(12,19608),(15,19613),(7,19616),(15,19620),(1,19627),(1,19629),(0,19630)]
private def c2024g6 := absTableU 4 39319 c2024g6Quotes
private theorem c2024g6OK : p281.wheel.CapTable c2024g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39319 c2024g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g7Quotes : List (ℕ×ℕ) := [(0,19633),(0,19634),(0,19635),(3,19636),(1,19638),(3,19640),(23,19642),(2,19655),(4,19658),(14,19660),(6,19667),(2,19672),(13,19674),(3,19678),(0,19681),(0,19682)]
private def c2024g7 := absTableU 4 39450 c2024g7Quotes
private theorem c2024g7OK : p281.wheel.CapTable c2024g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39450 c2024g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g8Quotes : List (ℕ×ℕ) := [(7,19684),(4,19688),(6,19689),(7,19691),(23,19693),(2,19703),(2,19704),(3,19706),(8,19709),(7,19713),(3,19716),(4,19719),(3,19721),(6,19724),(14,19729),(0,19733)]
private def c2024g8 := absTableU 4 39542 c2024g8Quotes
private theorem c2024g8OK : p281.wheel.CapTable c2024g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39542 c2024g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g9Quotes : List (ℕ×ℕ) := [(5,19735),(5,19738),(8,19743),(0,19745),(1,19746),(16,19748),(0,19750),(8,19751),(4,19754),(2,19757),(3,19760),(0,19763),(13,19764),(17,19768),(2,19778),(0,19780)]
private def c2024g9 := absTableU 4 39661 c2024g9Quotes
private theorem c2024g9OK : p281.wheel.CapTable c2024g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39661 c2024g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g10Quotes : List (ℕ×ℕ) := [(11,19781),(8,19787),(2,19792),(2,19794),(2,19796),(21,19797),(5,19805),(2,19809),(1,19810),(8,19811),(0,19813),(11,19814),(5,19817),(27,19820),(17,19825),(0,19831)]
private def c2024g10 := absTableU 4 39765 c2024g10Quotes
private theorem c2024g10OK : p281.wheel.CapTable c2024g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39765 c2024g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g11Quotes : List (ℕ×ℕ) := [(2,19832),(0,19833),(1,19834),(5,19835),(23,19840),(5,19857),(18,19863),(2,19869),(0,19871),(11,19872),(0,19875),(14,19876),(11,19882),(0,19886),(1,19887),(0,19888)]
private def c2024g11 := absTableU 4 39904 c2024g11Quotes
private theorem c2024g11OK : p281.wheel.CapTable c2024g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39904 c2024g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g12Quotes : List (ℕ×ℕ) := [(0,19893),(4,19894),(0,19897),(1,19898),(0,19899),(7,19902),(8,19904),(4,19912),(3,19913),(12,19915),(2,19920),(9,19923),(0,19929),(8,19930),(5,19933),(0,19935)]
private def c2024g12 := absTableU 4 40023 c2024g12Quotes
private theorem c2024g12OK : p281.wheel.CapTable c2024g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40023 c2024g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g13Quotes : List (ℕ×ℕ) := [(8,19937),(0,19938),(0,19941),(8,19942),(5,19945),(1,19949),(8,19951),(6,19953),(0,19956),(5,19958),(1,19962),(0,19963),(3,19964),(0,19967),(23,19968),(0,19974)]
private def c2024g13 := absTableU 4 40105 c2024g13Quotes
private theorem c2024g13OK : p281.wheel.CapTable c2024g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40105 c2024g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g14Quotes : List (ℕ×ℕ) := [(6,19976),(2,19980),(0,19982),(5,19983),(6,19984),(1,19987),(2,19989),(11,19991),(5,19993),(7,19996),(4,20002),(13,20005),(21,20009),(0,20015),(17,20016),(0,20023)]
private def c2024g14 := absTableU 4 40191 c2024g14Quotes
private theorem c2024g14OK : p281.wheel.CapTable c2024g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40191 c2024g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g15Quotes : List (ℕ×ℕ) := [(9,20024),(8,20030),(0,20035),(0,20036),(12,20037),(8,20043),(2,20050),(15,20051),(2,20057),(4,20059),(0,20063),(13,20065),(1,20070),(2,20071),(1,20073),(0,20076)]
private def c2024g15 := absTableU 4 40310 c2024g15Quotes
private theorem c2024g15OK : p281.wheel.CapTable c2024g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40310 c2024g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g16Quotes : List (ℕ×ℕ) := [(0,20080),(1,20082),(35,20083),(3,20096),(2,20098),(0,20100),(4,20101),(8,20106),(36,20111),(0,20123),(10,20124),(6,20129),(10,20130),(8,20135),(9,20136),(0,20143)]
private def c2024g16 := absTableU 4 40414 c2024g16Quotes
private theorem c2024g16OK : p281.wheel.CapTable c2024g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40414 c2024g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g17Quotes : List (ℕ×ℕ) := [(2,20145),(4,20148),(5,20149),(0,20151),(3,20152),(0,20155),(17,20156),(8,20166),(0,20172),(2,20173),(0,20174),(6,20175),(9,20180),(19,20184),(14,20191),(0,20195)]
private def c2024g17 := absTableU 4 40567 c2024g17Quotes
private theorem c2024g17OK : p281.wheel.CapTable c2024g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40567 c2024g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g18Quotes : List (ℕ×ℕ) := [(1,20202),(15,20205),(13,20214),(3,20223),(19,20226),(1,20236),(2,20237),(1,20238),(20,20239),(5,20241),(8,20245),(0,20252),(15,20253),(10,20257),(7,20261),(0,20267)]
private def c2024g18 := absTableU 4 40689 c2024g18Quotes
private theorem c2024g18OK : p281.wheel.CapTable c2024g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40689 c2024g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g19Quotes : List (ℕ×ℕ) := [(0,20272),(2,20273),(12,20276),(0,20283),(42,20284),(7,20297),(13,20299),(3,20304),(0,20305),(51,20306),(15,20330),(1,20337),(11,20339),(7,20346),(7,20353),(0,20356)]
private def c2024g19 := absTableU 4 40839 c2024g19Quotes
private theorem c2024g19OK : p281.wheel.CapTable c2024g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 40839 c2024g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g20Quotes : List (ℕ×ℕ) := [(6,20361),(5,20362),(5,20363),(13,20367),(51,20371),(9,20396),(2,20400),(19,20402),(31,20412),(4,20427),(0,20430),(37,20431),(3,20443),(3,20446),(12,20448),(0,20452)]
private def c2024g20 := absTableU 4 41029 c2024g20Quotes
private theorem c2024g20OK : p281.wheel.CapTable c2024g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41029 c2024g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g21Quotes : List (ℕ×ℕ) := [(12,20462),(7,20470),(23,20474),(6,20486),(6,20488),(2,20489),(20,20492),(23,20501),(6,20513),(27,20519),(21,20533),(10,20537),(25,20542),(17,20554),(6,20563),(0,20565)]
private def c2024g21 := absTableU 4 41259 c2024g21Quotes
private theorem c2024g21OK : p281.wheel.CapTable c2024g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41259 c2024g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g22Quotes : List (ℕ×ℕ) := [(2,20567),(7,20569),(3,20570),(8,20574),(18,20579),(13,20591),(10,20597),(24,20602),(53,20611),(11,20637),(42,20641),(6,20663),(12,20667),(14,20673),(32,20681),(0,20692)]
private def c2024g22 := absTableU 4 41487 c2024g22Quotes
private theorem c2024g22OK : p281.wheel.CapTable c2024g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41487 c2024g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g23Quotes : List (ℕ×ℕ) := [(24,20697),(5,20713),(16,20716),(29,20725),(15,20736),(14,20743),(7,20752),(65,20757),(27,20785),(1,20798),(12,20799),(13,20808),(28,20814),(36,20824),(4,20841),(0,20845)]
private def c2024g23 := absTableU 4 41766 c2024g23Quotes
private theorem c2024g23OK : p281.wheel.CapTable c2024g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 41766 c2024g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g24Quotes : List (ℕ×ℕ) := [(12,20855),(65,20863),(27,20897),(50,20912),(23,20934),(2,20942),(0,20945),(19,20946),(20,20955),(53,20963),(17,20990),(67,20998),(29,21032),(50,21049),(6,21072),(0,21076)]
private def c2024g24 := absTableU 4 42101 c2024g24Quotes
private theorem c2024g24OK : p281.wheel.CapTable c2024g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42101 c2024g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2024g25Quotes : List (ℕ×ℕ) := [(4,21091),(55,21094),(84,21122),(67,21155),(17,21196),(36,21200),(116,21218),(57,21274),(56,21300),(175,21322),(0,21409)]
private def c2024g25 := absTableU 4 42601 c2024g25Quotes
private theorem c2024g25OK : p281.wheel.CapTable c2024g25 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 42601 c2024g25Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2024 := ((((c2024g0 ++ (c2024g1 ++ c2024g2)) ++ (c2024g3 ++ (c2024g4 ++ c2024g5))) ++ ((c2024g6 ++ (c2024g7 ++ c2024g8)) ++ ((c2024g9 ++ c2024g10) ++ (c2024g11 ++ c2024g12)))) ++ (((c2024g13 ++ (c2024g14 ++ c2024g15)) ++ (c2024g16 ++ (c2024g17 ++ c2024g18))) ++ ((c2024g19 ++ (c2024g20 ++ c2024g21)) ++ ((c2024g22 ++ c2024g23) ++ (c2024g24 ++ c2024g25)))))
theorem paid2024 : PrimeHeightJob row job step2024 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2024g0OK (PhysicalCap.append c2024g1OK c2024g2OK)) (PhysicalCap.append c2024g3OK (PhysicalCap.append c2024g4OK c2024g5OK))) (PhysicalCap.append (PhysicalCap.append c2024g6OK (PhysicalCap.append c2024g7OK c2024g8OK)) (PhysicalCap.append (PhysicalCap.append c2024g9OK c2024g10OK) (PhysicalCap.append c2024g11OK c2024g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2024g13OK (PhysicalCap.append c2024g14OK c2024g15OK)) (PhysicalCap.append c2024g16OK (PhysicalCap.append c2024g17OK c2024g18OK))) (PhysicalCap.append (PhysicalCap.append c2024g19OK (PhysicalCap.append c2024g20OK c2024g21OK)) (PhysicalCap.append (PhysicalCap.append c2024g22OK c2024g23OK) (PhysicalCap.append c2024g24OK c2024g25OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2024 rfl (by decide +kernel) (by decide +kernel)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1277982425190000000 231000000000 755756100000000
private def c2026g0Quotes : List (ℕ×ℕ) := [(66,17778),(58,17805),(5,17833),(56,17838),(17,17863),(47,17870),(8,17888),(29,17894),(27,17909),(28,17922),(14,17932),(14,17942),(8,17951),(33,17955),(3,17973),(0,17976)]
private def c2026g0 := absTableU 4 35469 c2026g0Quotes
private theorem c2026g0OK : p281.wheel.CapTable c2026g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35469 c2026g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g1Quotes : List (ℕ×ℕ) := [(9,17990),(0,17996),(12,17997),(22,18002),(10,18014),(4,18020),(11,18026),(13,18033),(7,18042),(17,18045),(8,18051),(8,18055),(1,18058),(5,18059),(11,18064),(0,18068)]
private def c2026g1 := absTableU 4 35931 c2026g1Quotes
private theorem c2026g1OK : p281.wheel.CapTable c2026g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35931 c2026g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g2Quotes : List (ℕ×ℕ) := [(25,18081),(2,18087),(6,18089),(1,18093),(30,18094),(7,18105),(7,18110),(11,18115),(3,18122),(11,18123),(8,18126),(5,18131),(8,18135),(22,18137),(3,18145),(0,18148)]
private def c2026g2 := absTableU 4 36103 c2026g2Quotes
private theorem c2026g2OK : p281.wheel.CapTable c2026g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36103 c2026g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g3Quotes : List (ℕ×ℕ) := [(10,18156),(0,18161),(20,18162),(18,18174),(5,18182),(1,18186),(35,18187),(5,18197),(11,18201),(15,18210),(11,18217),(1,18222),(22,18223),(14,18234),(1,18237),(0,18238)]
private def c2026g3 := absTableU 4 36291 c2026g3Quotes
private theorem c2026g3OK : p281.wheel.CapTable c2026g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36291 c2026g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g4Quotes : List (ℕ×ℕ) := [(6,18239),(17,18241),(24,18253),(9,18268),(0,18272),(14,18273),(4,18277),(4,18279),(22,18284),(6,18293),(2,18298),(5,18301),(6,18304),(0,18307),(11,18308),(0,18314)]
private def c2026g4 := absTableU 4 36476 c2026g4Quotes
private theorem c2026g4OK : p281.wheel.CapTable c2026g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36476 c2026g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g5Quotes : List (ℕ×ℕ) := [(18,18317),(3,18326),(0,18327),(27,18328),(0,18336),(4,18337),(11,18340),(11,18344),(10,18352),(5,18361),(6,18362),(2,18363),(14,18367),(2,18370),(6,18372),(0,18374)]
private def c2026g5 := absTableU 4 36624 c2026g5Quotes
private theorem c2026g5OK : p281.wheel.CapTable c2026g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36624 c2026g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g6Quotes : List (ℕ×ℕ) := [(0,18383),(1,18384),(6,18386),(5,18390),(13,18394),(3,18403),(7,18404),(5,18412),(5,18415),(2,18420),(4,18422),(19,18423),(7,18432),(3,18436),(5,18440),(0,18443)]
private def c2026g6 := absTableU 4 36783 c2026g6Quotes
private theorem c2026g6OK : p281.wheel.CapTable c2026g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36783 c2026g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g7Quotes : List (ℕ×ℕ) := [(9,18445),(1,18447),(2,18448),(3,18450),(3,18451),(11,18452),(7,18458),(0,18464),(4,18465),(0,18467),(9,18468),(0,18469),(5,18470),(10,18472),(16,18474),(0,18480)]
private def c2026g7 := absTableU 4 36886 c2026g7Quotes
private theorem c2026g7OK : p281.wheel.CapTable c2026g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36886 c2026g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g8Quotes : List (ℕ×ℕ) := [(1,18481),(1,18482),(12,18483),(4,18488),(2,18493),(6,18496),(0,18502),(16,18503),(4,18507),(1,18508),(1,18509),(8,18511),(3,18516),(4,18517),(4,18521),(0,18522)]
private def c2026g8 := absTableU 4 36983 c2026g8Quotes
private theorem c2026g8OK : p281.wheel.CapTable c2026g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36983 c2026g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g9Quotes : List (ℕ×ℕ) := [(2,18527),(0,18531),(10,18532),(0,18534),(1,18535),(18,18536),(10,18547),(3,18550),(4,18552),(9,18554),(1,18556),(4,18558),(15,18563),(0,18567),(0,18568),(0,18569)]
private def c2026g9 := absTableU 4 37068 c2026g9Quotes
private theorem c2026g9OK : p281.wheel.CapTable c2026g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37068 c2026g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g10Quotes : List (ℕ×ℕ) := [(2,18571),(4,18573),(0,18577),(1,18578),(21,18579),(10,18582),(0,18585),(0,18586),(5,18588),(21,18594),(1,18598),(9,18599),(0,18602),(3,18603),(0,18608),(0,18609)]
private def c2026g10 := absTableU 4 37164 c2026g10Quotes
private theorem c2026g10OK : p281.wheel.CapTable c2026g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37164 c2026g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g11Quotes : List (ℕ×ℕ) := [(7,18614),(15,18618),(4,18621),(3,18624),(4,18626),(2,18627),(1,18630),(1,18633),(1,18634),(4,18636),(3,18638),(11,18640),(5,18644),(15,18647),(0,18655),(0,18656)]
private def c2026g11 := absTableU 4 37261 c2026g11Quotes
private theorem c2026g11OK : p281.wheel.CapTable c2026g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37261 c2026g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g12Quotes : List (ℕ×ℕ) := [(2,18661),(20,18663),(16,18668),(6,18673),(5,18677),(0,18678),(3,18679),(2,18680),(10,18681),(1,18688),(9,18691),(1,18694),(13,18696),(2,18699),(7,18701),(0,18707)]
private def c2026g12 := absTableU 4 37360 c2026g12Quotes
private theorem c2026g12OK : p281.wheel.CapTable c2026g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37360 c2026g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g13Quotes : List (ℕ×ℕ) := [(0,18708),(2,18709),(8,18711),(21,18716),(34,18729),(0,18736),(8,18737),(4,18741),(3,18743),(6,18747),(5,18751),(10,18759),(1,18765),(1,18766),(0,18769),(0,18770)]
private def c2026g13 := absTableU 4 37475 c2026g13Quotes
private theorem c2026g13OK : p281.wheel.CapTable c2026g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37475 c2026g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g14Quotes : List (ℕ×ℕ) := [(15,18771),(0,18780),(8,18781),(2,18783),(3,18787),(3,18788),(17,18790),(8,18798),(15,18805),(12,18809),(3,18816),(10,18818),(1,18823),(1,18825),(7,18826),(0,18830)]
private def c2026g14 := absTableU 4 37598 c2026g14Quotes
private theorem c2026g14OK : p281.wheel.CapTable c2026g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37598 c2026g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g15Quotes : List (ℕ×ℕ) := [(1,18832),(14,18833),(2,18841),(3,18844),(1,18847),(11,18850),(0,18852),(4,18853),(11,18855),(4,18862),(15,18865),(0,18870),(6,18871),(5,18877),(5,18879),(0,18880)]
private def c2026g15 := absTableU 4 37724 c2026g15Quotes
private theorem c2026g15OK : p281.wheel.CapTable c2026g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37724 c2026g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g16Quotes : List (ℕ×ℕ) := [(1,18884),(4,18885),(8,18886),(18,18889),(4,18893),(2,18898),(1,18899),(9,18901),(5,18906),(2,18909),(11,18912),(14,18919),(1,18926),(29,18928),(1,18939),(0,18941)]
private def c2026g16 := absTableU 4 37825 c2026g16Quotes
private theorem c2026g16OK : p281.wheel.CapTable c2026g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37825 c2026g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g17Quotes : List (ℕ×ℕ) := [(3,18943),(1,18946),(1,18947),(5,18949),(0,18950),(4,18951),(19,18953),(6,18962),(13,18965),(4,18974),(3,18976),(11,18977),(0,18984),(17,18985),(6,18998),(0,19002)]
private def c2026g17 := absTableU 4 37951 c2026g17Quotes
private theorem c2026g17OK : p281.wheel.CapTable c2026g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 37951 c2026g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g18Quotes : List (ℕ×ℕ) := [(8,19003),(8,19005),(7,19010),(1,19015),(16,19016),(1,19021),(11,19023),(7,19027),(15,19032),(24,19038),(1,19047),(4,19050),(25,19052),(1,19056),(7,19057),(0,19062)]
private def c2026g18 := absTableU 4 38060 c2026g18Quotes
private theorem c2026g18OK : p281.wheel.CapTable c2026g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38060 c2026g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g19Quotes : List (ℕ×ℕ) := [(1,19063),(3,19065),(11,19068),(3,19069),(3,19070),(2,19074),(13,19076),(46,19081),(2,19104),(15,19106),(18,19114),(2,19122),(12,19123),(1,19125),(8,19127),(0,19130)]
private def c2026g19 := absTableU 4 38212 c2026g19Quotes
private theorem c2026g19OK : p281.wheel.CapTable c2026g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38212 c2026g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g20Quotes : List (ℕ×ℕ) := [(1,19149),(4,19150),(7,19154),(18,19157),(10,19165),(5,19167),(0,19171),(33,19173),(3,19187),(20,19188),(4,19197),(13,19199),(10,19205),(20,19212),(2,19226),(0,19229)]
private def c2026g20 := absTableU 4 38400 c2026g20Quotes
private theorem c2026g20OK : p281.wheel.CapTable c2026g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38400 c2026g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g21Quotes : List (ℕ×ℕ) := [(36,19232),(18,19246),(1,19254),(2,19255),(5,19257),(32,19258),(5,19271),(29,19275),(19,19291),(31,19300),(5,19317),(16,19320),(3,19324),(13,19327),(14,19337),(0,19345)]
private def c2026g21 := absTableU 4 38576 c2026g21Quotes
private theorem c2026g21OK : p281.wheel.CapTable c2026g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38576 c2026g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g22Quotes : List (ℕ×ℕ) := [(6,19353),(59,19359),(0,19381),(48,19382),(13,19405),(1,19413),(4,19414),(1,19416),(39,19418),(22,19437),(13,19448),(42,19454),(1,19474),(17,19477),(10,19484),(0,19487)]
private def c2026g22 := absTableU 4 38832 c2026g22Quotes
private theorem c2026g22OK : p281.wheel.CapTable c2026g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 38832 c2026g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g23Quotes : List (ℕ×ℕ) := [(13,19501),(21,19506),(38,19516),(49,19539),(15,19559),(16,19566),(41,19574),(2,19591),(21,19592),(3,19604),(27,19606),(68,19616),(10,19650),(34,19656),(16,19676),(0,19683)]
private def c2026g23 := absTableU 4 39151 c2026g23Quotes
private theorem c2026g23OK : p281.wheel.CapTable c2026g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39151 c2026g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2026g24Quotes : List (ℕ×ℕ) := [(110,19691),(38,19743),(7,19754),(3,19760),(192,19763),(19,19841),(4,19855),(212,19859),(52,19960),(0,19984)]
private def c2026g24 := absTableU 4 39562 c2026g24Quotes
private theorem c2026g24OK : p281.wheel.CapTable c2026g24 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 39562 c2026g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2026 := ((((c2026g0 ++ (c2026g1 ++ c2026g2)) ++ (c2026g3 ++ (c2026g4 ++ c2026g5))) ++ ((c2026g6 ++ (c2026g7 ++ c2026g8)) ++ (c2026g9 ++ (c2026g10 ++ c2026g11)))) ++ (((c2026g12 ++ (c2026g13 ++ c2026g14)) ++ (c2026g15 ++ (c2026g16 ++ c2026g17))) ++ ((c2026g18 ++ (c2026g19 ++ c2026g20)) ++ ((c2026g21 ++ c2026g22) ++ (c2026g23 ++ c2026g24)))))
theorem paid2026 : PrimeHeightJob row job step2026 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2026g0OK (PhysicalCap.append c2026g1OK c2026g2OK)) (PhysicalCap.append c2026g3OK (PhysicalCap.append c2026g4OK c2026g5OK))) (PhysicalCap.append (PhysicalCap.append c2026g6OK (PhysicalCap.append c2026g7OK c2026g8OK)) (PhysicalCap.append c2026g9OK (PhysicalCap.append c2026g10OK c2026g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2026g12OK (PhysicalCap.append c2026g13OK c2026g14OK)) (PhysicalCap.append c2026g15OK (PhysicalCap.append c2026g16OK c2026g17OK))) (PhysicalCap.append (PhysicalCap.append c2026g18OK (PhysicalCap.append c2026g19OK c2026g20OK)) (PhysicalCap.append (PhysicalCap.append c2026g21OK c2026g22OK) (PhysicalCap.append c2026g23OK c2026g24OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2026 rfl (by decide +kernel) (by decide +kernel)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1275326251223000000 230477000000 755185364000000
private def c2028g0Quotes : List (ℕ×ℕ) := [(70,16609),(37,16636),(22,16659),(24,16672),(37,16686),(15,16703),(2,16709),(39,16710),(11,16733),(29,16739),(18,16754),(11,16760),(17,16764),(6,16776),(33,16780),(0,16796)]
private def c2028g0 := absTableU 4 32971 c2028g0Quotes
private theorem c2028g0OK : p281.wheel.CapTable c2028g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32971 c2028g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g1Quotes : List (ℕ×ℕ) := [(1,16799),(2,16800),(23,16801),(17,16810),(5,16818),(11,16822),(2,16826),(14,16828),(15,16835),(20,16842),(3,16848),(26,16850),(10,16861),(10,16868),(0,16874),(0,16875)]
private def c2028g1 := absTableU 4 33361 c2028g1Quotes
private theorem c2028g1OK : p281.wheel.CapTable c2028g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33361 c2028g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g2Quotes : List (ℕ×ℕ) := [(0,16884),(26,16886),(4,16900),(13,16902),(11,16912),(3,16918),(2,16920),(2,16921),(3,16922),(24,16927),(1,16933),(4,16935),(9,16939),(11,16943),(1,16948),(0,16950)]
private def c2028g2 := absTableU 4 33549 c2028g2Quotes
private theorem c2028g2OK : p281.wheel.CapTable c2028g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33549 c2028g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g3Quotes : List (ℕ×ℕ) := [(10,16954),(6,16960),(5,16962),(2,16963),(17,16966),(4,16972),(0,16976),(8,16977),(4,16978),(17,16982),(3,16989),(4,16992),(2,16994),(12,16996),(8,17003),(0,17005)]
private def c2028g3 := absTableU 4 33688 c2028g3Quotes
private theorem c2028g3OK : p281.wheel.CapTable c2028g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33688 c2028g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g4Quotes : List (ℕ×ℕ) := [(0,17013),(4,17015),(8,17018),(1,17021),(19,17022),(16,17031),(2,17040),(9,17044),(9,17049),(0,17052),(1,17053),(10,17055),(13,17059),(0,17064),(1,17065),(0,17068)]
private def c2028g4 := absTableU 4 33831 c2028g4Quotes
private theorem c2028g4OK : p281.wheel.CapTable c2028g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33831 c2028g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g5Quotes : List (ℕ×ℕ) := [(17,17079),(0,17084),(5,17085),(5,17088),(9,17091),(20,17095),(2,17105),(8,17107),(5,17109),(1,17113),(1,17115),(5,17117),(1,17119),(5,17120),(2,17124),(0,17127)]
private def c2028g5 := absTableU 4 33961 c2028g5Quotes
private theorem c2028g5OK : p281.wheel.CapTable c2028g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33961 c2028g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g6Quotes : List (ℕ×ℕ) := [(24,17129),(2,17136),(1,17139),(16,17140),(6,17147),(5,17153),(2,17157),(13,17159),(0,17166),(0,17167),(1,17168),(2,17169),(7,17172),(1,17173),(0,17174),(0,17175)]
private def c2028g6 := absTableU 4 34065 c2028g6Quotes
private theorem c2028g6OK : p281.wheel.CapTable c2028g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34065 c2028g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g7Quotes : List (ℕ×ℕ) := [(0,17176),(12,17177),(16,17181),(1,17188),(0,17189),(3,17190),(0,17191),(0,17192),(28,17193),(8,17205),(7,17207),(6,17214),(2,17217),(2,17219),(15,17220),(0,17225)]
private def c2028g7 := absTableU 4 34167 c2028g7Quotes
private theorem c2028g7OK : p281.wheel.CapTable c2028g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34167 c2028g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g8Quotes : List (ℕ×ℕ) := [(0,17226),(2,17227),(2,17229),(17,17230),(2,17234),(5,17235),(7,17238),(1,17240),(8,17242),(8,17248),(8,17250),(7,17257),(4,17261),(8,17263),(3,17268),(0,17269)]
private def c2028g8 := absTableU 4 34283 c2028g8Quotes
private theorem c2028g8OK : p281.wheel.CapTable c2028g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34283 c2028g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g9Quotes : List (ℕ×ℕ) := [(6,17273),(8,17276),(0,17278),(10,17279),(2,17284),(0,17286),(22,17287),(4,17299),(14,17302),(0,17304),(5,17305),(1,17310),(8,17311),(1,17315),(8,17316),(0,17319)]
private def c2028g9 := absTableU 4 34388 c2028g9Quotes
private theorem c2028g9OK : p281.wheel.CapTable c2028g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34388 c2028g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g10Quotes : List (ℕ×ℕ) := [(2,17325),(20,17326),(8,17334),(0,17336),(4,17337),(1,17340),(0,17342),(11,17343),(13,17344),(3,17353),(11,17354),(5,17362),(0,17366),(1,17367),(9,17368),(0,17370)]
private def c2028g10 := absTableU 4 34497 c2028g10Quotes
private theorem c2028g10OK : p281.wheel.CapTable c2028g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34497 c2028g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g11Quotes : List (ℕ×ℕ) := [(0,17374),(4,17375),(1,17377),(10,17378),(10,17384),(0,17388),(4,17389),(0,17392),(8,17393),(5,17395),(1,17400),(7,17402),(0,17405),(4,17406),(4,17411),(0,17413)]
private def c2028g11 := absTableU 4 34604 c2028g11Quotes
private theorem c2028g11OK : p281.wheel.CapTable c2028g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34604 c2028g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g12Quotes : List (ℕ×ℕ) := [(2,17418),(6,17419),(3,17421),(13,17423),(17,17429),(4,17438),(0,17442),(4,17443),(4,17445),(9,17447),(0,17453),(0,17454),(2,17455),(5,17456),(4,17457),(0,17459)]
private def c2028g12 := absTableU 4 34689 c2028g12Quotes
private theorem c2028g12OK : p281.wheel.CapTable c2028g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34689 c2028g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g13Quotes : List (ℕ×ℕ) := [(0,17461),(1,17462),(14,17464),(0,17469),(14,17472),(0,17479),(6,17480),(0,17484),(7,17485),(7,17489),(5,17493),(5,17496),(0,17499),(12,17500),(1,17502),(0,17503)]
private def c2028g13 := absTableU 4 34791 c2028g13Quotes
private theorem c2028g13OK : p281.wheel.CapTable c2028g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34791 c2028g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g14Quotes : List (ℕ×ℕ) := [(0,17509),(2,17511),(0,17513),(1,17514),(7,17516),(21,17520),(9,17525),(0,17530),(9,17531),(2,17537),(7,17538),(2,17542),(9,17543),(16,17544),(0,17550),(0,17551)]
private def c2028g14 := absTableU 4 34893 c2028g14Quotes
private theorem c2028g14OK : p281.wheel.CapTable c2028g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34893 c2028g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g15Quotes : List (ℕ×ℕ) := [(6,17552),(4,17554),(13,17558),(21,17564),(0,17570),(5,17571),(2,17573),(15,17576),(4,17580),(17,17584),(3,17593),(7,17598),(3,17604),(7,17607),(7,17610),(0,17615)]
private def c2028g15 := absTableU 4 34994 c2028g15Quotes
private theorem c2028g15OK : p281.wheel.CapTable c2028g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34994 c2028g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g16Quotes : List (ℕ×ℕ) := [(11,17619),(3,17625),(8,17627),(2,17634),(10,17637),(10,17645),(1,17649),(15,17651),(0,17658),(30,17659),(1,17668),(5,17670),(2,17672),(10,17674),(12,17681),(0,17684)]
private def c2028g16 := absTableU 4 35130 c2028g16Quotes
private theorem c2028g16OK : p281.wheel.CapTable c2028g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35130 c2028g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g17Quotes : List (ℕ×ℕ) := [(2,17686),(2,17687),(2,17690),(13,17694),(5,17704),(6,17705),(11,17709),(2,17712),(47,17716),(0,17733),(0,17734),(14,17735),(2,17745),(15,17746),(13,17750),(0,17759)]
private def c2028g17 := absTableU 4 35267 c2028g17Quotes
private theorem c2028g17OK : p281.wheel.CapTable c2028g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35267 c2028g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g18Quotes : List (ℕ×ℕ) := [(17,17765),(0,17768),(11,17769),(5,17774),(1,17777),(13,17778),(3,17782),(6,17783),(26,17787),(0,17798),(4,17799),(10,17802),(3,17806),(0,17808),(9,17809),(0,17813)]
private def c2028g18 := absTableU 4 35430 c2028g18Quotes
private theorem c2028g18OK : p281.wheel.CapTable c2028g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35430 c2028g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g19Quotes : List (ℕ×ℕ) := [(13,17820),(33,17830),(0,17846),(25,17849),(4,17857),(3,17859),(20,17861),(3,17870),(2,17874),(7,17875),(0,17876),(31,17877),(10,17888),(3,17895),(5,17898),(0,17899)]
private def c2028g19 := absTableU 4 35571 c2028g19Quotes
private theorem c2028g19OK : p281.wheel.CapTable c2028g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35571 c2028g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g20Quotes : List (ℕ×ℕ) := [(63,17908),(3,17936),(2,17939),(8,17941),(8,17947),(14,17951),(8,17958),(0,17962),(1,17964),(54,17966),(26,17991),(20,18003),(0,18015),(9,18016),(3,18023),(0,18027)]
private def c2028g20 := absTableU 4 35761 c2028g20Quotes
private theorem c2028g20OK : p281.wheel.CapTable c2028g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 35761 c2028g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g21Quotes : List (ℕ×ℕ) := [(10,18029),(18,18037),(15,18048),(6,18052),(34,18054),(6,18071),(9,18075),(23,18082),(6,18088),(11,18092),(20,18097),(24,18104),(41,18117),(9,18136),(15,18139),(0,18145)]
private def c2028g21 := absTableU 4 36001 c2028g21Quotes
private theorem c2028g21OK : p281.wheel.CapTable c2028g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36001 c2028g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g22Quotes : List (ℕ×ℕ) := [(35,18151),(30,18171),(2,18188),(49,18192),(88,18210),(13,18250),(12,18258),(42,18263),(13,18286),(8,18290),(34,18295),(83,18315),(23,18352),(31,18363),(23,18377),(0,18386)]
private def c2028g22 := absTableU 4 36285 c2028g22Quotes
private theorem c2028g22OK : p281.wheel.CapTable c2028g22 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36285 c2028g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2028g23Quotes : List (ℕ×ℕ) := [(109,18391),(40,18451),(49,18469),(111,18485),(31,18549),(74,18561),(139,18592),(0,18657)]
private def c2028g23 := absTableU 4 36795 c2028g23Quotes
private theorem c2028g23OK : p281.wheel.CapTable c2028g23 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 36795 c2028g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2028 := ((((c2028g0 ++ (c2028g1 ++ c2028g2)) ++ (c2028g3 ++ (c2028g4 ++ c2028g5))) ++ ((c2028g6 ++ (c2028g7 ++ c2028g8)) ++ (c2028g9 ++ (c2028g10 ++ c2028g11)))) ++ (((c2028g12 ++ (c2028g13 ++ c2028g14)) ++ (c2028g15 ++ (c2028g16 ++ c2028g17))) ++ ((c2028g18 ++ (c2028g19 ++ c2028g20)) ++ (c2028g21 ++ (c2028g22 ++ c2028g23)))))
theorem paid2028 : PrimeHeightJob row job step2028 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2028g0OK (PhysicalCap.append c2028g1OK c2028g2OK)) (PhysicalCap.append c2028g3OK (PhysicalCap.append c2028g4OK c2028g5OK))) (PhysicalCap.append (PhysicalCap.append c2028g6OK (PhysicalCap.append c2028g7OK c2028g8OK)) (PhysicalCap.append c2028g9OK (PhysicalCap.append c2028g10OK c2028g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2028g12OK (PhysicalCap.append c2028g13OK c2028g14OK)) (PhysicalCap.append c2028g15OK (PhysicalCap.append c2028g16OK c2028g17OK))) (PhysicalCap.append (PhysicalCap.append c2028g18OK (PhysicalCap.append c2028g19OK c2028g20OK)) (PhysicalCap.append c2028g21OK (PhysicalCap.append c2028g22OK c2028g23OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2028 rfl (by decide +kernel) (by decide +kernel)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1273229727563000000 229955000000 754615490000000
private def c2030g0Quotes : List (ℕ×ℕ) := [(65,15523),(35,15550),(27,15569),(30,15584),(39,15597),(22,15616),(34,15627),(12,15643),(16,15652),(7,15659),(14,15663),(34,15671),(0,15687),(15,15688),(10,15692),(0,15699)]
private def c2030g0 := absTableU 4 30646 c2030g0Quotes
private theorem c2030g0OK : p281.wheel.CapTable c2030g0 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 30646 c2030g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g1Quotes : List (ℕ×ℕ) := [(14,15710),(17,15713),(12,15727),(0,15730),(17,15731),(34,15744),(12,15756),(4,15765),(11,15767),(10,15769),(9,15778),(31,15783),(0,15798),(5,15799),(15,15802),(0,15804)]
private def c2030g1 := absTableU 4 31040 c2030g1Quotes
private theorem c2030g1OK : p281.wheel.CapTable c2030g1 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31040 c2030g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g2Quotes : List (ℕ×ℕ) := [(4,15808),(1,15810),(19,15811),(13,15821),(7,15827),(2,15833),(20,15834),(12,15840),(4,15849),(6,15851),(5,15857),(25,15861),(2,15869),(2,15872),(2,15874),(0,15877)]
private def c2030g2 := absTableU 4 31253 c2030g2Quotes
private theorem c2030g2OK : p281.wheel.CapTable c2030g2 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31253 c2030g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g3Quotes : List (ℕ×ℕ) := [(21,15879),(4,15894),(0,15899),(0,15901),(24,15903),(0,15910),(0,15911),(13,15912),(0,15918),(7,15919),(15,15923),(19,15929),(15,15936),(0,15941),(0,15942),(0,15943)]
private def c2030g3 := absTableU 4 31400 c2030g3Quotes
private theorem c2030g3OK : p281.wheel.CapTable c2030g3 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31400 c2030g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g4Quotes : List (ℕ×ℕ) := [(0,15946),(2,15947),(8,15949),(11,15954),(4,15959),(3,15961),(8,15963),(9,15968),(14,15972),(1,15980),(17,15981),(14,15990),(1,15994),(1,15995),(1,15996),(0,15997)]
private def c2030g4 := absTableU 4 31541 c2030g4Quotes
private theorem c2030g4OK : p281.wheel.CapTable c2030g4 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31541 c2030g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g5Quotes : List (ℕ×ℕ) := [(6,16002),(5,16008),(10,16010),(0,16018),(1,16019),(0,16020),(3,16021),(5,16024),(14,16027),(4,16034),(0,16035),(14,16036),(3,16040),(3,16043),(10,16044),(0,16049)]
private def c2030g5 := absTableU 4 31658 c2030g5Quotes
private theorem c2030g5OK : p281.wheel.CapTable c2030g5 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31658 c2030g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g6Quotes : List (ℕ×ℕ) := [(1,16051),(10,16054),(1,16058),(11,16059),(2,16064),(2,16066),(17,16069),(1,16076),(0,16078),(9,16079),(1,16082),(7,16083),(0,16091),(5,16092),(5,16094),(0,16098)]
private def c2030g6 := absTableU 4 31764 c2030g6Quotes
private theorem c2030g6OK : p281.wheel.CapTable c2030g6 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31764 c2030g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g7Quotes : List (ℕ×ℕ) := [(10,16099),(0,16105),(2,16106),(14,16107),(3,16112),(1,16114),(2,16115),(3,16118),(14,16121),(3,16124),(6,16127),(1,16131),(8,16134),(1,16136),(1,16137),(0,16140)]
private def c2030g7 := absTableU 4 31853 c2030g7Quotes
private theorem c2030g7OK : p281.wheel.CapTable c2030g7 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31853 c2030g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g8Quotes : List (ℕ×ℕ) := [(1,16143),(10,16145),(5,16147),(2,16149),(7,16150),(7,16152),(2,16157),(3,16159),(0,16161),(11,16162),(11,16167),(3,16171),(2,16173),(2,16175),(2,16177),(0,16178)]
private def c2030g8 := absTableU 4 31943 c2030g8Quotes
private theorem c2030g8OK : p281.wheel.CapTable c2030g8 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 31943 c2030g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g9Quotes : List (ℕ×ℕ) := [(12,16184),(4,16187),(7,16188),(10,16190),(7,16196),(5,16200),(0,16201),(10,16202),(2,16204),(9,16208),(26,16213),(1,16221),(5,16223),(1,16227),(1,16229),(0,16230)]
private def c2030g9 := absTableU 4 32037 c2030g9Quotes
private theorem c2030g9OK : p281.wheel.CapTable c2030g9 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32037 c2030g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g10Quotes : List (ℕ×ℕ) := [(10,16234),(0,16236),(1,16237),(7,16238),(0,16242),(6,16243),(8,16248),(5,16251),(4,16253),(2,16257),(6,16258),(0,16263),(1,16265),(0,16267),(13,16269),(0,16270)]
private def c2030g10 := absTableU 4 32157 c2030g10Quotes
private theorem c2030g10OK : p281.wheel.CapTable c2030g10 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32157 c2030g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g11Quotes : List (ℕ×ℕ) := [(4,16276),(0,16279),(0,16280),(13,16282),(5,16289),(14,16292),(15,16298),(0,16303),(0,16304),(3,16305),(9,16307),(1,16314),(14,16315),(3,16319),(0,16323),(0,16324)]
private def c2030g11 := absTableU 4 32253 c2030g11Quotes
private theorem c2030g11OK : p281.wheel.CapTable c2030g11 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32253 c2030g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g12Quotes : List (ℕ×ℕ) := [(0,16327),(3,16328),(13,16329),(2,16334),(4,16336),(25,16340),(7,16353),(0,16356),(0,16357),(8,16358),(12,16361),(22,16365),(0,16376),(2,16377),(17,16378),(0,16389)]
private def c2030g12 := absTableU 4 32354 c2030g12Quotes
private theorem c2030g12OK : p281.wheel.CapTable c2030g12 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32354 c2030g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g13Quotes : List (ℕ×ℕ) := [(0,16391),(8,16392),(2,16395),(5,16398),(20,16401),(0,16407),(0,16408),(0,16409),(5,16410),(21,16413),(13,16425),(0,16431),(30,16432),(15,16441),(9,16452),(0,16455)]
private def c2030g13 := absTableU 4 32492 c2030g13Quotes
private theorem c2030g13OK : p281.wheel.CapTable c2030g13 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32492 c2030g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g14Quotes : List (ℕ×ℕ) := [(3,16459),(0,16463),(2,16464),(2,16466),(0,16468),(2,16469),(2,16471),(0,16472),(1,16473),(11,16474),(10,16480),(39,16483),(2,16503),(0,16507),(8,16508),(0,16514)]
private def c2030g14 := absTableU 4 32644 c2030g14Quotes
private theorem c2030g14OK : p281.wheel.CapTable c2030g14 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32644 c2030g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g15Quotes : List (ℕ×ℕ) := [(0,16515),(12,16516),(16,16519),(22,16525),(6,16531),(10,16533),(8,16541),(3,16546),(13,16547),(0,16556),(15,16557),(28,16564),(24,16573),(11,16579),(0,16586),(0,16587)]
private def c2030g15 := absTableU 4 32742 c2030g15Quotes
private theorem c2030g15OK : p281.wheel.CapTable c2030g15 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32742 c2030g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g16Quotes : List (ℕ×ℕ) := [(13,16593),(9,16602),(3,16606),(4,16607),(2,16608),(34,16611),(11,16621),(4,16626),(19,16628),(5,16639),(4,16645),(0,16649),(30,16650),(5,16663),(16,16669),(0,16678)]
private def c2030g16 := absTableU 4 32937 c2030g16Quotes
private theorem c2030g16OK : p281.wheel.CapTable c2030g16 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 32937 c2030g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g17Quotes : List (ℕ×ℕ) := [(2,16685),(15,16686),(14,16696),(26,16699),(12,16711),(3,16718),(15,16720),(5,16731),(23,16733),(5,16746),(4,16748),(17,16751),(30,16758),(6,16770),(18,16776),(0,16784)]
private def c2030g17 := absTableU 4 33125 c2030g17Quotes
private theorem c2030g17OK : p281.wheel.CapTable c2030g17 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33125 c2030g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g18Quotes : List (ℕ×ℕ) := [(17,16786),(7,16797),(41,16801),(0,16818),(3,16819),(12,16821),(5,16826),(27,16831),(10,16842),(45,16844),(13,16863),(5,16871),(6,16878),(4,16881),(27,16884),(0,16900)]
private def c2030g18 := absTableU 4 33340 c2030g18Quotes
private theorem c2030g18OK : p281.wheel.CapTable c2030g18 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33340 c2030g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g19Quotes : List (ℕ×ℕ) := [(7,16911),(4,16915),(11,16917),(69,16923),(30,16955),(12,16968),(25,16972),(6,16984),(43,16986),(49,17007),(14,17026),(11,17035),(38,17043),(13,17061),(17,17069),(0,17076)]
private def c2030g19 := absTableU 4 33594 c2030g19Quotes
private theorem c2030g19OK : p281.wheel.CapTable c2030g19 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 33594 c2030g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g20Quotes : List (ℕ×ℕ) := [(14,17106),(14,17112),(10,17121),(59,17129),(11,17157),(29,17161),(64,17176),(3,17202),(45,17205),(64,17225),(15,17251),(74,17262),(7,17297),(30,17300),(176,17314),(0,17399)]
private def c2030g20 := absTableU 4 34024 c2030g20Quotes
private theorem c2030g20OK : p281.wheel.CapTable c2030g20 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34024 c2030g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
private def c2030g21Quotes : List (ℕ×ℕ) := [(0,17426)]
private def c2030g21 := absTableU 4 34706 c2030g21Quotes
private theorem c2030g21OK : p281.wheel.CapTable c2030g21 :=
  QuotientTable.certify_fast p281 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book281 34706 c2030g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered281 (by decide +kernel)
def box2030 := ((((c2030g0 ++ c2030g1) ++ (c2030g2 ++ (c2030g3 ++ c2030g4))) ++ ((c2030g5 ++ (c2030g6 ++ c2030g7)) ++ (c2030g8 ++ (c2030g9 ++ c2030g10)))) ++ (((c2030g11 ++ c2030g12) ++ (c2030g13 ++ (c2030g14 ++ c2030g15))) ++ ((c2030g16 ++ (c2030g17 ++ c2030g18)) ++ (c2030g19 ++ (c2030g20 ++ c2030g21)))))
theorem paid2030 : PrimeHeightJob row job step2030 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2030g0OK c2030g1OK) (PhysicalCap.append c2030g2OK (PhysicalCap.append c2030g3OK c2030g4OK))) (PhysicalCap.append (PhysicalCap.append c2030g5OK (PhysicalCap.append c2030g6OK c2030g7OK)) (PhysicalCap.append c2030g8OK (PhysicalCap.append c2030g9OK c2030g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2030g11OK c2030g12OK) (PhysicalCap.append c2030g13OK (PhysicalCap.append c2030g14OK c2030g15OK))) (PhysicalCap.append (PhysicalCap.append c2030g16OK (PhysicalCap.append c2030g17OK c2030g18OK)) (PhysicalCap.append c2030g19OK (PhysicalCap.append c2030g20OK c2030g21OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2030 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2030
end ClosedCusp.SmallWheel217
