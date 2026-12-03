import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1262971215077000000 232637000000 754046474000000
private def c2032g0Quotes : List (ℕ×ℕ) := [(99,13745),(71,13767),(37,13786),(64,13792),(33,13807),(19,13820),(13,13827),(38,13833),(7,13842),(9,13846),(30,13850),(56,13856),(0,13865),(8,13866),(11,13868),(0,13869)]
private def c2032g0 := absTableU 2 54055 c2032g0Quotes
private theorem c2032g0OK : p271.wheel.CapTable c2032g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54055 c2032g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g1Quotes : List (ℕ×ℕ) := [(22,13882),(5,13887),(8,13889),(29,13891),(53,13898),(2,13909),(6,13910),(4,13911),(11,13915),(24,13919),(32,13926),(16,13932),(0,13938),(40,13939),(3,13948),(0,13950)]
private def c2032g1 := absTableU 2 54616 c2032g1Quotes
private theorem c2032g1OK : p271.wheel.CapTable c2032g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54616 c2032g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g2Quotes : List (ℕ×ℕ) := [(22,13951),(22,13954),(23,13960),(0,13963),(3,13964),(26,13966),(28,13972),(11,13978),(10,13982),(2,13986),(20,13987),(5,13993),(14,13994),(3,13999),(14,14001),(0,14006)]
private def c2032g2 := absTableU 2 54893 c2032g2Quotes
private theorem c2032g2OK : p271.wheel.CapTable c2032g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54893 c2032g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g3Quotes : List (ℕ×ℕ) := [(7,14008),(11,14011),(7,14014),(8,14016),(39,14018),(5,14023),(15,14024),(1,14027),(14,14028),(8,14030),(15,14033),(33,14034),(34,14043),(5,14047),(19,14049),(0,14057)]
private def c2032g3 := absTableU 2 55135 c2032g3Quotes
private theorem c2032g3OK : p271.wheel.CapTable c2032g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55135 c2032g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g4Quotes : List (ℕ×ℕ) := [(2,14059),(8,14060),(14,14062),(11,14066),(33,14069),(22,14076),(23,14081),(3,14084),(8,14086),(5,14089),(19,14091),(17,14095),(30,14098),(1,14103),(2,14104),(0,14105)]
private def c2032g4 := absTableU 2 55374 c2032g4Quotes
private theorem c2032g4OK : p271.wheel.CapTable c2032g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55374 c2032g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g5Quotes : List (ℕ×ℕ) := [(1,14116),(25,14118),(6,14124),(1,14126),(11,14128),(21,14131),(24,14135),(0,14143),(7,14144),(36,14146),(5,14151),(1,14152),(14,14153),(30,14156),(23,14160),(0,14166)]
private def c2032g5 := absTableU 2 55644 c2032g5Quotes
private theorem c2032g5OK : p271.wheel.CapTable c2032g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55644 c2032g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g6Quotes : List (ℕ×ℕ) := [(19,14168),(28,14172),(26,14181),(23,14187),(8,14192),(1,14195),(5,14196),(6,14197),(5,14198),(6,14201),(36,14203),(12,14213),(5,14216),(9,14219),(16,14221),(0,14224)]
private def c2032g6 := absTableU 2 55871 c2032g6Quotes
private theorem c2032g6OK : p271.wheel.CapTable c2032g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55871 c2032g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g7Quotes : List (ℕ×ℕ) := [(35,14228),(1,14233),(0,14234),(13,14235),(21,14240),(1,14243),(13,14245),(10,14248),(6,14251),(2,14252),(9,14253),(3,14258),(4,14259),(26,14261),(8,14265),(0,14268)]
private def c2032g7 := absTableU 2 56104 c2032g7Quotes
private theorem c2032g7OK : p271.wheel.CapTable c2032g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56104 c2032g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g8Quotes : List (ℕ×ℕ) := [(2,14271),(7,14272),(0,14274),(14,14275),(3,14279),(1,14281),(14,14283),(0,14287),(3,14288),(16,14290),(4,14291),(2,14293),(12,14296),(14,14300),(2,14303),(0,14304)]
private def c2032g8 := absTableU 2 56295 c2032g8Quotes
private theorem c2032g8OK : p271.wheel.CapTable c2032g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56295 c2032g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g9Quotes : List (ℕ×ℕ) := [(21,14311),(9,14313),(6,14315),(2,14317),(6,14319),(20,14320),(13,14324),(0,14327),(0,14328),(18,14330),(14,14337),(6,14339),(2,14341),(1,14342),(5,14343),(0,14345)]
private def c2032g9 := absTableU 2 56436 c2032g9Quotes
private theorem c2032g9OK : p271.wheel.CapTable c2032g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56436 c2032g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g10Quotes : List (ℕ×ℕ) := [(5,14348),(13,14349),(0,14350),(19,14351),(0,14352),(12,14353),(0,14356),(40,14357),(2,14365),(6,14366),(5,14369),(9,14371),(2,14373),(3,14374),(28,14375),(0,14377)]
private def c2032g10 := absTableU 2 56578 c2032g10Quotes
private theorem c2032g10OK : p271.wheel.CapTable c2032g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56578 c2032g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g11Quotes : List (ℕ×ℕ) := [(7,14378),(17,14381),(9,14386),(1,14387),(13,14388),(1,14391),(14,14392),(11,14398),(23,14399),(5,14406),(32,14408),(9,14414),(13,14415),(20,14419),(2,14426),(0,14427)]
private def c2032g11 := absTableU 2 56739 c2032g11Quotes
private theorem c2032g11OK : p271.wheel.CapTable c2032g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56739 c2032g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g12Quotes : List (ℕ×ℕ) := [(11,14429),(6,14433),(4,14435),(29,14437),(4,14441),(10,14443),(7,14445),(0,14446),(2,14447),(20,14450),(25,14453),(0,14456),(13,14457),(2,14460),(3,14461),(0,14462)]
private def c2032g12 := absTableU 2 56949 c2032g12Quotes
private theorem c2032g12OK : p271.wheel.CapTable c2032g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56949 c2032g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g13Quotes : List (ℕ×ℕ) := [(7,14463),(28,14466),(23,14472),(13,14476),(1,14479),(25,14480),(11,14486),(5,14488),(20,14490),(4,14499),(0,14500),(2,14502),(1,14503),(6,14504),(13,14505),(0,14508)]
private def c2032g13 := absTableU 2 57108 c2032g13Quotes
private theorem c2032g13OK : p271.wheel.CapTable c2032g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 57108 c2032g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g14Quotes : List (ℕ×ℕ) := [(17,14515),(24,14519),(9,14525),(9,14531),(4,14535),(10,14536),(8,14537),(34,14540),(34,14543),(3,14552),(4,14554),(4,14555),(2,14556),(6,14557),(7,14558),(0,14562)]
private def c2032g14 := absTableU 2 57308 c2032g14Quotes
private theorem c2032g14OK : p271.wheel.CapTable c2032g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 57308 c2032g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g15Quotes : List (ℕ×ℕ) := [(52,14565),(19,14572),(5,14576),(3,14579),(1,14580),(14,14581),(1,14582),(32,14584),(19,14589),(47,14595),(11,14604),(16,14608),(15,14613),(4,14616),(9,14620),(0,14623)]
private def c2032g15 := absTableU 2 57503 c2032g15Quotes
private theorem c2032g15OK : p271.wheel.CapTable c2032g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 57503 c2032g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g16Quotes : List (ℕ×ℕ) := [(0,14628),(44,14629),(16,14637),(27,14641),(24,14646),(36,14653),(7,14661),(11,14663),(4,14667),(29,14669),(6,14676),(33,14679),(17,14688),(12,14690),(20,14694),(0,14697)]
private def c2032g16 := absTableU 2 57795 c2032g16Quotes
private theorem c2032g16OK : p271.wheel.CapTable c2032g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 57795 c2032g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g17Quotes : List (ℕ×ℕ) := [(11,14702),(15,14706),(1,14707),(0,14708),(14,14710),(2,14713),(19,14714),(80,14721),(42,14735),(22,14743),(2,14749),(0,14751),(10,14754),(9,14758),(1,14760),(0,14761)]
private def c2032g17 := absTableU 2 58107 c2032g17Quotes
private theorem c2032g17OK : p271.wheel.CapTable c2032g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 58107 c2032g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g18Quotes : List (ℕ×ℕ) := [(2,14764),(21,14766),(4,14772),(49,14774),(2,14782),(19,14784),(30,14792),(55,14795),(37,14809),(16,14815),(20,14819),(2,14827),(37,14828),(3,14836),(10,14838),(0,14841)]
private def c2032g18 := absTableU 2 58355 c2032g18Quotes
private theorem c2032g18OK : p271.wheel.CapTable c2032g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 58355 c2032g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g19Quotes : List (ℕ×ℕ) := [(4,14859),(20,14860),(35,14865),(1,14873),(32,14874),(21,14880),(3,14886),(21,14887),(57,14895),(11,14905),(20,14906),(31,14911),(11,14917),(29,14923),(15,14929),(0,14933)]
private def c2032g19 := absTableU 2 58775 c2032g19Quotes
private theorem c2032g19OK : p271.wheel.CapTable c2032g19 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 58775 c2032g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g20Quotes : List (ℕ×ℕ) := [(70,14937),(4,14957),(2,14959),(51,14960),(59,14971),(34,14985),(9,14991),(5,14992),(10,14994),(29,14999),(17,15009),(98,15011),(15,15032),(55,15038),(0,15053),(0,15054)]
private def c2032g20 := absTableU 2 59120 c2032g20Quotes
private theorem c2032g20OK : p271.wheel.CapTable c2032g20 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 59120 c2032g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g21Quotes : List (ℕ×ℕ) := [(17,15055),(67,15060),(44,15068),(134,15081),(0,15115),(18,15116),(10,15124),(8,15125),(26,15127),(54,15136),(94,15145),(72,15165),(78,15186),(0,15199),(6,15200),(0,15203)]
private def c2032g21 := absTableU 2 59602 c2032g21Quotes
private theorem c2032g21OK : p271.wheel.CapTable c2032g21 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 59602 c2032g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2032g22Quotes : List (ℕ×ℕ) := [(72,15243),(84,15260),(48,15275),(183,15284),(77,15336),(128,15353),(200,15387),(0,15425)]
private def c2032g22 := absTableU 2 60386 c2032g22Quotes
private theorem c2032g22OK : p271.wheel.CapTable c2032g22 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 60386 c2032g22Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2032 := ((((c2032g0 ++ c2032g1) ++ (c2032g2 ++ (c2032g3 ++ c2032g4))) ++ ((c2032g5 ++ (c2032g6 ++ c2032g7)) ++ (c2032g8 ++ (c2032g9 ++ c2032g10)))) ++ (((c2032g11 ++ (c2032g12 ++ c2032g13)) ++ (c2032g14 ++ (c2032g15 ++ c2032g16))) ++ ((c2032g17 ++ (c2032g18 ++ c2032g19)) ++ (c2032g20 ++ (c2032g21 ++ c2032g22)))))
theorem paid2032 : PrimeHeightJob row job step2032 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2032g0OK c2032g1OK) (PhysicalCap.append c2032g2OK (PhysicalCap.append c2032g3OK c2032g4OK))) (PhysicalCap.append (PhysicalCap.append c2032g5OK (PhysicalCap.append c2032g6OK c2032g7OK)) (PhysicalCap.append c2032g8OK (PhysicalCap.append c2032g9OK c2032g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2032g11OK (PhysicalCap.append c2032g12OK c2032g13OK)) (PhysicalCap.append c2032g14OK (PhysicalCap.append c2032g15OK c2032g16OK))) (PhysicalCap.append (PhysicalCap.append c2032g17OK (PhysicalCap.append c2032g18OK c2032g19OK)) (PhysicalCap.append c2032g20OK (PhysicalCap.append c2032g21OK c2032g22OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1259854126337000000 232111000000 753478317000000
private def c2034g0Quotes : List (ℕ×ℕ) := [(105,12842),(67,12864),(41,12880),(66,12891),(68,12905),(11,12918),(53,12919),(50,12933),(34,12946),(4,12956),(33,12957),(30,12967),(16,12976),(57,12982),(14,12994),(0,12999)]
private def c2034g0 := absTableU 2 50262 c2034g0Quotes
private theorem c2034g0OK : p271.wheel.CapTable c2034g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 50262 c2034g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g1Quotes : List (ℕ×ℕ) := [(2,13003),(46,13004),(84,13015),(6,13028),(2,13030),(7,13031),(8,13033),(102,13036),(10,13057),(36,13061),(7,13065),(6,13068),(4,13071),(39,13075),(38,13087),(0,13097)]
private def c2034g1 := absTableU 2 50943 c2034g1Quotes
private theorem c2034g1OK : p271.wheel.CapTable c2034g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 50943 c2034g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g2Quotes : List (ℕ×ℕ) := [(10,13099),(25,13103),(15,13110),(9,13113),(9,13115),(11,13118),(0,13123),(52,13124),(7,13130),(10,13132),(28,13135),(3,13144),(11,13146),(32,13149),(7,13153),(0,13156)]
private def c2034g2 := absTableU 2 51368 c2034g2Quotes
private theorem c2034g2OK : p271.wheel.CapTable c2034g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 51368 c2034g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g3Quotes : List (ℕ×ℕ) := [(17,13162),(14,13168),(1,13172),(21,13173),(14,13176),(24,13183),(1,13188),(53,13189),(0,13200),(7,13201),(7,13205),(6,13206),(3,13208),(10,13210),(2,13211),(0,13212)]
private def c2034g3 := absTableU 2 51633 c2034g3Quotes
private theorem c2034g3OK : p271.wheel.CapTable c2034g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 51633 c2034g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g4Quotes : List (ℕ×ℕ) := [(27,13219),(11,13222),(5,13227),(6,13229),(28,13231),(12,13242),(16,13245),(20,13246),(1,13250),(0,13252),(11,13253),(2,13256),(17,13257),(29,13260),(17,13266),(0,13270)]
private def c2034g4 := absTableU 2 51848 c2034g4Quotes
private theorem c2034g4OK : p271.wheel.CapTable c2034g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 51848 c2034g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g5Quotes : List (ℕ×ℕ) := [(7,13272),(9,13273),(1,13278),(18,13279),(23,13282),(13,13288),(2,13290),(4,13291),(13,13293),(13,13294),(4,13297),(3,13298),(10,13300),(13,13305),(3,13307),(0,13309)]
private def c2034g5 := absTableU 2 52068 c2034g5Quotes
private theorem c2034g5OK : p271.wheel.CapTable c2034g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52068 c2034g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g6Quotes : List (ℕ×ℕ) := [(0,13314),(12,13315),(9,13316),(5,13317),(24,13318),(1,13323),(3,13324),(14,13325),(47,13328),(4,13335),(6,13338),(8,13339),(14,13341),(8,13344),(16,13347),(0,13354)]
private def c2034g6 := absTableU 2 52239 c2034g6Quotes
private theorem c2034g6OK : p271.wheel.CapTable c2034g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52239 c2034g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g7Quotes : List (ℕ×ℕ) := [(0,13357),(8,13358),(11,13361),(8,13366),(2,13371),(1,13372),(2,13373),(29,13374),(10,13376),(27,13379),(0,13384),(2,13385),(1,13386),(24,13387),(6,13390),(0,13391)]
private def c2034g7 := absTableU 2 52437 c2034g7Quotes
private theorem c2034g7OK : p271.wheel.CapTable c2034g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52437 c2034g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g8Quotes : List (ℕ×ℕ) := [(12,13394),(13,13397),(2,13400),(6,13402),(13,13405),(5,13406),(6,13407),(20,13410),(13,13418),(3,13419),(7,13422),(5,13424),(0,13425),(28,13426),(0,13431),(0,13432)]
private def c2034g8 := absTableU 2 52593 c2034g8Quotes
private theorem c2034g8OK : p271.wheel.CapTable c2034g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52593 c2034g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g9Quotes : List (ℕ×ℕ) := [(2,13438),(33,13440),(3,13444),(5,13445),(3,13448),(0,13450),(2,13451),(4,13452),(5,13454),(0,13456),(4,13457),(32,13459),(11,13462),(19,13463),(0,13465),(0,13466)]
private def c2034g9 := absTableU 2 52756 c2034g9Quotes
private theorem c2034g9OK : p271.wheel.CapTable c2034g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52756 c2034g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g10Quotes : List (ℕ×ℕ) := [(12,13471),(17,13472),(29,13476),(17,13482),(2,13483),(7,13484),(1,13487),(27,13488),(27,13493),(7,13497),(11,13500),(4,13502),(16,13503),(16,13506),(18,13507),(0,13511)]
private def c2034g10 := absTableU 2 52908 c2034g10Quotes
private theorem c2034g10OK : p271.wheel.CapTable c2034g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 52908 c2034g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g11Quotes : List (ℕ×ℕ) := [(1,13513),(48,13514),(9,13527),(0,13530),(1,13532),(5,13533),(3,13537),(17,13539),(2,13541),(24,13542),(0,13547),(14,13548),(55,13553),(7,13563),(4,13568),(0,13569)]
private def c2034g11 := absTableU 2 53136 c2034g11Quotes
private theorem c2034g11OK : p271.wheel.CapTable c2034g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 53136 c2034g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g12Quotes : List (ℕ×ℕ) := [(3,13575),(4,13577),(34,13579),(9,13584),(11,13587),(6,13590),(20,13591),(7,13594),(8,13598),(7,13599),(9,13600),(11,13603),(14,13604),(47,13608),(8,13619),(0,13623)]
private def c2034g12 := absTableU 2 53361 c2034g12Quotes
private theorem c2034g12OK : p271.wheel.CapTable c2034g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 53361 c2034g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g13Quotes : List (ℕ×ℕ) := [(16,13624),(2,13626),(17,13627),(20,13630),(2,13635),(5,13636),(12,13640),(5,13643),(31,13646),(29,13653),(32,13662),(2,13668),(11,13670),(0,13673),(8,13674),(0,13676)]
private def c2034g13 := absTableU 2 53578 c2034g13Quotes
private theorem c2034g13OK : p271.wheel.CapTable c2034g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 53578 c2034g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g14Quotes : List (ℕ×ℕ) := [(6,13683),(4,13684),(1,13686),(35,13687),(2,13694),(48,13697),(20,13707),(4,13712),(14,13716),(8,13718),(3,13720),(16,13722),(3,13727),(4,13729),(0,13730),(0,13731)]
private def c2034g14 := absTableU 2 53818 c2034g14Quotes
private theorem c2034g14OK : p271.wheel.CapTable c2034g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 53818 c2034g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g15Quotes : List (ℕ×ℕ) := [(16,13743),(12,13747),(23,13751),(23,13756),(23,13762),(11,13765),(12,13769),(1,13772),(14,13773),(32,13777),(34,13785),(12,13790),(34,13794),(2,13799),(6,13800),(0,13803)]
private def c2034g15 := absTableU 2 54046 c2034g15Quotes
private theorem c2034g15OK : p271.wheel.CapTable c2034g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54046 c2034g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g16Quotes : List (ℕ×ℕ) := [(8,13807),(8,13809),(12,13812),(2,13814),(2,13816),(20,13818),(13,13825),(28,13832),(11,13837),(3,13842),(3,13845),(4,13846),(83,13848),(9,13864),(20,13866),(0,13869)]
private def c2034g16 := absTableU 2 54324 c2034g16Quotes
private theorem c2034g16OK : p271.wheel.CapTable c2034g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54324 c2034g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g17Quotes : List (ℕ×ℕ) := [(14,13871),(5,13874),(2,13877),(8,13878),(24,13879),(7,13884),(2,13887),(38,13888),(9,13896),(46,13901),(9,13909),(5,13911),(13,13916),(29,13921),(24,13930),(0,13932)]
private def c2034g17 := absTableU 2 54573 c2034g17Quotes
private theorem c2034g17OK : p271.wheel.CapTable c2034g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54573 c2034g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g18Quotes : List (ℕ×ℕ) := [(13,13936),(40,13943),(34,13951),(4,13957),(6,13959),(26,13961),(5,13965),(21,13969),(4,13972),(50,13973),(16,13988),(27,13991),(14,14001),(31,14006),(8,14011),(0,14013)]
private def c2034g18 := absTableU 2 54838 c2034g18Quotes
private theorem c2034g18OK : p271.wheel.CapTable c2034g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 54838 c2034g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g19Quotes : List (ℕ×ℕ) := [(24,14023),(19,14029),(42,14032),(12,14041),(51,14044),(45,14053),(29,14067),(5,14072),(2,14076),(80,14077),(16,14094),(14,14097),(15,14100),(109,14103),(2,14129),(0,14130)]
private def c2034g19 := absTableU 2 55212 c2034g19Quotes
private theorem c2034g19OK : p271.wheel.CapTable c2034g19 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55212 c2034g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g20Quotes : List (ℕ×ℕ) := [(27,14133),(33,14139),(90,14148),(38,14163),(79,14172),(44,14192),(18,14205),(117,14209),(93,14237),(62,14263),(33,14276),(115,14288),(74,14314),(142,14334),(169,14366),(0,14407)]
private def c2034g20 := absTableU 2 55699 c2034g20Quotes
private theorem c2034g20OK : p271.wheel.CapTable c2034g20 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 55699 c2034g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2034g21Quotes : List (ℕ×ℕ) := [(0,14411)]
private def c2034g21 := absTableU 2 56864 c2034g21Quotes
private theorem c2034g21OK : p271.wheel.CapTable c2034g21 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 56864 c2034g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2034 := ((((c2034g0 ++ c2034g1) ++ (c2034g2 ++ (c2034g3 ++ c2034g4))) ++ ((c2034g5 ++ (c2034g6 ++ c2034g7)) ++ (c2034g8 ++ (c2034g9 ++ c2034g10)))) ++ (((c2034g11 ++ c2034g12) ++ (c2034g13 ++ (c2034g14 ++ c2034g15))) ++ ((c2034g16 ++ (c2034g17 ++ c2034g18)) ++ (c2034g19 ++ (c2034g20 ++ c2034g21)))))
theorem paid2034 : PrimeHeightJob row job step2034 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2034g0OK c2034g1OK) (PhysicalCap.append c2034g2OK (PhysicalCap.append c2034g3OK c2034g4OK))) (PhysicalCap.append (PhysicalCap.append c2034g5OK (PhysicalCap.append c2034g6OK c2034g7OK)) (PhysicalCap.append c2034g8OK (PhysicalCap.append c2034g9OK c2034g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2034g11OK c2034g12OK) (PhysicalCap.append c2034g13OK (PhysicalCap.append c2034g14OK c2034g15OK))) (PhysicalCap.append (PhysicalCap.append c2034g16OK (PhysicalCap.append c2034g17OK c2034g18OK)) (PhysicalCap.append c2034g19OK (PhysicalCap.append c2034g20OK c2034g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1257812841498000000 231587000000 752911015000000
private def c2036g0Quotes : List (ℕ×ℕ) := [(100,12008),(69,12029),(42,12044),(46,12055),(37,12070),(24,12079),(41,12084),(10,12093),(57,12099),(16,12113),(12,12114),(7,12119),(68,12120),(17,12135),(2,12141),(0,12142)]
private def c2036g0 := absTableU 2 46729 c2036g0Quotes
private theorem c2036g0OK : p271.wheel.CapTable c2036g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46729 c2036g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g1Quotes : List (ℕ×ℕ) := [(4,12148),(29,12150),(38,12158),(18,12167),(32,12172),(4,12182),(24,12184),(38,12186),(1,12195),(35,12197),(1,12208),(25,12209),(36,12214),(1,12221),(20,12222),(0,12228)]
private def c2036g1 := absTableU 2 47335 c2036g1Quotes
private theorem c2036g1OK : p271.wheel.CapTable c2036g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47335 c2036g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g2Quotes : List (ℕ×ℕ) := [(20,12229),(34,12235),(32,12241),(2,12246),(2,12247),(0,12249),(25,12250),(30,12257),(11,12262),(46,12264),(2,12275),(3,12276),(29,12278),(7,12287),(11,12290),(0,12292)]
private def c2036g2 := absTableU 2 47659 c2036g2Quotes
private theorem c2036g2OK : p271.wheel.CapTable c2036g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47659 c2036g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g3Quotes : List (ℕ×ℕ) := [(44,12293),(8,12298),(5,12301),(13,12306),(1,12310),(66,12311),(10,12325),(6,12329),(0,12330),(28,12331),(3,12336),(13,12338),(11,12341),(3,12344),(7,12345),(0,12348)]
private def c2036g3 := absTableU 2 47929 c2036g3Quotes
private theorem c2036g3OK : p271.wheel.CapTable c2036g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47929 c2036g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g4Quotes : List (ℕ×ℕ) := [(20,12349),(73,12350),(4,12366),(2,12370),(29,12372),(15,12376),(18,12381),(1,12387),(7,12389),(18,12392),(15,12398),(3,12402),(18,12403),(16,12408),(15,12414),(0,12416)]
private def c2036g4 := absTableU 2 48170 c2036g4Quotes
private theorem c2036g4OK : p271.wheel.CapTable c2036g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48170 c2036g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g5Quotes : List (ℕ×ℕ) := [(14,12422),(1,12424),(37,12425),(2,12428),(1,12430),(2,12431),(3,12433),(4,12435),(9,12437),(4,12439),(0,12442),(1,12444),(8,12445),(22,12448),(17,12452),(0,12455)]
private def c2036g5 := absTableU 2 48468 c2036g5Quotes
private theorem c2036g5OK : p271.wheel.CapTable c2036g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48468 c2036g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g6Quotes : List (ℕ×ℕ) := [(5,12460),(9,12464),(8,12466),(0,12469),(7,12470),(2,12473),(1,12474),(26,12475),(8,12480),(9,12483),(8,12484),(7,12486),(2,12487),(12,12489),(40,12493),(0,12499)]
private def c2036g6 := absTableU 2 48636 c2036g6Quotes
private theorem c2036g6OK : p271.wheel.CapTable c2036g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48636 c2036g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g7Quotes : List (ℕ×ℕ) := [(1,12500),(13,12501),(9,12504),(8,12507),(3,12508),(14,12510),(4,12512),(14,12514),(1,12518),(24,12519),(0,12525),(2,12526),(16,12528),(0,12533),(4,12534),(0,12536)]
private def c2036g7 := absTableU 2 48796 c2036g7Quotes
private theorem c2036g7OK : p271.wheel.CapTable c2036g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48796 c2036g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g8Quotes : List (ℕ×ℕ) := [(4,12539),(14,12540),(14,12544),(34,12546),(9,12549),(32,12551),(5,12557),(6,12558),(7,12561),(2,12562),(10,12564),(9,12567),(7,12571),(2,12572),(19,12573),(0,12577)]
private def c2036g8 := absTableU 2 48926 c2036g8Quotes
private theorem c2036g8OK : p271.wheel.CapTable c2036g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48926 c2036g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g9Quotes : List (ℕ×ℕ) := [(23,12578),(1,12581),(32,12582),(18,12588),(2,12593),(17,12594),(1,12595),(8,12597),(3,12600),(44,12601),(2,12609),(3,12610),(9,12611),(6,12613),(40,12615),(0,12621)]
private def c2036g9 := absTableU 2 49117 c2036g9Quotes
private theorem c2036g9OK : p271.wheel.CapTable c2036g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 49117 c2036g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g10Quotes : List (ℕ×ℕ) := [(0,12622),(12,12623),(3,12627),(10,12629),(9,12630),(10,12633),(14,12636),(5,12638),(8,12640),(38,12644),(14,12652),(8,12654),(3,12658),(28,12660),(1,12666),(0,12667)]
private def c2036g10 := absTableU 2 49342 c2036g10Quotes
private theorem c2036g10OK : p271.wheel.CapTable c2036g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 49342 c2036g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g11Quotes : List (ℕ×ℕ) := [(1,12669),(81,12670),(1,12685),(4,12687),(21,12689),(17,12693),(1,12695),(24,12696),(19,12701),(3,12706),(3,12709),(29,12711),(3,12714),(25,12716),(16,12725),(0,12731)]
private def c2036g11 := absTableU 2 49525 c2036g11Quotes
private theorem c2036g11OK : p271.wheel.CapTable c2036g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 49525 c2036g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g12Quotes : List (ℕ×ℕ) := [(12,12732),(13,12735),(3,12738),(12,12739),(22,12744),(26,12749),(16,12755),(27,12760),(9,12764),(52,12767),(1,12779),(18,12780),(70,12782),(2,12792),(8,12795),(0,12798)]
private def c2036g12 := absTableU 2 49794 c2036g12Quotes
private theorem c2036g12OK : p271.wheel.CapTable c2036g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 49794 c2036g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g13Quotes : List (ℕ×ℕ) := [(5,12802),(2,12805),(2,12806),(20,12807),(11,12810),(10,12813),(37,12815),(18,12826),(43,12831),(57,12844),(8,12851),(12,12855),(6,12859),(1,12860),(43,12861),(0,12872)]
private def c2036g13 := absTableU 2 50116 c2036g13Quotes
private theorem c2036g13OK : p271.wheel.CapTable c2036g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 50116 c2036g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g14Quotes : List (ℕ×ℕ) := [(25,12874),(16,12879),(18,12886),(5,12889),(21,12890),(44,12895),(24,12904),(2,12908),(39,12909),(28,12916),(29,12922),(32,12931),(19,12939),(7,12943),(25,12946),(0,12951)]
private def c2036g14 := absTableU 2 50408 c2036g14Quotes
private theorem c2036g14OK : p271.wheel.CapTable c2036g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 50408 c2036g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g15Quotes : List (ℕ×ℕ) := [(10,12958),(8,12961),(19,12963),(4,12970),(22,12971),(71,12977),(27,12995),(38,13002),(4,13010),(7,13012),(22,13015),(1,13017),(60,13018),(15,13029),(65,13032),(0,13047)]
private def c2036g15 := absTableU 2 50773 c2036g15Quotes
private theorem c2036g15OK : p271.wheel.CapTable c2036g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 50773 c2036g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g16Quotes : List (ℕ×ℕ) := [(42,13059),(20,13065),(14,13076),(2,13080),(20,13081),(4,13087),(62,13089),(59,13104),(106,13119),(30,13143),(21,13152),(18,13153),(44,13158),(22,13173),(3,13177),(0,13178)]
private def c2036g16 := absTableU 2 51213 c2036g16Quotes
private theorem c2036g16OK : p271.wheel.CapTable c2036g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 51213 c2036g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2036g17Quotes : List (ℕ×ℕ) := [(47,13213),(44,13225),(2,13242),(66,13243),(128,13258),(66,13287),(97,13303),(68,13323),(86,13335),(92,13362),(133,13383),(115,13417),(54,13444),(0,13461)]
private def c2036g17 := absTableU 2 51837 c2036g17Quotes
private theorem c2036g17OK : p271.wheel.CapTable c2036g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 51837 c2036g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2036 := ((((c2036g0 ++ c2036g1) ++ (c2036g2 ++ c2036g3)) ++ ((c2036g4 ++ c2036g5) ++ (c2036g6 ++ (c2036g7 ++ c2036g8)))) ++ (((c2036g9 ++ c2036g10) ++ (c2036g11 ++ c2036g12)) ++ ((c2036g13 ++ c2036g14) ++ (c2036g15 ++ (c2036g16 ++ c2036g17)))))
theorem paid2036 : PrimeHeightJob row job step2036 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2036g0OK c2036g1OK) (PhysicalCap.append c2036g2OK c2036g3OK)) (PhysicalCap.append (PhysicalCap.append c2036g4OK c2036g5OK) (PhysicalCap.append c2036g6OK (PhysicalCap.append c2036g7OK c2036g8OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2036g9OK c2036g10OK) (PhysicalCap.append c2036g11OK c2036g12OK)) (PhysicalCap.append (PhysicalCap.append c2036g13OK c2036g14OK) (PhysicalCap.append c2036g15OK (PhysicalCap.append c2036g16OK c2036g17OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1254089010077000000 231065000000 752344566000000
private def c2038g0Quotes : List (ℕ×ℕ) := [(77,11215),(45,11237),(35,11247),(34,11257),(67,11266),(1,11279),(26,11280),(38,11284),(40,11299),(26,11305),(28,11309),(10,11313),(55,11316),(9,11333),(1,11337),(0,11338)]
private def c2038g0 := absTableU 2 43455 c2038g0Quotes
private theorem c2038g0OK : p271.wheel.CapTable c2038g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43455 c2038g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g1Quotes : List (ℕ×ℕ) := [(4,11344),(52,11346),(2,11358),(17,11360),(49,11365),(4,11375),(5,11377),(28,11379),(13,11386),(0,11389),(30,11390),(29,11397),(10,11403),(11,11405),(11,11409),(0,11412)]
private def c2038g1 := absTableU 2 43976 c2038g1Quotes
private theorem c2038g1OK : p271.wheel.CapTable c2038g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43976 c2038g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g2Quotes : List (ℕ×ℕ) := [(5,11416),(0,11418),(2,11419),(24,11420),(23,11425),(2,11435),(11,11436),(4,11440),(26,11442),(0,11446),(10,11447),(14,11450),(6,11453),(10,11455),(6,11459),(0,11461)]
private def c2038g2 := absTableU 2 44279 c2038g2Quotes
private theorem c2038g2OK : p271.wheel.CapTable c2038g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44279 c2038g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g3Quotes : List (ℕ×ℕ) := [(7,11463),(26,11464),(1,11469),(33,11471),(15,11475),(4,11478),(2,11479),(2,11481),(3,11482),(16,11483),(15,11485),(6,11490),(10,11493),(1,11498),(6,11499),(0,11501)]
private def c2038g3 := absTableU 2 44443 c2038g3Quotes
private theorem c2038g3OK : p271.wheel.CapTable c2038g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44443 c2038g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g4Quotes : List (ℕ×ℕ) := [(0,11505),(5,11506),(2,11507),(10,11508),(4,11512),(20,11516),(0,11521),(7,11522),(2,11523),(14,11524),(29,11528),(1,11531),(4,11532),(1,11533),(0,11535),(0,11536)]
private def c2038g4 := absTableU 2 44649 c2038g4Quotes
private theorem c2038g4OK : p271.wheel.CapTable c2038g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44649 c2038g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g5Quotes : List (ℕ×ℕ) := [(2,11537),(29,11538),(1,11544),(25,11546),(27,11547),(10,11552),(3,11553),(13,11554),(2,11559),(13,11561),(1,11565),(2,11566),(20,11567),(23,11573),(16,11577),(0,11580)]
private def c2038g5 := absTableU 2 44765 c2038g5Quotes
private theorem c2038g5OK : p271.wheel.CapTable c2038g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44765 c2038g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g6Quotes : List (ℕ×ℕ) := [(0,11581),(2,11582),(8,11584),(16,11587),(2,11590),(12,11591),(38,11593),(2,11600),(1,11601),(0,11602),(22,11603),(5,11607),(11,11609),(2,11613),(4,11615),(0,11617)]
private def c2038g6 := absTableU 2 44970 c2038g6Quotes
private theorem c2038g6OK : p271.wheel.CapTable c2038g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44970 c2038g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g7Quotes : List (ℕ×ℕ) := [(9,11619),(3,11620),(3,11622),(21,11623),(6,11626),(17,11627),(8,11632),(12,11634),(2,11640),(7,11641),(5,11642),(7,11644),(6,11647),(5,11651),(2,11652),(0,11653)]
private def c2038g7 := absTableU 2 45118 c2038g7Quotes
private theorem c2038g7OK : p271.wheel.CapTable c2038g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45118 c2038g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g8Quotes : List (ℕ×ℕ) := [(9,11654),(17,11656),(6,11658),(47,11660),(1,11666),(11,11667),(14,11669),(17,11674),(5,11678),(0,11680),(13,11681),(7,11682),(3,11683),(24,11685),(7,11689),(0,11691)]
private def c2038g8 := absTableU 2 45248 c2038g8Quotes
private theorem c2038g8OK : p271.wheel.CapTable c2038g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45248 c2038g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g9Quotes : List (ℕ×ℕ) := [(8,11699),(0,11701),(13,11702),(2,11706),(3,11708),(17,11709),(7,11712),(0,11714),(1,11715),(18,11716),(13,11720),(8,11723),(0,11725),(3,11726),(22,11727),(0,11730)]
private def c2038g9 := absTableU 2 45471 c2038g9Quotes
private theorem c2038g9OK : p271.wheel.CapTable c2038g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45471 c2038g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g10Quotes : List (ℕ×ℕ) := [(1,11731),(5,11732),(0,11734),(5,11735),(5,11738),(16,11740),(3,11743),(16,11744),(15,11747),(5,11749),(0,11750),(4,11752),(8,11753),(5,11754),(20,11756),(0,11763)]
private def c2038g10 := absTableU 2 45604 c2038g10Quotes
private theorem c2038g10OK : p271.wheel.CapTable c2038g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45604 c2038g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g11Quotes : List (ℕ×ℕ) := [(4,11764),(3,11765),(12,11766),(5,11768),(21,11770),(26,11774),(3,11778),(14,11780),(10,11782),(3,11783),(15,11784),(6,11788),(8,11789),(14,11792),(6,11796),(0,11799)]
private def c2038g11 := absTableU 2 45733 c2038g11Quotes
private theorem c2038g11OK : p271.wheel.CapTable c2038g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45733 c2038g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g12Quotes : List (ℕ×ℕ) := [(0,11801),(6,11802),(9,11805),(5,11808),(8,11811),(7,11815),(23,11817),(20,11820),(21,11825),(23,11829),(5,11831),(1,11832),(2,11833),(4,11834),(1,11836),(0,11837)]
private def c2038g12 := absTableU 2 45907 c2038g12Quotes
private theorem c2038g12OK : p271.wheel.CapTable c2038g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 45907 c2038g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g13Quotes : List (ℕ×ℕ) := [(0,11840),(1,11841),(3,11842),(13,11844),(62,11848),(8,11858),(5,11863),(4,11864),(1,11865),(12,11866),(26,11871),(4,11879),(22,11881),(18,11887),(19,11889),(0,11894)]
private def c2038g13 := absTableU 2 46074 c2038g13Quotes
private theorem c2038g13OK : p271.wheel.CapTable c2038g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46074 c2038g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g14Quotes : List (ℕ×ℕ) := [(1,11896),(2,11898),(24,11900),(13,11904),(14,11907),(5,11913),(28,11916),(4,11921),(22,11922),(6,11926),(2,11929),(2,11931),(15,11933),(1,11937),(1,11938),(0,11939)]
private def c2038g14 := absTableU 2 46291 c2038g14Quotes
private theorem c2038g14OK : p271.wheel.CapTable c2038g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46291 c2038g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g15Quotes : List (ℕ×ℕ) := [(16,11944),(21,11947),(16,11953),(16,11957),(1,11963),(31,11964),(8,11968),(5,11971),(8,11972),(14,11974),(3,11978),(10,11980),(11,11982),(12,11984),(23,11985),(0,11990)]
private def c2038g15 := absTableU 2 46465 c2038g15Quotes
private theorem c2038g15OK : p271.wheel.CapTable c2038g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46465 c2038g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g16Quotes : List (ℕ×ℕ) := [(13,11993),(6,11997),(7,11999),(5,12003),(36,12004),(16,12015),(37,12019),(18,12024),(0,12029),(14,12030),(1,12031),(30,12033),(17,12036),(37,12042),(0,12049),(0,12050)]
private def c2038g16 := absTableU 2 46684 c2038g16Quotes
private theorem c2038g16OK : p271.wheel.CapTable c2038g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46684 c2038g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g17Quotes : List (ℕ×ℕ) := [(7,12053),(22,12057),(19,12061),(5,12072),(2,12073),(46,12075),(21,12082),(20,12085),(11,12092),(6,12098),(7,12100),(17,12104),(8,12105),(5,12106),(12,12110),(0,12113)]
private def c2038g17 := absTableU 2 46941 c2038g17Quotes
private theorem c2038g17OK : p271.wheel.CapTable c2038g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 46941 c2038g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g18Quotes : List (ℕ×ℕ) := [(8,12116),(58,12119),(9,12131),(13,12132),(19,12138),(32,12144),(13,12147),(28,12151),(46,12160),(1,12169),(5,12170),(13,12172),(14,12176),(51,12181),(13,12190),(0,12192)]
private def c2038g18 := absTableU 2 47185 c2038g18Quotes
private theorem c2038g18OK : p271.wheel.CapTable c2038g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47185 c2038g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g19Quotes : List (ℕ×ℕ) := [(14,12197),(48,12201),(2,12214),(8,12215),(26,12219),(19,12222),(17,12227),(38,12233),(42,12241),(8,12250),(20,12253),(32,12258),(34,12263),(17,12272),(11,12275),(0,12279)]
private def c2038g19 := absTableU 2 47532 c2038g19Quotes
private theorem c2038g19OK : p271.wheel.CapTable c2038g19 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47532 c2038g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g20Quotes : List (ℕ×ℕ) := [(82,12288),(7,12307),(1,12309),(71,12310),(0,12326),(98,12327),(32,12350),(28,12354),(32,12361),(20,12370),(20,12374),(23,12378),(146,12386),(3,12424),(62,12426),(0,12439)]
private def c2038g20 := absTableU 2 47910 c2038g20Quotes
private theorem c2038g20OK : p271.wheel.CapTable c2038g20 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 47910 c2038g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2038g21Quotes : List (ℕ×ℕ) := [(142,12453),(59,12487),(1,12501),(157,12502),(104,12546),(52,12564),(0,12578)]
private def c2038g21 := absTableU 2 48595 c2038g21Quotes
private theorem c2038g21OK : p271.wheel.CapTable c2038g21 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 48595 c2038g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2038 := ((((c2038g0 ++ c2038g1) ++ (c2038g2 ++ (c2038g3 ++ c2038g4))) ++ ((c2038g5 ++ (c2038g6 ++ c2038g7)) ++ (c2038g8 ++ (c2038g9 ++ c2038g10)))) ++ (((c2038g11 ++ c2038g12) ++ (c2038g13 ++ (c2038g14 ++ c2038g15))) ++ ((c2038g16 ++ (c2038g17 ++ c2038g18)) ++ (c2038g19 ++ (c2038g20 ++ c2038g21)))))
theorem paid2038 : PrimeHeightJob row job step2038 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2038g0OK c2038g1OK) (PhysicalCap.append c2038g2OK (PhysicalCap.append c2038g3OK c2038g4OK))) (PhysicalCap.append (PhysicalCap.append c2038g5OK (PhysicalCap.append c2038g6OK c2038g7OK)) (PhysicalCap.append c2038g8OK (PhysicalCap.append c2038g9OK c2038g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2038g11OK c2038g12OK) (PhysicalCap.append c2038g13OK (PhysicalCap.append c2038g14OK c2038g15OK))) (PhysicalCap.append (PhysicalCap.append c2038g16OK (PhysicalCap.append c2038g17OK c2038g18OK)) (PhysicalCap.append c2038g19OK (PhysicalCap.append c2038g20OK c2038g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1251235891719000000 230544000000 751778969000000
private def c2040g0Quotes : List (ℕ×ℕ) := [(108,10481),(39,10506),(76,10512),(27,10534),(4,10541),(74,10542),(23,10564),(0,10567),(7,10568),(86,10572),(28,10592),(19,10596),(40,10603),(16,10614),(22,10617),(0,10624)]
private def c2040g0 := absTableU 2 40412 c2040g0Quotes
private theorem c2040g0OK : p271.wheel.CapTable c2040g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 40412 c2040g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g1Quotes : List (ℕ×ℕ) := [(38,10628),(16,10634),(21,10638),(27,10645),(7,10655),(24,10657),(17,10665),(25,10668),(5,10672),(14,10674),(38,10678),(2,10687),(17,10689),(1,10690),(9,10692),(0,10695)]
private def c2040g1 := absTableU 2 41007 c2040g1Quotes
private theorem c2040g1OK : p271.wheel.CapTable c2040g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41007 c2040g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g2Quotes : List (ℕ×ℕ) := [(36,10703),(4,10710),(0,10712),(9,10713),(22,10714),(26,10720),(4,10726),(3,10728),(11,10729),(10,10732),(12,10734),(14,10738),(11,10741),(2,10744),(26,10746),(0,10753)]
private def c2040g2 := absTableU 2 41313 c2040g2Quotes
private theorem c2040g2OK : p271.wheel.CapTable c2040g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41313 c2040g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g3Quotes : List (ℕ×ℕ) := [(1,10756),(31,10757),(5,10763),(2,10764),(1,10766),(10,10767),(0,10769),(11,10770),(11,10774),(24,10775),(22,10778),(6,10783),(6,10788),(3,10789),(13,10791),(0,10793)]
private def c2040g3 := absTableU 2 41524 c2040g3Quotes
private theorem c2040g3OK : p271.wheel.CapTable c2040g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41524 c2040g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g4Quotes : List (ℕ×ℕ) := [(3,10801),(7,10803),(25,10806),(2,10808),(11,10809),(10,10812),(13,10814),(0,10818),(1,10819),(9,10820),(1,10824),(0,10825),(55,10826),(20,10830),(0,10837),(0,10838)]
private def c2040g4 := absTableU 2 41712 c2040g4Quotes
private theorem c2040g4OK : p271.wheel.CapTable c2040g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41712 c2040g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g5Quotes : List (ℕ×ℕ) := [(13,10839),(3,10844),(8,10845),(3,10846),(11,10848),(3,10851),(2,10854),(17,10855),(20,10857),(2,10861),(3,10862),(26,10864),(2,10874),(4,10875),(18,10877),(0,10878)]
private def c2040g5 := absTableU 2 41887 c2040g5Quotes
private theorem c2040g5OK : p271.wheel.CapTable c2040g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41887 c2040g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g6Quotes : List (ℕ×ℕ) := [(4,10879),(0,10882),(28,10883),(6,10889),(7,10890),(15,10893),(5,10899),(14,10901),(5,10903),(4,10905),(6,10906),(1,10907),(0,10908),(18,10909),(4,10913),(0,10914)]
private def c2040g6 := absTableU 2 42043 c2040g6Quotes
private theorem c2040g6OK : p271.wheel.CapTable c2040g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42043 c2040g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g7Quotes : List (ℕ×ℕ) := [(3,10916),(15,10918),(14,10920),(1,10923),(1,10924),(10,10925),(2,10926),(23,10927),(0,10933),(23,10934),(6,10937),(0,10940),(16,10941),(14,10944),(3,10946),(0,10947)]
private def c2040g7 := absTableU 2 42181 c2040g7Quotes
private theorem c2040g7OK : p271.wheel.CapTable c2040g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42181 c2040g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g8Quotes : List (ℕ×ℕ) := [(5,10948),(7,10950),(2,10953),(1,10955),(1,10956),(6,10957),(17,10959),(8,10962),(3,10966),(14,10967),(19,10969),(33,10972),(1,10975),(2,10976),(0,10977),(0,10978)]
private def c2040g8 := absTableU 2 42332 c2040g8Quotes
private theorem c2040g8OK : p271.wheel.CapTable c2040g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42332 c2040g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g9Quotes : List (ℕ×ℕ) := [(3,10983),(2,10985),(29,10986),(3,10991),(10,10995),(5,10997),(3,11000),(1,11001),(10,11002),(1,11004),(7,11005),(2,11006),(13,11007),(34,11009),(4,11017),(0,11018)]
private def c2040g9 := absTableU 2 42488 c2040g9Quotes
private theorem c2040g9OK : p271.wheel.CapTable c2040g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42488 c2040g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g10Quotes : List (ℕ×ℕ) := [(5,11020),(2,11023),(2,11024),(8,11025),(6,11027),(16,11030),(5,11035),(6,11036),(9,11038),(1,11041),(12,11043),(24,11046),(5,11052),(3,11053),(13,11055),(0,11058)]
private def c2040g10 := absTableU 2 42645 c2040g10Quotes
private theorem c2040g10OK : p271.wheel.CapTable c2040g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42645 c2040g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g11Quotes : List (ℕ×ℕ) := [(0,11065),(3,11066),(2,11067),(25,11068),(13,11072),(8,11075),(21,11076),(5,11083),(2,11084),(6,11085),(4,11087),(4,11088),(8,11090),(8,11093),(33,11095),(0,11101)]
private def c2040g11 := absTableU 2 42810 c2040g11Quotes
private theorem c2040g11OK : p271.wheel.CapTable c2040g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42810 c2040g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g12Quotes : List (ℕ×ℕ) := [(2,11104),(23,11105),(22,11108),(2,11112),(2,11114),(9,11116),(20,11118),(4,11121),(0,11122),(13,11123),(6,11129),(23,11132),(8,11137),(1,11140),(21,11142),(0,11146)]
private def c2040g12 := absTableU 2 42973 c2040g12Quotes
private theorem c2040g12OK : p271.wheel.CapTable c2040g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42973 c2040g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g13Quotes : List (ℕ×ℕ) := [(17,11150),(2,11155),(3,11156),(28,11158),(6,11162),(2,11163),(17,11164),(1,11167),(29,11168),(11,11179),(14,11182),(16,11187),(40,11190),(1,11197),(5,11198),(0,11201)]
private def c2040g13 := absTableU 2 43182 c2040g13Quotes
private theorem c2040g13OK : p271.wheel.CapTable c2040g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43182 c2040g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g14Quotes : List (ℕ×ℕ) := [(6,11205),(0,11208),(35,11209),(30,11219),(17,11223),(0,11229),(1,11230),(0,11231),(16,11232),(3,11239),(30,11241),(24,11246),(23,11250),(12,11258),(17,11263),(0,11267)]
private def c2040g14 := absTableU 2 43422 c2040g14Quotes
private theorem c2040g14OK : p271.wheel.CapTable c2040g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43422 c2040g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g15Quotes : List (ℕ×ℕ) := [(41,11268),(18,11273),(32,11277),(4,11284),(18,11286),(1,11293),(11,11294),(9,11298),(5,11301),(13,11302),(8,11303),(5,11304),(23,11307),(60,11309),(9,11325),(0,11328)]
private def c2040g15 := absTableU 2 43653 c2040g15Quotes
private theorem c2040g15OK : p271.wheel.CapTable c2040g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43653 c2040g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g16Quotes : List (ℕ×ℕ) := [(44,11330),(27,11341),(38,11352),(9,11361),(16,11363),(10,11369),(31,11370),(17,11377),(2,11383),(38,11385),(73,11393),(11,11409),(22,11412),(13,11416),(5,11422),(0,11424)]
private def c2040g16 := absTableU 2 43928 c2040g16Quotes
private theorem c2040g16OK : p271.wheel.CapTable c2040g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 43928 c2040g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g17Quotes : List (ℕ×ℕ) := [(11,11426),(9,11431),(12,11435),(58,11439),(19,11452),(7,11459),(54,11462),(1,11473),(34,11474),(31,11478),(15,11485),(8,11490),(82,11494),(24,11512),(9,11520),(0,11523)]
private def c2040g17 := absTableU 2 44316 c2040g17Quotes
private theorem c2040g17OK : p271.wheel.CapTable c2040g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44316 c2040g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2040g18Quotes : List (ℕ×ℕ) := [(7,11541),(57,11543),(70,11552),(24,11572),(65,11577),(49,11593),(116,11604),(15,11632),(8,11638),(34,11641),(225,11652),(31,11698),(6,11709),(138,11711),(0,11745)]
private def c2040g18 := absTableU 2 44788 c2040g18Quotes
private theorem c2040g18OK : p271.wheel.CapTable c2040g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 44788 c2040g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2040 := ((((c2040g0 ++ c2040g1) ++ (c2040g2 ++ c2040g3)) ++ ((c2040g4 ++ c2040g5) ++ (c2040g6 ++ (c2040g7 ++ c2040g8)))) ++ (((c2040g9 ++ c2040g10) ++ (c2040g11 ++ (c2040g12 ++ c2040g13))) ++ ((c2040g14 ++ c2040g15) ++ (c2040g16 ++ (c2040g17 ++ c2040g18)))))
theorem paid2040 : PrimeHeightJob row job step2040 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2040g0OK c2040g1OK) (PhysicalCap.append c2040g2OK c2040g3OK)) (PhysicalCap.append (PhysicalCap.append c2040g4OK c2040g5OK) (PhysicalCap.append c2040g6OK (PhysicalCap.append c2040g7OK c2040g8OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2040g9OK c2040g10OK) (PhysicalCap.append c2040g11OK (PhysicalCap.append c2040g12OK c2040g13OK))) (PhysicalCap.append (PhysicalCap.append c2040g14OK c2040g15OK) (PhysicalCap.append c2040g16OK (PhysicalCap.append c2040g17OK c2040g18OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1247561285146000000 230024000000 751214222000000
private def c2042g0Quotes : List (ℕ×ℕ) := [(65,9790),(35,9810),(33,9818),(34,9827),(54,9834),(1,9845),(15,9846),(65,9852),(16,9864),(3,9868),(6,9871),(40,9874),(16,9885),(15,9889),(2,9893),(0,9895)]
private def c2042g0 := absTableU 2 37560 c2042g0Quotes
private theorem c2042g0OK : p271.wheel.CapTable c2042g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37560 c2042g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g1Quotes : List (ℕ×ℕ) := [(5,9903),(27,9905),(4,9914),(7,9916),(3,9918),(14,9920),(25,9921),(20,9926),(0,9931),(0,9932),(27,9933),(1,9939),(16,9940),(29,9941),(18,9948),(0,9954)]
private def c2042g1 := absTableU 2 38010 c2042g1Quotes
private theorem c2042g1OK : p271.wheel.CapTable c2042g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38010 c2042g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g2Quotes : List (ℕ×ℕ) := [(13,9955),(2,9959),(20,9960),(22,9965),(2,9969),(1,9970),(35,9971),(3,9979),(2,9981),(7,9983),(16,9985),(0,9988),(4,9989),(8,9990),(0,9993),(0,9994)]
private def c2042g2 := absTableU 2 38224 c2042g2Quotes
private theorem c2042g2OK : p271.wheel.CapTable c2042g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38224 c2042g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g3Quotes : List (ℕ×ℕ) := [(2,9998),(24,9999),(20,10005),(10,10007),(0,10011),(14,10012),(5,10015),(9,10017),(3,10020),(2,10022),(11,10023),(3,10026),(1,10027),(0,10028),(12,10029),(0,10032)]
private def c2042g3 := absTableU 2 38385 c2042g3Quotes
private theorem c2042g3OK : p271.wheel.CapTable c2042g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38385 c2042g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g4Quotes : List (ℕ×ℕ) := [(19,10033),(0,10035),(5,10036),(4,10037),(0,10038),(14,10040),(1,10043),(11,10044),(3,10045),(10,10046),(3,10049),(1,10050),(9,10051),(8,10054),(23,10055),(0,10056)]
private def c2042g4 := absTableU 2 38518 c2042g4Quotes
private theorem c2042g4OK : p271.wheel.CapTable c2042g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38518 c2042g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g5Quotes : List (ℕ×ℕ) := [(4,10058),(4,10060),(2,10061),(6,10062),(12,10064),(5,10069),(1,10070),(2,10071),(0,10073),(1,10074),(20,10075),(12,10077),(1,10081),(2,10082),(11,10083),(0,10085)]
private def c2042g5 := absTableU 2 38650 c2042g5Quotes
private theorem c2042g5OK : p271.wheel.CapTable c2042g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38650 c2042g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g6Quotes : List (ℕ×ℕ) := [(13,10086),(6,10088),(13,10090),(26,10093),(0,10095),(2,10096),(3,10097),(4,10099),(5,10100),(44,10104),(2,10108),(3,10109),(2,10111),(3,10112),(3,10113),(0,10116)]
private def c2042g6 := absTableU 2 38755 c2042g6Quotes
private theorem c2042g6OK : p271.wheel.CapTable c2042g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38755 c2042g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g7Quotes : List (ℕ×ℕ) := [(7,10121),(2,10123),(3,10124),(11,10126),(1,10130),(21,10131),(12,10133),(3,10135),(22,10136),(7,10140),(1,10142),(18,10144),(10,10145),(10,10147),(1,10150),(0,10151)]
private def c2042g7 := absTableU 2 38922 c2042g7Quotes
private theorem c2042g7OK : p271.wheel.CapTable c2042g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38922 c2042g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g8Quotes : List (ℕ×ℕ) := [(4,10157),(1,10158),(3,10160),(1,10162),(33,10164),(3,10171),(6,10173),(3,10176),(5,10177),(12,10179),(8,10180),(4,10183),(5,10185),(9,10186),(11,10188),(0,10191)]
private def c2042g8 := absTableU 2 39085 c2042g8Quotes
private theorem c2042g8OK : p271.wheel.CapTable c2042g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39085 c2042g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g9Quotes : List (ℕ×ℕ) := [(18,10193),(25,10195),(0,10199),(3,10200),(5,10202),(9,10205),(9,10209),(11,10212),(4,10215),(9,10216),(0,10217),(10,10218),(15,10220),(11,10221),(1,10223),(0,10224)]
private def c2042g9 := absTableU 2 39212 c2042g9Quotes
private theorem c2042g9OK : p271.wheel.CapTable c2042g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39212 c2042g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g10Quotes : List (ℕ×ℕ) := [(11,10227),(0,10230),(3,10231),(18,10233),(21,10234),(13,10240),(1,10243),(2,10244),(3,10245),(12,10246),(1,10249),(3,10250),(8,10252),(8,10256),(0,10258),(0,10259)]
private def c2042g10 := absTableU 2 39366 c2042g10Quotes
private theorem c2042g10OK : p271.wheel.CapTable c2042g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39366 c2042g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g11Quotes : List (ℕ×ℕ) := [(2,10261),(1,10262),(23,10263),(2,10270),(15,10271),(1,10275),(7,10276),(51,10278),(2,10281),(8,10284),(0,10285),(13,10286),(2,10288),(1,10289),(6,10290),(0,10293)]
private def c2042g11 := absTableU 2 39490 c2042g11Quotes
private theorem c2042g11OK : p271.wheel.CapTable c2042g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39490 c2042g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g12Quotes : List (ℕ×ℕ) := [(1,10297),(2,10298),(2,10299),(0,10300),(32,10301),(1,10309),(0,10310),(1,10311),(11,10312),(5,10315),(6,10318),(16,10319),(5,10323),(3,10327),(7,10328),(0,10329)]
private def c2042g12 := absTableU 2 39661 c2042g12Quotes
private theorem c2042g12OK : p271.wheel.CapTable c2042g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39661 c2042g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g13Quotes : List (ℕ×ℕ) := [(14,10330),(5,10334),(17,10335),(7,10340),(1,10342),(2,10343),(5,10344),(7,10347),(25,10348),(6,10351),(0,10355),(16,10356),(21,10359),(4,10363),(0,10364),(0,10365)]
private def c2042g13 := absTableU 2 39771 c2042g13Quotes
private theorem c2042g13OK : p271.wheel.CapTable c2042g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39771 c2042g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g14Quotes : List (ℕ×ℕ) := [(2,10366),(3,10367),(5,10368),(11,10369),(1,10371),(13,10372),(10,10376),(2,10377),(13,10379),(3,10382),(17,10383),(1,10386),(18,10387),(5,10390),(4,10392),(0,10393)]
private def c2042g14 := absTableU 2 39918 c2042g14Quotes
private theorem c2042g14OK : p271.wheel.CapTable c2042g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 39918 c2042g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g15Quotes : List (ℕ×ℕ) := [(10,10394),(26,10398),(28,10403),(3,10408),(20,10410),(4,10415),(0,10416),(10,10417),(25,10418),(37,10424),(1,10432),(0,10433),(20,10434),(4,10437),(18,10438),(0,10443)]
private def c2042g15 := absTableU 2 40043 c2042g15Quotes
private theorem c2042g15OK : p271.wheel.CapTable c2042g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 40043 c2042g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g16Quotes : List (ℕ×ℕ) := [(12,10447),(37,10452),(5,10458),(2,10460),(0,10461),(19,10462),(2,10466),(18,10467),(17,10472),(1,10477),(8,10478),(45,10480),(6,10492),(42,10494),(9,10500),(0,10504)]
private def c2042g16 := absTableU 2 40275 c2042g16Quotes
private theorem c2042g16OK : p271.wheel.CapTable c2042g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 40275 c2042g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g17Quotes : List (ℕ×ℕ) := [(1,10506),(16,10507),(22,10510),(5,10513),(15,10514),(2,10521),(31,10523),(2,10529),(16,10531),(31,10535),(1,10543),(3,10544),(32,10545),(13,10554),(47,10558),(0,10569)]
private def c2042g17 := absTableU 2 40521 c2042g17Quotes
private theorem c2042g17OK : p271.wheel.CapTable c2042g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 40521 c2042g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g18Quotes : List (ℕ×ℕ) := [(20,10573),(6,10577),(26,10579),(5,10583),(2,10584),(1,10586),(9,10587),(7,10590),(11,10593),(83,10594),(27,10615),(2,10623),(2,10624),(15,10626),(4,10631),(0,10632)]
private def c2042g18 := absTableU 2 40785 c2042g18Quotes
private theorem c2042g18OK : p271.wheel.CapTable c2042g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 40785 c2042g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g19Quotes : List (ℕ×ℕ) := [(3,10637),(1,10638),(13,10639),(16,10643),(30,10649),(36,10660),(1,10668),(34,10669),(13,10675),(55,10679),(3,10690),(7,10693),(32,10695),(6,10704),(28,10708),(0,10711)]
private def c2042g19 := absTableU 2 41059 c2042g19Quotes
private theorem c2042g19OK : p271.wheel.CapTable c2042g19 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41059 c2042g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g20Quotes : List (ℕ×ℕ) := [(55,10723),(32,10736),(17,10745),(39,10749),(56,10760),(39,10775),(47,10781),(21,10797),(38,10802),(7,10810),(97,10811),(1,10829),(42,10830),(80,10845),(76,10866),(0,10886)]
private def c2042g20 := absTableU 2 41401 c2042g20Quotes
private theorem c2042g20OK : p271.wheel.CapTable c2042g20 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 41401 c2042g20Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2042g21Quotes : List (ℕ×ℕ) := [(41,10900),(130,10912),(2,10938),(133,10940),(0,10971)]
private def c2042g21 := absTableU 2 42113 c2042g21Quotes
private theorem c2042g21OK : p271.wheel.CapTable c2042g21 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 42113 c2042g21Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2042 := ((((c2042g0 ++ c2042g1) ++ (c2042g2 ++ (c2042g3 ++ c2042g4))) ++ ((c2042g5 ++ (c2042g6 ++ c2042g7)) ++ (c2042g8 ++ (c2042g9 ++ c2042g10)))) ++ (((c2042g11 ++ c2042g12) ++ (c2042g13 ++ (c2042g14 ++ c2042g15))) ++ ((c2042g16 ++ (c2042g17 ++ c2042g18)) ++ (c2042g19 ++ (c2042g20 ++ c2042g21)))))
theorem paid2042 : PrimeHeightJob row job step2042 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2042g0OK c2042g1OK) (PhysicalCap.append c2042g2OK (PhysicalCap.append c2042g3OK c2042g4OK))) (PhysicalCap.append (PhysicalCap.append c2042g5OK (PhysicalCap.append c2042g6OK c2042g7OK)) (PhysicalCap.append c2042g8OK (PhysicalCap.append c2042g9OK c2042g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2042g11OK c2042g12OK) (PhysicalCap.append c2042g13OK (PhysicalCap.append c2042g14OK c2042g15OK))) (PhysicalCap.append (PhysicalCap.append c2042g16OK (PhysicalCap.append c2042g17OK c2042g18OK)) (PhysicalCap.append c2042g19OK (PhysicalCap.append c2042g20OK c2042g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1244846327342000000 229507000000 750650323000000
private def c2044g0Quotes : List (ℕ×ℕ) := [(50,9152),(58,9163),(2,9177),(51,9178),(11,9191),(34,9192),(28,9204),(13,9210),(13,9214),(45,9217),(8,9225),(19,9227),(1,9230),(27,9231),(17,9241),(0,9246)]
private def c2044g0 := absTableU 2 34894 c2044g0Quotes
private theorem c2044g0OK : p271.wheel.CapTable c2044g0 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 34894 c2044g0Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g1Quotes : List (ℕ×ℕ) := [(24,9249),(23,9252),(3,9256),(23,9258),(6,9271),(2,9273),(23,9275),(3,9277),(14,9279),(1,9282),(61,9283),(6,9291),(15,9292),(2,9295),(56,9296),(0,9309)]
private def c2044g1 := absTableU 2 35304 c2044g1Quotes
private theorem c2044g1OK : p271.wheel.CapTable c2044g1 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 35304 c2044g1Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g2Quotes : List (ℕ×ℕ) := [(14,9310),(2,9316),(31,9319),(3,9322),(17,9324),(9,9328),(22,9331),(14,9336),(6,9338),(16,9339),(2,9346),(12,9347),(1,9352),(14,9353),(11,9358),(0,9361)]
private def c2044g2 := absTableU 2 35583 c2044g2Quotes
private theorem c2044g2OK : p271.wheel.CapTable c2044g2 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 35583 c2044g2Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g3Quotes : List (ℕ×ℕ) := [(17,9365),(0,9367),(10,9368),(2,9370),(2,9372),(24,9373),(13,9380),(6,9382),(1,9385),(0,9386),(1,9387),(0,9388),(6,9389),(10,9391),(4,9395),(0,9397)]
private def c2044g3 := absTableU 2 35790 c2044g3Quotes
private theorem c2044g3OK : p271.wheel.CapTable c2044g3 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 35790 c2044g3Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g4Quotes : List (ℕ×ℕ) := [(2,9399),(9,9401),(13,9403),(20,9405),(3,9409),(2,9410),(4,9411),(1,9412),(11,9413),(13,9416),(1,9420),(11,9422),(0,9423),(11,9424),(2,9428),(0,9430)]
private def c2044g4 := absTableU 2 35913 c2044g4Quotes
private theorem c2044g4OK : p271.wheel.CapTable c2044g4 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 35913 c2044g4Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g5Quotes : List (ℕ×ℕ) := [(19,9431),(2,9433),(3,9434),(5,9435),(19,9436),(8,9438),(3,9442),(3,9443),(1,9444),(16,9445),(9,9447),(10,9450),(3,9451),(5,9453),(1,9454),(0,9456)]
private def c2044g5 := absTableU 2 36037 c2044g5Quotes
private theorem c2044g5OK : p271.wheel.CapTable c2044g5 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36037 c2044g5Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g6Quotes : List (ℕ×ℕ) := [(2,9458),(17,9460),(0,9461),(10,9462),(15,9465),(5,9468),(14,9470),(25,9474),(0,9479),(5,9480),(5,9481),(1,9482),(8,9485),(1,9486),(6,9487),(0,9488)]
private def c2044g6 := absTableU 2 36171 c2044g6Quotes
private theorem c2044g6OK : p271.wheel.CapTable c2044g6 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36171 c2044g6Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g7Quotes : List (ℕ×ℕ) := [(23,9491),(8,9496),(1,9499),(4,9500),(6,9501),(10,9504),(23,9506),(4,9508),(2,9509),(1,9510),(2,9511),(1,9512),(4,9513),(0,9515),(13,9516),(0,9518)]
private def c2044g7 := absTableU 2 36303 c2044g7Quotes
private theorem c2044g7OK : p271.wheel.CapTable c2044g7 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36303 c2044g7Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g8Quotes : List (ℕ×ℕ) := [(5,9521),(0,9522),(1,9523),(17,9525),(2,9529),(11,9530),(5,9531),(3,9533),(1,9536),(23,9537),(0,9542),(4,9543),(1,9544),(9,9545),(0,9547),(0,9548)]
private def c2044g8 := absTableU 2 36429 c2044g8Quotes
private theorem c2044g8OK : p271.wheel.CapTable c2044g8 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36429 c2044g8Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g9Quotes : List (ℕ×ℕ) := [(6,9551),(0,9552),(8,9553),(2,9556),(19,9559),(0,9561),(2,9562),(11,9564),(5,9567),(5,9570),(5,9571),(0,9572),(3,9573),(3,9574),(4,9575),(0,9577)]
private def c2044g9 := absTableU 2 36548 c2044g9Quotes
private theorem c2044g9OK : p271.wheel.CapTable c2044g9 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36548 c2044g9Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g10Quotes : List (ℕ×ℕ) := [(5,9579),(2,9580),(7,9581),(5,9582),(3,9583),(19,9584),(3,9587),(1,9588),(3,9589),(4,9590),(1,9591),(1,9592),(22,9594),(7,9597),(7,9599),(0,9601)]
private def c2044g10 := absTableU 2 36649 c2044g10Quotes
private theorem c2044g10OK : p271.wheel.CapTable c2044g10 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36649 c2044g10Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g11Quotes : List (ℕ×ℕ) := [(1,9604),(4,9605),(3,9606),(1,9607),(11,9608),(0,9611),(26,9612),(8,9617),(1,9619),(27,9620),(4,9625),(0,9627),(1,9628),(11,9629),(0,9633),(0,9634)]
private def c2044g11 := absTableU 2 36773 c2044g11Quotes
private theorem c2044g11OK : p271.wheel.CapTable c2044g11 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36773 c2044g11Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g12Quotes : List (ℕ×ℕ) := [(3,9635),(3,9636),(4,9637),(3,9638),(2,9641),(9,9642),(16,9645),(10,9649),(9,9652),(3,9654),(17,9656),(13,9657),(3,9661),(36,9663),(7,9667),(0,9669)]
private def c2044g12 := absTableU 2 36898 c2044g12Quotes
private theorem c2044g12OK : p271.wheel.CapTable c2044g12 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 36898 c2044g12Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g13Quotes : List (ℕ×ℕ) := [(6,9672),(0,9673),(1,9674),(0,9676),(22,9678),(2,9684),(20,9685),(15,9688),(0,9690),(1,9691),(12,9692),(6,9696),(15,9698),(3,9703),(39,9705),(0,9710)]
private def c2044g13 := absTableU 2 37058 c2044g13Quotes
private theorem c2044g13OK : p271.wheel.CapTable c2044g13 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37058 c2044g13Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g14Quotes : List (ℕ×ℕ) := [(0,9711),(26,9712),(11,9717),(1,9721),(32,9723),(4,9726),(7,9727),(24,9731),(0,9735),(20,9736),(42,9740),(7,9748),(8,9750),(9,9752),(4,9755),(0,9757)]
private def c2044g14 := absTableU 2 37218 c2044g14Quotes
private theorem c2044g14OK : p271.wheel.CapTable c2044g14 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37218 c2044g14Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g15Quotes : List (ℕ×ℕ) := [(3,9763),(8,9766),(10,9769),(14,9771),(3,9773),(32,9775),(5,9781),(10,9784),(4,9785),(7,9787),(16,9789),(2,9795),(9,9798),(4,9801),(41,9805),(0,9813)]
private def c2044g15 := absTableU 2 37452 c2044g15Quotes
private theorem c2044g15OK : p271.wheel.CapTable c2044g15 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37452 c2044g15Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g16Quotes : List (ℕ×ℕ) := [(4,9817),(7,9818),(25,9820),(1,9827),(32,9829),(31,9834),(11,9838),(6,9841),(5,9843),(12,9846),(8,9851),(14,9855),(1,9858),(13,9859),(34,9860),(0,9866)]
private def c2044g16 := absTableU 2 37657 c2044g16Quotes
private theorem c2044g16OK : p271.wheel.CapTable c2044g16 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37657 c2044g16Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g17Quotes : List (ℕ×ℕ) := [(16,9873),(10,9879),(31,9881),(13,9889),(1,9892),(1,9893),(6,9894),(38,9897),(5,9906),(14,9907),(7,9912),(74,9916),(3,9932),(7,9934),(2,9935),(0,9936)]
private def c2044g17 := absTableU 2 37896 c2044g17Quotes
private theorem c2044g17OK : p271.wheel.CapTable c2044g17 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 37896 c2044g17Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g18Quotes : List (ℕ×ℕ) := [(29,9943),(18,9949),(16,9955),(48,9960),(19,9971),(29,9975),(23,9984),(15,9990),(1,9995),(20,9996),(36,10003),(20,10010),(3,10015),(18,10016),(30,10023),(0,10031)]
private def c2044g18 := absTableU 2 38175 c2044g18Quotes
private theorem c2044g18OK : p271.wheel.CapTable c2044g18 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38175 c2044g18Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
private def c2044g19Quotes : List (ℕ×ℕ) := [(53,10037),(55,10050),(26,10060),(8,10068),(84,10071),(53,10090),(55,10100),(18,10110),(14,10117),(135,10120),(75,10148),(3,10171),(38,10173),(207,10183),(43,10233),(0,10242)]
private def c2044g19 := absTableU 2 38545 c2044g19Quotes
private theorem c2044g19OK : p271.wheel.CapTable c2044g19 :=
  QuotientTable.certify_fast p271 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book271 38545 c2044g19Quotes QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered271 (by decide +kernel)
def box2044 := ((((c2044g0 ++ c2044g1) ++ (c2044g2 ++ (c2044g3 ++ c2044g4))) ++ ((c2044g5 ++ c2044g6) ++ (c2044g7 ++ (c2044g8 ++ c2044g9)))) ++ (((c2044g10 ++ c2044g11) ++ (c2044g12 ++ (c2044g13 ++ c2044g14))) ++ ((c2044g15 ++ c2044g16) ++ (c2044g17 ++ (c2044g18 ++ c2044g19)))))
theorem paid2044 : PrimeHeightJob row job step2044 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2044g0OK c2044g1OK) (PhysicalCap.append c2044g2OK (PhysicalCap.append c2044g3OK c2044g4OK))) (PhysicalCap.append (PhysicalCap.append c2044g5OK c2044g6OK) (PhysicalCap.append c2044g7OK (PhysicalCap.append c2044g8OK c2044g9OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2044g10OK c2044g11OK) (PhysicalCap.append c2044g12OK (PhysicalCap.append c2044g13OK c2044g14OK))) (PhysicalCap.append (PhysicalCap.append c2044g15OK c2044g16OK) (PhysicalCap.append c2044g17OK (PhysicalCap.append c2044g18OK c2044g19OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1242251194687000000 228990000000 750087270000000
private def c2046g0Quotes : List (ℕ×ℕ) := [(71,8556),(45,8573),(44,8580),(25,8592),(8,8602),(42,8605),(28,8616),(29,8621),(39,8629),(11,8637),(7,8640),(3,8642),(45,8645),(30,8653),(2,8661),(0,8662)]
private def c2046g0 := absTableU 2 32463 c2046g0Quotes
private theorem c2046g0OK : p113.wheel.CapTable c2046g0 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32463 c2046g0Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g1Quotes : List (ℕ×ℕ) := [(5,8663),(43,8666),(32,8671),(30,8678),(12,8683),(10,8685),(3,8690),(6,8691),(21,8694),(8,8700),(46,8703),(26,8713),(3,8719),(19,8720),(11,8723),(0,8725)]
private def c2046g1 := absTableU 2 32908 c2046g1Quotes
private theorem c2046g1OK : p113.wheel.CapTable c2046g1 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32908 c2046g1Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g2Quotes : List (ℕ×ℕ) := [(3,8727),(53,8728),(22,8743),(8,8749),(0,8752),(53,8753),(10,8765),(1,8771),(34,8773),(2,8776),(25,8777),(20,8781),(8,8789),(22,8791),(15,8799),(0,8802)]
private def c2046g2 := absTableU 2 33207 c2046g2Quotes
private theorem c2046g2OK : p113.wheel.CapTable c2046g2 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33207 c2046g2Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g3Quotes : List (ℕ×ℕ) := [(4,8803),(21,8805),(12,8811),(8,8814),(8,8816),(0,8818),(5,8819),(16,8821),(7,8826),(2,8829),(7,8830),(14,8834),(1,8840),(29,8841),(1,8847),(0,8848)]
private def c2046g3 := absTableU 2 33503 c2046g3Quotes
private theorem c2046g3OK : p113.wheel.CapTable c2046g3 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33503 c2046g3Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g4Quotes : List (ℕ×ℕ) := [(13,8851),(9,8853),(3,8855),(1,8858),(19,8859),(25,8862),(1,8867),(12,8868),(15,8873),(6,8875),(2,8877),(15,8878),(13,8882),(5,8883),(3,8884),(0,8885)]
private def c2046g4 := absTableU 2 33663 c2046g4Quotes
private theorem c2046g4OK : p113.wheel.CapTable c2046g4 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33663 c2046g4Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g5Quotes : List (ℕ×ℕ) := [(5,8887),(7,8890),(37,8891),(11,8897),(2,8900),(4,8901),(0,8902),(5,8903),(5,8905),(1,8906),(26,8907),(0,8914),(1,8915),(3,8917),(5,8918),(0,8919)]
private def c2046g5 := absTableU 2 33831 c2046g5Quotes
private theorem c2046g5OK : p113.wheel.CapTable c2046g5 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33831 c2046g5Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g6Quotes : List (ℕ×ℕ) := [(4,8924),(0,8927),(1,8928),(1,8929),(16,8931),(2,8934),(2,8936),(24,8938),(1,8941),(12,8942),(1,8944),(0,8945),(4,8946),(2,8948),(2,8949),(0,8950)]
private def c2046g6 := absTableU 2 33975 c2046g6Quotes
private theorem c2046g6OK : p113.wheel.CapTable c2046g6 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33975 c2046g6Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g7Quotes : List (ℕ×ℕ) := [(22,8954),(2,8956),(0,8957),(1,8958),(9,8959),(3,8962),(0,8964),(2,8965),(4,8966),(1,8969),(4,8970),(0,8971),(19,8972),(24,8973),(17,8977),(0,8979)]
private def c2046g7 := absTableU 2 34069 c2046g7Quotes
private theorem c2046g7OK : p113.wheel.CapTable c2046g7 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34069 c2046g7Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g8Quotes : List (ℕ×ℕ) := [(6,8982),(3,8985),(13,8986),(2,8987),(0,8989),(1,8990),(1,8991),(7,8994),(3,8996),(10,8997),(4,9001),(9,9002),(13,9004),(5,9008),(1,9010),(0,9011)]
private def c2046g8 := absTableU 2 34205 c2046g8Quotes
private theorem c2046g8OK : p113.wheel.CapTable c2046g8 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34205 c2046g8Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g9Quotes : List (ℕ×ℕ) := [(5,9013),(27,9014),(11,9017),(1,9018),(9,9019),(2,9022),(2,9023),(25,9024),(0,9030),(2,9031),(8,9032),(12,9035),(1,9036),(15,9037),(4,9041),(0,9042)]
private def c2046g9 := absTableU 2 34302 c2046g9Quotes
private theorem c2046g9OK : p113.wheel.CapTable c2046g9 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34302 c2046g9Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g10Quotes : List (ℕ×ℕ) := [(0,9043),(25,9044),(24,9049),(4,9055),(11,9056),(5,9057),(4,9060),(1,9062),(12,9063),(12,9065),(9,9067),(11,9073),(18,9075),(10,9081),(14,9082),(0,9084)]
private def c2046g10 := absTableU 2 34443 c2046g10Quotes
private theorem c2046g10OK : p113.wheel.CapTable c2046g10 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34443 c2046g10Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g11Quotes : List (ℕ×ℕ) := [(7,9088),(1,9090),(4,9091),(6,9093),(8,9094),(0,9096),(20,9097),(7,9104),(27,9107),(8,9112),(4,9117),(4,9119),(9,9120),(42,9123),(1,9128),(0,9129)]
private def c2046g11 := absTableU 2 34643 c2046g11Quotes
private theorem c2046g11OK : p113.wheel.CapTable c2046g11 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34643 c2046g11Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g12Quotes : List (ℕ×ℕ) := [(4,9131),(1,9133),(4,9134),(6,9136),(15,9137),(50,9144),(2,9154),(0,9155),(4,9157),(23,9158),(8,9160),(3,9162),(25,9164),(3,9170),(20,9171),(0,9176)]
private def c2046g12 := absTableU 2 34813 c2046g12Quotes
private theorem c2046g12OK : p113.wheel.CapTable c2046g12 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34813 c2046g12Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g13Quotes : List (ℕ×ℕ) := [(1,9177),(18,9178),(4,9184),(6,9186),(5,9188),(34,9190),(12,9194),(13,9198),(2,9204),(33,9205),(8,9212),(13,9215),(19,9218),(16,9221),(8,9225),(0,9227)]
private def c2046g13 := absTableU 2 35002 c2046g13Quotes
private theorem c2046g13OK : p113.wheel.CapTable c2046g13 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35002 c2046g13Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g14Quotes : List (ℕ×ℕ) := [(31,9230),(5,9237),(5,9239),(2,9241),(5,9243),(11,9245),(50,9248),(20,9256),(6,9261),(10,9264),(1,9270),(10,9272),(1,9276),(1,9277),(21,9278),(0,9279)]
private def c2046g14 := absTableU 2 35221 c2046g14Quotes
private theorem c2046g14OK : p113.wheel.CapTable c2046g14 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35221 c2046g14Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g15Quotes : List (ℕ×ℕ) := [(14,9281),(86,9284),(38,9297),(5,9308),(21,9309),(10,9316),(20,9321),(1,9323),(18,9324),(51,9328),(49,9340),(41,9355),(8,9367),(14,9369),(1,9371),(0,9372)]
private def c2046g15 := absTableU 2 35419 c2046g15Quotes
private theorem c2046g15OK : p113.wheel.CapTable c2046g15 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35419 c2046g15Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def c2046g16Quotes : List (ℕ×ℕ) := [(7,9378),(31,9380),(31,9386),(90,9401),(7,9420),(26,9422),(2,9430),(60,9432),(127,9443),(5,9471),(1,9473),(72,9474),(134,9493),(79,9525),(126,9548),(0,9581)]
private def c2046g16 := absTableU 2 35830 c2046g16Quotes
private theorem c2046g16OK : p113.wheel.CapTable c2046g16 :=
  QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35830 c2046g16Quotes QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def box2046 := ((((c2046g0 ++ c2046g1) ++ (c2046g2 ++ c2046g3)) ++ ((c2046g4 ++ c2046g5) ++ (c2046g6 ++ c2046g7))) ++ (((c2046g8 ++ c2046g9) ++ (c2046g10 ++ c2046g11)) ++ ((c2046g12 ++ c2046g13) ++ (c2046g14 ++ (c2046g15 ++ c2046g16)))))
theorem paid2046 : PrimeHeightJob row job step2046 :=
  RowWheel.cap_paid (domain:=p113.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2046g0OK c2046g1OK) (PhysicalCap.append c2046g2OK c2046g3OK)) (PhysicalCap.append (PhysicalCap.append c2046g4OK c2046g5OK) (PhysicalCap.append c2046g6OK c2046g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2046g8OK c2046g9OK) (PhysicalCap.append c2046g10OK c2046g11OK)) (PhysicalCap.append (PhysicalCap.append c2046g12OK c2046g13OK) (PhysicalCap.append c2046g14OK (PhysicalCap.append c2046g15OK c2046g16OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2046
end ClosedCusp.SmallWheel216
