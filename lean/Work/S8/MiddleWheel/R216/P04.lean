import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U16To293
import Wheel.Shelves.U8To293
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step1984 := priorityStep (7907966666666666666666677/9360000000000000000000000) (84416446666666666666666777/99840000000000000000000000) 1354354285309000000 245743000000 767944047000000
private def c1984g0Quotes : List (ℕ×ℕ) := [(0,72073)]
private def c1984g0 := absTableU 16 38850 c1984g0Quotes
private theorem c1984g0OK : p271.wheel.CapTable c1984g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 38850 c1984g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g1 := [(622368,72148)]
private theorem c1984g1OK : p271.wheel.CapTable c1984g1 :=
  recover97 c1984g1 [(622368,70640)] [(123,462)] (by decide +kernel) (by decide +kernel)
private def c1984g2Quotes : List (ℕ×ℕ) := [(40,72242),(2,72319),(32,72327),(4,72380),(23,72396),(22,72441),(10,72474),(42,72494),(9,72559),(26,72579),(0,72638),(10,72639),(12,72662),(4,72688),(17,72710),(0,72735)]
private def c1984g2 := absTableU 16 38941 c1984g2Quotes
private theorem c1984g2OK : p271.wheel.CapTable c1984g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 38941 c1984g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g3Quotes : List (ℕ×ℕ) := [(2,72752),(0,72763)]
private def c1984g3 := absTableU 16 39225 c1984g3Quotes
private theorem c1984g3OK : p271.wheel.CapTable c1984g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 39225 c1984g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g4 := [(629456,72770),(629792,72794),(630848,72978),(631200,73037),(632048,73180),(632464,73246),(632544,73254),(632688,73281),(632800,73297),(632896,73315),(632992,73331)]
private theorem c1984g4OK : p271.wheel.CapTable c1984g4 :=
  recover97 c1984g4 [(629456,71249),(629792,71273),(630848,71455),(631200,71514),(632048,71655),(632464,71721),(632544,71729),(632688,71755),(632800,71771),(632896,71788),(632992,71804)] [(463,624),(19,463),(98,463),(112,463),(122,463),(131,463),(132,463),(135,463),(137,463),(139,463),(141,463)] (by decide +kernel) (by decide +kernel)
private def c1984g5Quotes : List (ℕ×ℕ) := [(21,73367),(11,73398),(11,73420),(29,73441),(8,73484),(13,73502),(4,73528),(12,73541),(19,73562),(0,73593),(14,73596),(4,73621),(6,73634),(7,73653),(11,73671),(0,73700)]
private def c1984g5 := absTableU 16 39579 c1984g5Quotes
private theorem c1984g5OK : p271.wheel.CapTable c1984g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 39579 c1984g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g6Quotes : List (ℕ×ℕ) := [(6,73703),(3,73714),(9,73721),(3,73746),(5,73753),(7,73767),(10,73778),(5,73787),(0,73801),(21,73804),(0,73836)]
private def c1984g6 := absTableU 16 39770 c1984g6Quotes
private theorem c1984g6OK : p271.wheel.CapTable c1984g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 39770 c1984g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g7 := [(639488,73853),(639648,73872),(639744,73890),(640768,74069),(640928,74092),(641648,74220),(641680,74226),(641856,74250),(642064,74287),(642128,74295),(642368,74332),(642480,74348)]
private theorem c1984g7OK : p271.wheel.CapTable c1984g7 :=
  recover97 c1984g7 [(639488,72314),(639648,72334),(639744,72352),(640768,72528),(640928,72551),(641648,72677),(641680,72682),(641856,72705),(642064,72742),(642128,72749),(642368,72786),(642480,72801)] [(464,624),(15,464),(26,464),(100,464),(106,464),(115,464),(116,464),(120,464),(125,464),(126,464),(131,464),(133,464)] (by decide +kernel) (by decide +kernel)
private def c1984g8Quotes : List (ℕ×ℕ) := [(4,74355),(17,74369),(7,74394),(2,74408),(7,74419),(0,74430),(15,74433),(1,74461),(11,74465),(10,74481),(9,74501),(10,74522),(0,74531),(4,74534),(21,74544),(0,74583)]
private def c1984g8 := absTableU 16 40158 c1984g8Quotes
private theorem c1984g8OK : p271.wheel.CapTable c1984g8 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40158 c1984g8Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g9Quotes : List (ℕ×ℕ) := [(18,74593),(0,74627),(6,74630),(6,74639),(2,74646),(21,74656),(2,74689),(1,74692),(12,74695),(2,74721),(18,74730),(4,74756),(0,74766),(8,74770),(14,74787),(0,74812)]
private def c1984g9 := absTableU 16 40295 c1984g9Quotes
private theorem c1984g9OK : p271.wheel.CapTable c1984g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40295 c1984g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g10Quotes : List (ℕ×ℕ) := [(4,74813),(18,74823),(1,74864),(9,74871),(1,74888),(1,74895),(3,74901),(2,74902),(0,74907),(0,74910)]
private def c1984g10 := absTableU 16 40427 c1984g10Quotes
private theorem c1984g10OK : p271.wheel.CapTable c1984g10 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40427 c1984g10Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g11 := [(649456,74919),(649920,74983),(650064,75009),(650640,75108),(650784,75132),(650992,75165),(651120,75188),(651616,75277),(651632,75281),(651936,75324),(652016,75335),(652160,75359),(652336,75390),(652416,75397),(652528,75413),(652576,75422)]
private theorem c1984g11OK : p271.wheel.CapTable c1984g11 :=
  recover97 c1984g11 [(649456,73359),(649920,73421),(650064,73447),(650640,73545),(650784,73569),(650992,73601),(651120,73624),(651616,73711),(651632,73715),(651936,73758),(652016,73769),(652160,73794),(652336,73824),(652416,73831),(652528,73846),(652576,73855)] [(465,624),(43,465),(52,465),(92,465),(98,465),(107,465),(112,465),(113,465),(113,465),(121,465),(123,465),(126,465),(130,465),(131,465),(133,465),(134,465)] (by decide +kernel) (by decide +kernel)
private def c1984g12 := [(652624,75432)]
private theorem c1984g12OK : p271.wheel.CapTable c1984g12 :=
  recover97 c1984g12 [(652624,73865)] [(135,465)] (by decide +kernel) (by decide +kernel)
private def c1984g13Quotes : List (ℕ×ℕ) := [(0,75461),(9,75470),(5,75483),(19,75498),(14,75526),(3,75555),(15,75562),(3,75579),(1,75590),(9,75600),(10,75611),(0,75635),(7,75638),(2,75650),(14,75656),(0,75673)]
private def c1984g13 := absTableU 16 40803 c1984g13Quotes
private theorem c1984g13OK : p271.wheel.CapTable c1984g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40803 c1984g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g14Quotes : List (ℕ×ℕ) := [(9,75681),(4,75695),(6,75706),(10,75716),(4,75735),(0,75741),(12,75744),(7,75767),(5,75781),(17,75795),(0,75819),(17,75823),(3,75849),(6,75856),(2,75870),(0,75879)]
private def c1984g14 := absTableU 16 40932 c1984g14Quotes
private theorem c1984g14OK : p271.wheel.CapTable c1984g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40932 c1984g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g15Quotes : List (ℕ×ℕ) := [(25,75883),(1,75921),(4,75924),(0,75928),(0,75932),(14,75937),(1,75961),(0,75968),(7,75972),(13,75982),(2,76006),(12,76015),(0,76042),(0,76045)]
private def c1984g15 := absTableU 16 41050 c1984g15Quotes
private theorem c1984g15OK : p271.wheel.CapTable c1984g15 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 41050 c1984g15Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g16 := [(660080,76067),(660112,76074),(660352,76120),(660512,76153),(660928,76222),(661344,76292),(661360,76296),(661600,76335),(661920,76421),(662192,76433),(662288,76448),(662640,76503)]
private theorem c1984g16OK : p271.wheel.CapTable c1984g16 :=
  recover97 c1984g16 [(660080,74481),(660112,74488),(660352,74534),(660512,74567),(660928,74634),(661344,74702),(661360,74706),(661600,74746),(661920,74833),(662192,74847),(662288,74861),(662640,74916)] [(466,624),(2,466),(36,466),(51,466),(81,466),(102,466),(103,466),(112,466),(113,466),(115,466),(118,466),(126,466)] (by decide +kernel) (by decide +kernel)
private def c1984g17Quotes : List (ℕ×ℕ) := [(31,76530),(8,76579),(13,76603),(3,76622),(17,76633),(0,76669),(1,76672),(17,76679),(19,76716),(23,76750),(0,76794),(8,76798),(5,76812),(37,76822),(4,76888),(0,76897)]
private def c1984g17 := absTableU 16 41426 c1984g17Quotes
private theorem c1984g17OK : p271.wheel.CapTable c1984g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 41426 c1984g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g18Quotes : List (ℕ×ℕ) := [(9,76927),(2,76946),(2,76950),(11,76957),(6,76975),(2,76987),(24,76995),(10,77040),(20,77061),(4,77096),(23,77102),(3,77139),(9,77146),(12,77172),(0,77193)]
private def c1984g18 := absTableU 16 41646 c1984g18Quotes
private theorem c1984g18OK : p271.wheel.CapTable c1984g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 41646 c1984g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g19 := [(670432,77206),(671024,77285),(671152,77304),(671360,77339),(671440,77354),(671712,77397),(671984,77441),(672384,77559),(672992,77609)]
private theorem c1984g19OK : p271.wheel.CapTable c1984g19 :=
  recover97 c1984g19 [(670432,75601),(671024,75678),(671152,75697),(671360,75732),(671440,75747),(671712,75790),(671984,75834),(672384,75953),(672992,76000)] [(467,624),(50,467),(56,467),(72,467),(78,467),(93,467),(105,467),(113,467),(121,467)] (by decide +kernel) (by decide +kernel)
private def c1984g20Quotes : List (ℕ×ℕ) := [(21,77637),(25,77684),(31,77731),(14,77789),(16,77813),(14,77844),(18,77866),(1,77906),(12,77912),(24,77933),(24,77978),(39,78015),(6,78087),(40,78100),(14,78164),(0,78199)]
private def c1984g20 := absTableU 16 42073 c1984g20Quotes
private theorem c1984g20OK : p271.wheel.CapTable c1984g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42073 c1984g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g21Quotes : List (ℕ×ℕ) := [(15,78236),(22,78270),(0,78323)]
private def c1984g21 := absTableU 16 42412 c1984g21Quotes
private theorem c1984g21OK : p271.wheel.CapTable c1984g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42412 c1984g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g22 := [(681456,78387),(681728,78423),(681824,78438),(682112,78490),(682384,78536),(682592,78573),(682912,78624),(683632,78750),(683968,78796),(684176,78833)]
private theorem c1984g22OK : p271.wheel.CapTable c1984g22 :=
  recover97 c1984g22 [(681456,76759),(681728,76794),(681824,76809),(682112,76859),(682384,76905),(682592,76942),(682912,76992),(683632,77117),(683968,77165),(684176,77202)] [(468,624),(23,468),(33,468),(58,468),(79,468),(90,468),(105,468),(114,468),(122,468),(127,468)] (by decide +kernel) (by decide +kernel)
private def c1984g23Quotes : List (ℕ×ℕ) := [(3,78971),(12,78977),(0,79004),(17,79008),(20,79046),(27,79077),(63,79142),(8,79235),(32,79256),(7,79322),(59,79334),(23,79429),(29,79477),(0,79518)]
private def c1984g23 := absTableU 16 42831 c1984g23Quotes
private theorem c1984g23OK : p271.wheel.CapTable c1984g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42831 c1984g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g24 := [(692384,79560),(692848,79642),(693280,79719),(693712,79789),(695216,80034)]
private theorem c1984g24OK : p271.wheel.CapTable c1984g24 :=
  recover97 c1984g24 [(692384,77903),(692848,77985),(693280,78059),(693712,78129),(695216,78370)] [(14,469),(59,469),(89,469),(108,469),(133,469)] (by decide +kernel) (by decide +kernel)
private def c1984g25Quotes : List (ℕ×ℕ) := [(8,80089),(39,80109),(72,80170),(95,80294),(32,80465),(49,80531),(0,80623)]
private def c1984g25 := absTableU 16 43477 c1984g25Quotes
private theorem c1984g25OK : p271.wheel.CapTable c1984g25 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43477 c1984g25Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1984g26 := [(703760,80805),(704320,80902)]
private theorem c1984g26OK : p271.wheel.CapTable c1984g26 :=
  recover97 c1984g26 [(703760,79117),(704320,79213)] [(52,470),(91,470)] (by decide +kernel) (by decide +kernel)
private def c1984g27Quotes : List (ℕ×ℕ) := [(148,81336),(0,81607)]
private def c1984g27 := absTableU 16 44206 c1984g27Quotes
private theorem c1984g27OK : p271.wheel.CapTable c1984g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44206 c1984g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1984 := ((((c1984g0 ++ (c1984g1 ++ c1984g2)) ++ ((c1984g3 ++ c1984g4) ++ (c1984g5 ++ c1984g6))) ++ ((c1984g7 ++ (c1984g8 ++ c1984g9)) ++ ((c1984g10 ++ c1984g11) ++ (c1984g12 ++ c1984g13)))) ++ (((c1984g14 ++ (c1984g15 ++ c1984g16)) ++ ((c1984g17 ++ c1984g18) ++ (c1984g19 ++ c1984g20))) ++ ((c1984g21 ++ (c1984g22 ++ c1984g23)) ++ ((c1984g24 ++ c1984g25) ++ (c1984g26 ++ c1984g27)))))
theorem paid1984 : PrimeHeightJob row job step1984 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1984g0OK (PhysicalCap.append c1984g1OK c1984g2OK)) (PhysicalCap.append (PhysicalCap.append c1984g3OK c1984g4OK) (PhysicalCap.append c1984g5OK c1984g6OK))) (PhysicalCap.append (PhysicalCap.append c1984g7OK (PhysicalCap.append c1984g8OK c1984g9OK)) (PhysicalCap.append (PhysicalCap.append c1984g10OK c1984g11OK) (PhysicalCap.append c1984g12OK c1984g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1984g14OK (PhysicalCap.append c1984g15OK c1984g16OK)) (PhysicalCap.append (PhysicalCap.append c1984g17OK c1984g18OK) (PhysicalCap.append c1984g19OK c1984g20OK))) (PhysicalCap.append (PhysicalCap.append c1984g21OK (PhysicalCap.append c1984g22OK c1984g23OK)) (PhysicalCap.append (PhysicalCap.append c1984g24OK c1984g25OK) (PhysicalCap.append c1984g26OK c1984g27OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1984 rfl (by decide +kernel) (by decide +kernel)
def step1986 := priorityStep (84416446666666666666666777/99840000000000000000000000) (126721873333333333333333499/149760000000000000000000000) 1353238511184000000 245178000000 767354762000000
private def c1986g0Quotes : List (ℕ×ℕ) := [(47,67371),(0,67449)]
private def c1986g0 := absTableU 16 36121 c1986g0Quotes
private theorem c1986g0OK : p271.wheel.CapTable c1986g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 36121 c1986g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g1 := [(581024,67529),(581312,67541),(582304,67720),(583040,67887),(583488,67922),(583904,67988)]
private theorem c1986g1OK : p271.wheel.CapTable c1986g1 :=
  recover97 c1986g1 [(581024,66108),(581312,66121),(582304,66294),(583040,66460),(583488,66494),(583904,66559)] [(458,624),(8,458),(92,458),(113,458),(118,458),(128,458)] (by decide +kernel) (by decide +kernel)
private def c1986g2Quotes : List (ℕ×ℕ) := [(7,68077),(7,68098),(34,68108),(22,68165),(11,68217),(6,68242),(27,68261),(5,68313),(15,68324),(19,68339),(9,68373),(22,68388),(6,68425),(6,68433),(37,68452),(0,68509)]
private def c1986g2 := absTableU 16 36537 c1986g2Quotes
private theorem c1986g2OK : p271.wheel.CapTable c1986g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 36537 c1986g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g3Quotes : List (ℕ×ℕ) := [(1,68540),(3,68546),(0,68549),(0,68552)]
private def c1986g3 := absTableU 16 36799 c1986g3Quotes
private theorem c1986g3OK : p271.wheel.CapTable c1986g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 36799 c1986g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g4 := [(590896,68584),(591232,68631),(591296,68643),(591424,68669),(591504,68681),(591968,68762),(592496,68851),(592544,68875),(593088,68949),(593120,68954),(593536,69023),(593696,69045),(593888,69074),(594192,69126),(594288,69140),(594560,69178)]
private theorem c1986g4OK : p271.wheel.CapTable c1986g4 :=
  recover97 c1986g4 [(590896,67139),(591232,67187),(591296,67199),(591424,67225),(591504,67236),(591968,67315),(592496,67404),(592544,67428),(593088,67502),(593120,67507),(593536,67574),(593696,67597),(593888,67626),(594192,67678),(594288,67692),(594560,67729)] [(459,624),(32,459),(41,459),(51,459),(57,459),(89,459),(112,459),(112,459),(115,459),(116,459),(126,459),(129,459),(133,459),(139,459),(140,459),(145,459)] (by decide +kernel) (by decide +kernel)
private def c1986g5 := [(594736,69206),(594880,69226)]
private theorem c1986g5OK : p271.wheel.CapTable c1986g5 :=
  recover97 c1986g5 [(594736,67756),(594880,67774)] [(148,459),(150,459)] (by decide +kernel) (by decide +kernel)
private def c1986g6Quotes : List (ℕ×ℕ) := [(8,69265),(9,69270),(6,69291),(24,69304),(3,69337),(17,69353),(16,69369),(3,69399),(6,69408),(5,69419),(19,69437),(1,69478),(11,69482),(3,69505),(13,69513),(0,69531)]
private def c1986g6 := absTableU 16 37200 c1986g6Quotes
private theorem c1986g6OK : p271.wheel.CapTable c1986g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37200 c1986g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g7Quotes : List (ℕ×ℕ) := [(4,69541),(27,69548),(0,69594),(5,69598),(0,69605),(0,69608)]
private def c1986g7 := absTableU 16 37363 c1986g7Quotes
private theorem c1986g7OK : p271.wheel.CapTable c1986g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37363 c1986g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g8 := [(599408,69649),(600176,69651),(600656,69653),(600800,69676),(601088,69739),(601280,69762),(601696,69832),(601840,69856),(602240,69933),(602832,70024),(603168,70074),(603360,70109),(603376,70115),(603696,70166)]
private theorem c1986g8OK : p271.wheel.CapTable c1986g8 :=
  recover97 c1986g8 [(599408,68189),(600176,68189),(600656,68189),(600800,68212),(601088,68275),(601280,68298),(601696,68368),(601840,68392),(602240,68468),(602832,68557),(603168,68607),(603360,68640),(603376,68646),(603696,68695)] [(460,624),(460,624),(460,624),(18,460),(51,460),(62,460),(90,460),(97,460),(112,460),(116,460),(124,460),(128,460),(128,460),(135,460)] (by decide +kernel) (by decide +kernel)
private def c1986g9Quotes : List (ℕ×ℕ) := [(20,70193),(13,70229),(3,70261),(9,70271),(9,70277),(17,70297),(2,70326),(29,70331),(7,70374),(1,70390),(3,70395),(2,70404),(5,70415),(18,70422),(2,70460),(0,70467)]
private def c1986g9 := absTableU 16 37746 c1986g9Quotes
private theorem c1986g9OK : p271.wheel.CapTable c1986g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37746 c1986g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g10Quotes : List (ℕ×ℕ) := [(4,70474),(2,70489),(4,70499),(12,70507),(21,70523),(7,70573),(5,70579),(6,70591),(4,70600),(8,70614),(16,70630),(5,70653),(0,70659),(0,70661)]
private def c1986g10 := absTableU 16 37909 c1986g10Quotes
private theorem c1986g10OK : p271.wheel.CapTable c1986g10 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37909 c1986g10Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g11 := [(610016,70676),(610288,70713),(610304,70717),(610320,70720),(610752,70795),(610832,70810),(611136,70860),(611424,70905),(611648,70947),(611680,70979),(612096,71030),(612224,71046),(612432,71076),(612624,71107),(612832,71142),(612912,71152)]
private theorem c1986g11OK : p271.wheel.CapTable c1986g11 :=
  recover97 c1986g11 [(610016,69192),(610288,69229),(610304,69233),(610320,69236),(610752,69310),(610832,69325),(611136,69376),(611424,69421),(611648,69463),(611680,69495),(612096,69544),(612224,69560),(612432,69589),(612624,69620),(612832,69654),(612912,69664)] [(461,624),(25,461),(27,461),(29,461),(67,461),(72,461),(91,461),(104,461),(112,461),(112,461),(113,461),(116,461),(120,461),(125,461),(129,461),(131,461)] (by decide +kernel) (by decide +kernel)
private def c1986g12 := [(613104,71182)]
private theorem c1986g12OK : p271.wheel.CapTable c1986g12 :=
  recover97 c1986g12 [(613104,69694)] [(134,461)] (by decide +kernel) (by decide +kernel)
private def c1986g13Quotes : List (ℕ×ℕ) := [(4,71222),(10,71230),(28,71246),(8,71287),(3,71304),(8,71310),(17,71324),(20,71353),(0,71388),(19,71390),(7,71430),(17,71447),(7,71477),(20,71486),(25,71520),(0,71566)]
private def c1986g13 := absTableU 16 38338 c1986g13Quotes
private theorem c1986g13OK : p271.wheel.CapTable c1986g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 38338 c1986g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g14Quotes : List (ℕ×ℕ) := [(0,71600),(42,71602),(28,71666),(11,71707),(0,71722)]
private def c1986g14 := absTableU 16 38564 c1986g14Quotes
private theorem c1986g14OK : p271.wheel.CapTable c1986g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 38564 c1986g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g15 := [(619712,71731),(620112,71768),(620272,71796),(620576,71849),(621200,71955),(621392,71985),(621424,71994)]
private theorem c1986g15OK : p271.wheel.CapTable c1986g15 :=
  recover97 c1986g15 [(619712,70230),(620112,70265),(620272,70293),(620576,70346),(621200,70451),(621392,70481),(621424,70490)] [(462,624),(23,462),(44,462),(66,462),(102,462),(109,462),(110,462)] (by decide +kernel) (by decide +kernel)
private def c1986g16Quotes : List (ℕ×ℕ) := [(2,72073),(66,72081),(8,72191),(6,72209),(6,72233),(12,72249),(14,72271),(9,72290),(29,72312),(6,72363),(5,72380),(10,72399),(14,72418),(22,72446),(10,72477),(0,72499)]
private def c1986g16 := absTableU 16 38850 c1986g16Quotes
private theorem c1986g16OK : p271.wheel.CapTable c1986g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 38850 c1986g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g17Quotes : List (ℕ×ℕ) := [(11,72524),(13,72545),(8,72559),(15,72576),(14,72614),(27,72645),(0,72716)]
private def c1986g17 := absTableU 16 39098 c1986g17Quotes
private theorem c1986g17OK : p271.wheel.CapTable c1986g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 39098 c1986g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g18 := [(629472,72770),(629696,72775),(630432,72908),(630672,72948),(631008,73004),(631200,73037),(631776,73137),(632080,73184),(632224,73209),(632400,73236),(632848,73309)]
private theorem c1986g18OK : p271.wheel.CapTable c1986g18 :=
  recover97 c1986g18 [(629472,71249),(629696,71254),(630432,71386),(630672,71425),(631008,71482),(631200,71514),(631776,71612),(632080,71659),(632224,71684),(632400,71711),(632848,71782)] [(463,624),(0,463),(75,463),(89,463),(105,463),(112,463),(115,463),(123,463),(126,463),(129,463),(138,463)] (by decide +kernel) (by decide +kernel)
private def c1986g19Quotes : List (ℕ×ℕ) := [(13,73370),(44,73388),(33,73467),(23,73525),(7,73564),(19,73581),(38,73612),(57,73700),(0,73794)]
private def c1986g19 := absTableU 16 39580 c1986g19Quotes
private theorem c1986g19OK : p271.wheel.CapTable c1986g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 39580 c1986g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g20 := [(639136,73854),(639952,73939),(640576,74035),(640768,74069),(641504,74208)]
private theorem c1986g20OK : p271.wheel.CapTable c1986g20 :=
  recover97 c1986g20 [(639136,72314),(639952,72399),(640576,72495),(640768,72528),(641504,72666)] [(464,624),(50,464),(90,464),(100,464),(113,464)] (by decide +kernel) (by decide +kernel)
private def c1986g21Quotes : List (ℕ×ℕ) := [(8,74335),(22,74355),(88,74394),(29,74546),(58,74602),(28,74695),(45,74750),(17,74827),(0,74868)]
private def c1986g21 := absTableU 16 40149 c1986g21Quotes
private theorem c1986g21OK : p271.wheel.CapTable c1986g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40149 c1986g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g22 := [(649680,74937),(650224,75036),(650912,75152),(652144,75359)]
private theorem c1986g22OK : p271.wheel.CapTable c1986g22 :=
  recover97 c1986g22 [(649680,73377),(650224,73474),(650912,73588),(652144,73794)] [(13,465),(65,465),(104,465),(126,465)] (by decide +kernel) (by decide +kernel)
private def c1986g23Quotes : List (ℕ×ℕ) := [(89,75559),(153,75702),(0,75961)]
private def c1986g23 := absTableU 16 40856 c1986g23Quotes
private theorem c1986g23OK : p271.wheel.CapTable c1986g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 40856 c1986g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1986g24 := [(659552,76066)]
private theorem c1986g24OK : p271.wheel.CapTable c1986g24 :=
  recover97 c1986g24 [(659552,74481)] [(466,624)] (by decide +kernel) (by decide +kernel)
def box1986 := ((((c1986g0 ++ (c1986g1 ++ c1986g2)) ++ (c1986g3 ++ (c1986g4 ++ c1986g5))) ++ ((c1986g6 ++ (c1986g7 ++ c1986g8)) ++ (c1986g9 ++ (c1986g10 ++ c1986g11)))) ++ (((c1986g12 ++ (c1986g13 ++ c1986g14)) ++ (c1986g15 ++ (c1986g16 ++ c1986g17))) ++ ((c1986g18 ++ (c1986g19 ++ c1986g20)) ++ ((c1986g21 ++ c1986g22) ++ (c1986g23 ++ c1986g24)))))
theorem paid1986 : PrimeHeightJob row job step1986 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1986g0OK (PhysicalCap.append c1986g1OK c1986g2OK)) (PhysicalCap.append c1986g3OK (PhysicalCap.append c1986g4OK c1986g5OK))) (PhysicalCap.append (PhysicalCap.append c1986g6OK (PhysicalCap.append c1986g7OK c1986g8OK)) (PhysicalCap.append c1986g9OK (PhysicalCap.append c1986g10OK c1986g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1986g12OK (PhysicalCap.append c1986g13OK c1986g14OK)) (PhysicalCap.append c1986g15OK (PhysicalCap.append c1986g16OK c1986g17OK))) (PhysicalCap.append (PhysicalCap.append c1986g18OK (PhysicalCap.append c1986g19OK c1986g20OK)) (PhysicalCap.append (PhysicalCap.append c1986g21OK c1986g22OK) (PhysicalCap.append c1986g23OK c1986g24OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1986 rfl (by decide +kernel) (by decide +kernel)
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1351340131572000000 244614000000 766766380000000
private def c1988g0 := [(537648,62938),(538336,63022),(539008,63128),(539408,63187)]
private theorem c1988g0OK : p271.wheel.CapTable c1988g0 :=
  recover97 c1988g0 [(537648,61614),(538336,61696),(539008,61801),(539408,61860)] [(113,453),(125,453),(139,453),(146,453)] (by decide +kernel) (by decide +kernel)
private def c1988g1Quotes : List (ℕ×ℕ) := [(12,63243),(19,63261),(32,63289),(11,63331),(13,63352),(31,63374),(0,63432),(5,63435),(0,63443)]
private def c1988g1 := absTableU 16 33737 c1988g1Quotes
private theorem c1988g1OK : p271.wheel.CapTable c1988g1 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 33737 c1988g1Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g2 := [(544240,63510),(544720,63595),(545760,63766),(545904,63822),(546352,63868),(546992,63970),(547072,63984),(547152,63999),(547280,64015)]
private theorem c1988g2OK : p271.wheel.CapTable c1988g2 :=
  recover97 c1988g2 [(544240,62175),(544720,62258),(545760,62426),(545904,62482),(546352,62527),(546992,62626),(547072,62640),(547152,62655),(547280,62671)] [(454,624),(50,454),(109,454),(112,454),(113,454),(128,454),(130,454),(131,454),(134,454)] (by decide +kernel) (by decide +kernel)
private def c1988g3Quotes : List (ℕ×ℕ) := [(5,64093),(14,64107),(5,64144),(7,64158),(16,64172),(16,64206),(15,64230),(0,64254),(3,64257),(21,64270),(1,64297),(5,64304),(0,64314),(15,64317),(24,64348),(0,64385)]
private def c1988g3 := absTableU 16 34239 c1988g3Quotes
private theorem c1988g3OK : p271.wheel.CapTable c1988g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34239 c1988g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g4Quotes : List (ℕ×ℕ) := [(0,64395),(0,64398)]
private def c1988g4 := absTableU 16 34404 c1988g4Quotes
private theorem c1988g4OK : p271.wheel.CapTable c1988g4 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34404 c1988g4Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g5 := [(552768,64446),(553056,64468),(553312,64514),(553424,64534),(554256,64678),(554448,64711),(555312,64852),(555536,64895),(555824,64934),(555984,64960),(556080,64976),(556160,64994)]
private theorem c1988g5OK : p271.wheel.CapTable c1988g5 :=
  recover97 c1988g5 [(552768,63089),(553056,63111),(553312,63157),(553424,63177),(554256,63318),(554448,63350),(555312,63488),(555536,63530),(555824,63569),(555984,63595),(556080,63611),(556160,63628)] [(455,624),(17,455),(48,455),(52,455),(104,455),(111,455),(121,455),(126,455),(132,455),(135,455),(137,455),(139,455)] (by decide +kernel) (by decide +kernel)
private def c1988g6Quotes : List (ℕ×ℕ) := [(1,65059),(11,65066),(1,65085),(8,65094),(4,65112),(11,65122),(16,65147),(0,65179),(0,65183),(20,65186),(3,65216),(5,65223),(11,65234),(2,65258),(4,65263),(0,65273)]
private def c1988g6 := absTableU 16 34795 c1988g6Quotes
private theorem c1988g6OK : p271.wheel.CapTable c1988g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34795 c1988g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g7Quotes : List (ℕ×ℕ) := [(1,65296),(8,65299),(10,65315),(4,65331),(4,65348),(1,65359),(4,65362),(18,65372),(1,65395),(9,65399),(2,65419),(8,65427),(5,65439),(3,65454),(12,65460),(0,65475)]
private def c1988g7 := absTableU 16 34923 c1988g7Quotes
private theorem c1988g7OK : p271.wheel.CapTable c1988g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34923 c1988g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g8Quotes : List (ℕ×ℕ) := [(11,65479),(0,65496),(4,65499),(6,65507),(7,65514),(0,65527)]
private def c1988g8 := absTableU 16 35031 c1988g8Quotes
private theorem c1988g8OK : p271.wheel.CapTable c1988g8 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35031 c1988g8Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g9 := [(562800,65545),(563008,65580),(563056,65589),(563088,65593),(563104,65596),(563408,65651),(563696,65700),(564064,65763),(564320,65805),(564896,65907),(565088,65937),(565168,65945),(565280,65960),(565296,65966),(565408,65986),(565664,66026)]
private theorem c1988g9OK : p271.wheel.CapTable c1988g9 :=
  recover97 c1988g9 [(562800,64163),(563008,64198),(563056,64207),(563088,64211),(563104,64214),(563408,64268),(563696,64316),(564064,64377),(564320,64419),(564896,64521),(565088,64550),(565168,64558),(565280,64573),(565296,64579),(565408,64598),(565664,64637)] [(456,624),(23,456),(29,456),(32,456),(34,456),(60,456),(81,456),(100,456),(110,456),(114,456),(119,456),(120,456),(123,456),(123,456),(126,456),(131,456)] (by decide +kernel) (by decide +kernel)
private def c1988g10 := [(565696,66032),(565824,66048),(566016,66086),(566160,66109),(566320,66131)]
private theorem c1988g10OK : p271.wheel.CapTable c1988g10 :=
  recover97 c1988g10 [(565696,64643),(565824,64659),(566016,64696),(566160,64718),(566320,64741)] [(132,456),(134,456),(138,456),(141,456),(144,456)] (by decide +kernel) (by decide +kernel)
private def c1988g11Quotes : List (ℕ×ℕ) := [(4,66141),(12,66150),(19,66171),(2,66189),(3,66192),(0,66198),(3,66202),(23,66208),(7,66249),(0,66256),(4,66262),(2,66273),(13,66277),(12,66302),(14,66316),(0,66341)]
private def c1988g11 := absTableU 16 35402 c1988g11Quotes
private theorem c1988g11OK : p271.wheel.CapTable c1988g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35402 c1988g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g12Quotes : List (ℕ×ℕ) := [(1,66360),(2,66366),(17,66372),(6,66397),(2,66411),(1,66422),(13,66425),(5,66453),(1,66463),(12,66468),(9,66492),(11,66509),(0,66521)]
private def c1988g12 := absTableU 16 35542 c1988g12Quotes
private theorem c1988g12OK : p271.wheel.CapTable c1988g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35542 c1988g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g13 := [(571920,66545),(572176,66597),(572464,66648),(572496,66654),(572928,66724),(573296,66787),(573456,66812)]
private theorem c1988g13OK : p271.wheel.CapTable c1988g13 :=
  recover97 c1988g13 [(571920,65139),(572176,65190),(572464,65241),(572496,65247),(572928,65318),(573296,65381),(573456,65406)] [(457,624),(34,457),(58,457),(61,457),(90,457),(107,457),(112,457)] (by decide +kernel) (by decide +kernel)
private def c1988g14Quotes : List (ℕ×ℕ) := [(0,66881)]
private def c1988g14 := absTableU 16 35849 c1988g14Quotes
private theorem c1988g14OK : p271.wheel.CapTable c1988g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35849 c1988g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g15 := [(574208,66939),(574400,66965)]
private theorem c1988g15OK : p271.wheel.CapTable c1988g15 :=
  recover97 c1988g15 [(574208,65530),(574400,65557)] [(120,457),(124,457)] (by decide +kernel) (by decide +kernel)
private def c1988g16Quotes : List (ℕ×ℕ) := [(4,67048),(5,67061),(0,67077),(13,67080),(13,67109),(0,67135),(14,67137),(19,67170),(5,67207),(21,67224),(5,67250),(7,67258),(3,67274),(11,67287),(3,67303),(0,67309)]
private def c1988g16 := absTableU 16 35950 c1988g16Quotes
private theorem c1988g16OK : p271.wheel.CapTable c1988g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35950 c1988g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g17Quotes : List (ℕ×ℕ) := [(31,67330),(5,67388),(25,67401),(12,67439),(11,67461),(4,67476),(2,67491),(2,67494),(0,67503)]
private def c1988g17 := absTableU 16 36096 c1988g17Quotes
private theorem c1988g17OK : p271.wheel.CapTable c1988g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 36096 c1988g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g18 := [(581184,67528),(581632,67599),(581664,67614),(581776,67627),(581888,67647),(582272,67715),(582288,67718),(583248,67887),(583296,67893),(583552,67927),(583824,67972),(584128,68018)]
private theorem c1988g18OK : p271.wheel.CapTable c1988g18 :=
  recover97 c1988g18 [(581184,66108),(581632,66179),(581664,66194),(581776,66205),(581888,66224),(582272,66289),(582288,66292),(583248,66460),(583296,66466),(583552,66499),(583824,66543),(584128,66588)] [(458,624),(50,458),(51,458),(57,458),(66,458),(90,458),(91,458),(113,458),(114,458),(120,458),(126,458),(132,458)] (by decide +kernel) (by decide +kernel)
private def c1988g19Quotes : List (ℕ×ℕ) := [(8,68069),(1,68091),(16,68098),(27,68128),(6,68171),(21,68188),(20,68233),(24,68281),(15,68327),(19,68343),(46,68376),(11,68454),(32,68475),(23,68525),(0,68573)]
private def c1988g19 := absTableU 16 36534 c1988g19Quotes
private theorem c1988g19OK : p271.wheel.CapTable c1988g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 36534 c1988g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g20 := [(589216,68578),(590752,68584),(591280,68640),(591424,68669),(591568,68692),(591728,68720),(592320,68819),(593696,69045),(594112,69109),(594240,69134)]
private theorem c1988g20OK : p271.wheel.CapTable c1988g20 :=
  recover97 c1988g20 [(589216,67139),(590752,67139),(591280,67196),(591424,67225),(591568,67247),(591728,67274),(592320,67372),(593696,67597),(594112,67661),(594240,67686)] [(459,624),(459,624),(39,459),(51,459),(61,459),(74,459),(105,459),(129,459),(137,459),(140,459)] (by decide +kernel) (by decide +kernel)
private def c1988g21Quotes : List (ℕ×ℕ) := [(52,69254),(7,69327),(21,69349),(30,69374),(11,69437),(16,69467),(6,69492),(51,69510),(0,69590)]
private def c1988g21 := absTableU 16 37193 c1988g21Quotes
private theorem c1988g21OK : p271.wheel.CapTable c1988g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37193 c1988g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g22 := [(600112,69651),(600800,69676),(600880,69691),(601808,69849),(603264,70091)]
private theorem c1988g22OK : p271.wheel.CapTable c1988g22 :=
  recover97 c1988g22 [(600112,68189),(600800,68212),(600880,68227),(601808,68385),(603264,68624)] [(460,624),(18,460),(26,460),(95,460),(126,460)] (by decide +kernel) (by decide +kernel)
private def c1988g23Quotes : List (ℕ×ℕ) := [(149,70188),(23,70441),(0,70493)]
private def c1988g23 := absTableU 16 37741 c1988g23Quotes
private theorem c1988g23OK : p271.wheel.CapTable c1988g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 37741 c1988g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1988g24 := [(610688,70785),(612976,71160)]
private theorem c1988g24OK : p271.wheel.CapTable c1988g24 :=
  recover97 c1988g24 [(610688,69300),(612976,69672)] [(61,461),(132,461)] (by decide +kernel) (by decide +kernel)
def box1988 := ((((c1988g0 ++ (c1988g1 ++ c1988g2)) ++ (c1988g3 ++ (c1988g4 ++ c1988g5))) ++ ((c1988g6 ++ (c1988g7 ++ c1988g8)) ++ (c1988g9 ++ (c1988g10 ++ c1988g11)))) ++ (((c1988g12 ++ (c1988g13 ++ c1988g14)) ++ (c1988g15 ++ (c1988g16 ++ c1988g17))) ++ ((c1988g18 ++ (c1988g19 ++ c1988g20)) ++ ((c1988g21 ++ c1988g22) ++ (c1988g23 ++ c1988g24)))))
theorem paid1988 : PrimeHeightJob row job step1988 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1988g0OK (PhysicalCap.append c1988g1OK c1988g2OK)) (PhysicalCap.append c1988g3OK (PhysicalCap.append c1988g4OK c1988g5OK))) (PhysicalCap.append (PhysicalCap.append c1988g6OK (PhysicalCap.append c1988g7OK c1988g8OK)) (PhysicalCap.append c1988g9OK (PhysicalCap.append c1988g10OK c1988g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1988g12OK (PhysicalCap.append c1988g13OK c1988g14OK)) (PhysicalCap.append c1988g15OK (PhysicalCap.append c1988g16OK c1988g17OK))) (PhysicalCap.append (PhysicalCap.append c1988g18OK (PhysicalCap.append c1988g19OK c1988g20OK)) (PhysicalCap.append (PhysicalCap.append c1988g21OK c1988g22OK) (PhysicalCap.append c1988g23OK c1988g24OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1988 rfl (by decide +kernel) (by decide +kernel)
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1349134225114000000 244052000000 766178899000000
private def c1990g0Quotes : List (ℕ×ℕ) := [(36,58796),(38,58840),(0,58911)]
private def c1990g0 := absTableU 16 31209 c1990g0Quotes
private theorem c1990g0OK : p271.wheel.CapTable c1990g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 31209 c1990g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g1 := [(502848,58981),(502896,58990),(503904,59162),(504944,59337),(505488,59427),(505696,59453),(505792,59470)]
private theorem c1990g1OK : p271.wheel.CapTable c1990g1 :=
  recover97 c1990g1 [(502848,57740),(502896,57749),(503904,57921),(504944,58092),(505488,58181),(505696,58207),(505792,58223)] [(27,449),(32,449),(101,449),(120,449),(132,449),(135,449),(137,449)] (by decide +kernel) (by decide +kernel)
private def c1990g2Quotes : List (ℕ×ℕ) := [(6,59513),(26,59526),(2,59584),(1,59587),(4,59589),(11,59603),(18,59618),(2,59652),(17,59656),(17,59684),(0,59708),(12,59713),(21,59734),(11,59781),(1,59802),(0,59809)]
private def c1990g2 := absTableU 16 31632 c1990g2Quotes
private theorem c1990g2OK : p271.wheel.CapTable c1990g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 31632 c1990g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g3Quotes : List (ℕ×ℕ) := [(1,59819),(0,59826)]
private def c1990g3 := absTableU 16 31802 c1990g3Quotes
private theorem c1990g3OK : p271.wheel.CapTable c1990g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 31802 c1990g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g4 := [(510816,59851),(510960,59858),(511232,59910),(511808,60013),(512416,60115),(512496,60154),(512992,60216),(513408,60276),(513488,60293)]
private theorem c1990g4OK : p271.wheel.CapTable c1990g4 :=
  recover97 c1990g4 [(510816,58592),(510960,58599),(511232,58650),(511808,58751),(512416,58853),(512496,58891),(512992,58950),(513408,59010),(513488,59027)] [(450,624),(2,450),(40,450),(83,450),(111,450),(112,450),(114,450),(124,450),(126,450)] (by decide +kernel) (by decide +kernel)
private def c1990g5Quotes : List (ℕ×ℕ) := [(9,60339),(15,60354),(0,60384),(23,60387),(3,60414),(24,60425),(10,60474),(12,60493),(8,60515),(16,60525),(11,60555),(4,60580),(8,60593),(8,60605),(5,60616),(0,60632)]
private def c1990g5 := absTableU 16 32116 c1990g5Quotes
private theorem c1990g5OK : p271.wheel.CapTable c1990g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32116 c1990g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g6Quotes : List (ℕ×ℕ) := [(22,60650),(2,60693),(0,60703),(2,60707),(0,60716)]
private def c1990g6 := absTableU 16 32296 c1990g6Quotes
private theorem c1990g6OK : p271.wheel.CapTable c1990g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32296 c1990g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g7 := [(518848,60743),(519040,60762),(519376,60829),(519504,60845),(519888,60912),(520048,60939),(520480,61012),(520496,61024),(521088,61115),(521264,61138),(521296,61146),(521360,61158),(521632,61203),(521712,61213),(521920,61243),(522032,61260)]
private theorem c1990g7OK : p271.wheel.CapTable c1990g7 :=
  recover97 c1990g7 [(518848,59462),(519040,59482),(519376,59548),(519504,59564),(519888,59628),(520048,59655),(520480,59727),(520496,59739),(521088,59830),(521264,59853),(521296,59861),(521360,59872),(521632,59917),(521712,59927),(521920,59958),(522032,59975)] [(451,624),(15,451),(51,451),(59,451),(86,451),(94,451),(112,451),(112,451),(116,451),(120,451),(121,451),(123,451),(128,451),(130,451),(134,451),(136,451)] (by decide +kernel) (by decide +kernel)
private def c1990g8Quotes : List (ℕ×ℕ) := [(3,61281),(0,61288),(5,61291),(5,61311),(8,61319),(3,61335),(0,61341),(11,61345),(4,61364),(1,61373),(20,61376),(8,61402),(4,61422),(3,61442),(6,61453),(0,61467)]
private def c1990g8 := absTableU 16 32641 c1990g8Quotes
private theorem c1990g8OK : p271.wheel.CapTable c1990g8 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32641 c1990g8Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g9Quotes : List (ℕ×ℕ) := [(4,61472),(3,61479),(20,61489),(3,61511),(6,61521),(2,61531),(6,61539),(12,61551),(3,61575),(5,61589),(8,61595),(5,61611),(1,61623),(2,61625),(1,61632),(0,61636)]
private def c1990g9 := absTableU 16 32739 c1990g9Quotes
private theorem c1990g9OK : p271.wheel.CapTable c1990g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32739 c1990g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g10 := [(525728,61656),(527152,61661),(527376,61662),(527536,61685),(527616,61700),(527808,61734),(528128,61792),(528240,61811),(528704,61886),(528784,61900),(528896,61922),(529520,62030),(529696,62053),(529920,62087),(530128,62125),(530224,62140)]
private theorem c1990g10OK : p271.wheel.CapTable c1990g10 :=
  recover97 c1990g10 [(525728,60363),(527152,60363),(527376,60363),(527536,60385),(527616,60400),(527808,60434),(528128,60490),(528240,60509),(528704,60584),(528784,60598),(528896,60619),(529520,60726),(529696,60750),(529920,60783),(530128,60821),(530224,60835)] [(452,624),(452,624),(452,624),(17,452),(25,452),(50,452),(70,452),(79,452),(102,452),(105,452),(110,452),(115,452),(119,452),(124,452),(129,452),(131,452)] (by decide +kernel) (by decide +kernel)
private def c1990g11 := [(530336,62155),(530416,62164),(530480,62178),(530512,62181),(530576,62190),(530752,62223),(530816,62232),(530912,62247)]
private theorem c1990g11OK : p271.wheel.CapTable c1990g11 :=
  recover97 c1990g11 [(530336,60850),(530416,60859),(530480,60873),(530512,60876),(530576,60885),(530752,60918),(530816,60927),(530912,60941)] [(133,452),(134,452),(135,452),(136,452),(137,452),(141,452),(142,452),(144,452)] (by decide +kernel) (by decide +kernel)
private def c1990g12Quotes : List (ℕ×ℕ) := [(5,62268),(4,62286),(18,62292),(12,62322),(9,62340),(7,62366),(9,62380),(5,62403),(27,62410),(10,62453),(1,62471),(4,62478),(10,62494),(12,62509),(15,62528),(0,62562)]
private def c1990g12 := absTableU 16 33193 c1990g12Quotes
private theorem c1990g12OK : p271.wheel.CapTable c1990g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 33193 c1990g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g13 := [(535776,62582),(536080,62638),(536304,62678),(536320,62681),(536528,62717),(536992,62796),(537328,62851),(537376,62896),(537408,62929),(538256,63006),(538320,63016),(538704,63076),(538864,63102),(538928,63111),(539024,63128)]
private theorem c1990g13OK : p271.wheel.CapTable c1990g13 :=
  recover97 c1990g13 [(535776,61262),(536080,61318),(536304,61356),(536320,61359),(536528,61395),(536992,61472),(537328,61527),(537376,61573),(537408,61605),(538256,61680),(538320,61690),(538704,61749),(538864,61775),(538928,61784),(539024,61801)] [(453,624),(38,453),(56,453),(57,453),(73,453),(99,453),(112,453),(112,453),(112,453),(124,453),(125,453),(133,453),(136,453),(137,453),(139,453)] (by decide +kernel) (by decide +kernel)
private def c1990g14Quotes : List (ℕ×ℕ) := [(0,63240)]
private def c1990g14 := absTableU 16 33736 c1990g14Quotes
private theorem c1990g14OK : p271.wheel.CapTable c1990g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 33736 c1990g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g15 := [(539824,63248)]
private theorem c1990g15OK : p271.wheel.CapTable c1990g15 :=
  recover97 c1990g15 [(539824,61921)] [(152,453)] (by decide +kernel) (by decide +kernel)
private def c1990g16Quotes : List (ℕ×ℕ) := [(23,63296),(13,63325),(25,63347),(31,63391),(10,63443),(2,63462),(5,63470),(0,63486)]
private def c1990g16 := absTableU 16 33772 c1990g16Quotes
private theorem c1990g16OK : p271.wheel.CapTable c1990g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 33772 c1990g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g17 := [(543024,63507),(544368,63519),(544848,63609),(544912,63620),(545232,63677),(545312,63689),(545504,63719),(545856,63780),(545904,63822),(546496,63889),(546800,63937),(547152,63999),(547408,64031),(547728,64082)]
private theorem c1990g17OK : p271.wheel.CapTable c1990g17 :=
  recover97 c1990g17 [(543024,62175),(544368,62184),(544848,62272),(544912,62283),(545232,62339),(545312,62351),(545504,62381),(545856,62440),(545904,62482),(546496,62548),(546800,62593),(547152,62655),(547408,62688),(547728,62739)] [(454,624),(4,454),(57,454),(61,454),(85,454),(89,454),(98,454),(112,454),(112,454),(117,454),(124,454),(131,454),(136,454),(142,454)] (by decide +kernel) (by decide +kernel)
private def c1990g18Quotes : List (ℕ×ℕ) := [(13,64165),(13,64197),(23,64217),(19,64254),(24,64282),(11,64335),(43,64362),(0,64429)]
private def c1990g18 := absTableU 16 34272 c1990g18Quotes
private theorem c1990g18OK : p271.wheel.CapTable c1990g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34272 c1990g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g19 := [(552944,64446),(553296,64511),(553664,64575),(553904,64617),(554224,64670),(554544,64771),(555232,64839),(555824,64934),(556128,64988),(556160,64994)]
private theorem c1990g19OK : p271.wheel.CapTable c1990g19 :=
  recover97 c1990g19 [(552944,63089),(553296,63154),(553664,63218),(553904,63259),(554224,63310),(554544,63410),(555232,63476),(555824,63569),(556128,63622),(556160,63628)] [(455,624),(46,455),(71,455),(87,455),(102,455),(112,455),(119,455),(132,455),(138,455),(139,455)] (by decide +kernel) (by decide +kernel)
private def c1990g20Quotes : List (ℕ×ℕ) := [(5,65098),(35,65105),(21,65179),(26,65213),(44,65267),(46,65342),(26,65425),(1,65468),(0,65471)]
private def c1990g20 := absTableU 16 34812 c1990g20Quotes
private theorem c1990g20OK : p271.wheel.CapTable c1990g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 34812 c1990g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1990g21 := [(562896,65556),(563152,65606),(563728,65706),(565632,66023)]
private theorem c1990g21OK : p271.wheel.CapTable c1990g21 :=
  recover97 c1990g21 [(562896,64174),(563152,64223),(563728,64322),(565632,64635)] [(6,456),(40,456),(83,456),(131,456)] (by decide +kernel) (by decide +kernel)
private def c1990g22Quotes : List (ℕ×ℕ) := [(128,66158),(62,66363),(0,66487)]
private def c1990g22 := absTableU 16 35414 c1990g22Quotes
private theorem c1990g22OK : p271.wheel.CapTable c1990g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 35414 c1990g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1990 := ((((c1990g0 ++ c1990g1) ++ (c1990g2 ++ (c1990g3 ++ c1990g4))) ++ ((c1990g5 ++ (c1990g6 ++ c1990g7)) ++ (c1990g8 ++ (c1990g9 ++ c1990g10)))) ++ (((c1990g11 ++ (c1990g12 ++ c1990g13)) ++ (c1990g14 ++ (c1990g15 ++ c1990g16))) ++ ((c1990g17 ++ (c1990g18 ++ c1990g19)) ++ (c1990g20 ++ (c1990g21 ++ c1990g22)))))
theorem paid1990 : PrimeHeightJob row job step1990 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1990g0OK c1990g1OK) (PhysicalCap.append c1990g2OK (PhysicalCap.append c1990g3OK c1990g4OK))) (PhysicalCap.append (PhysicalCap.append c1990g5OK (PhysicalCap.append c1990g6OK c1990g7OK)) (PhysicalCap.append c1990g8OK (PhysicalCap.append c1990g9OK c1990g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1990g11OK (PhysicalCap.append c1990g12OK c1990g13OK)) (PhysicalCap.append c1990g14OK (PhysicalCap.append c1990g15OK c1990g16OK))) (PhysicalCap.append (PhysicalCap.append c1990g17OK (PhysicalCap.append c1990g18OK c1990g19OK)) (PhysicalCap.append c1990g20OK (PhysicalCap.append c1990g21OK c1990g22OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1990 rfl (by decide +kernel) (by decide +kernel)
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1346967665470000000 243492000000 765592319000000
private def c1992g0 := [(465024,54882),(465456,54958),(465952,55066),(466624,55149),(466912,55194)]
private theorem c1992g0OK : p271.wheel.CapTable c1992g0 :=
  recover97 c1992g0 [(465024,53729),(465456,53802),(465952,53908),(466624,53991),(466912,54036)] [(88,444),(108,444),(113,444),(126,444),(132,444)] (by decide +kernel) (by decide +kernel)
private def c1992g1Quotes : List (ℕ×ℕ) := [(8,55248),(14,55268),(16,55298),(6,55327),(22,55341),(5,55385),(7,55389),(14,55407),(10,55430),(15,55459),(0,55484),(2,55487),(0,55490)]
private def c1992g1 := absTableU 16 29206 c1992g1Quotes
private theorem c1992g1OK : p271.wheel.CapTable c1992g1 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 29206 c1992g1Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g2 := [(471376,55517),(471552,55530),(471776,55573),(472288,55663),(472816,55750),(473056,55813),(473104,55861),(473840,55922),(473952,55941),(474048,55958),(474480,56020),(474592,56039),(474752,56071),(474880,56087),(474960,56096),(474976,56101)]
private theorem c1992g2OK : p271.wheel.CapTable c1992g2 :=
  recover97 c1992g2 [(471376,54349),(471552,54361),(471776,54404),(472288,54493),(472816,54578),(473056,54640),(473104,54688),(473840,54748),(473952,54767),(474048,54784),(474480,54845),(474592,54864),(474752,54896),(474880,54913),(474960,54922),(474976,54927)] [(445,624),(7,445),(37,445),(78,445),(104,445),(112,445),(112,445),(121,445),(124,445),(126,445),(134,445),(136,445),(140,445),(142,445),(143,445),(144,445)] (by decide +kernel) (by decide +kernel)
private def c1992g3 := [(475216,56140)]
private theorem c1992g3OK : p271.wheel.CapTable c1992g3 :=
  recover97 c1992g3 [(475216,54966)] [(148,445)] (by decide +kernel) (by decide +kernel)
private def c1992g4Quotes : List (ℕ×ℕ) := [(8,56165),(0,56173),(2,56176),(4,56183),(10,56190),(9,56217),(5,56226),(4,56231),(0,56241),(11,56244),(1,56265),(8,56272),(0,56292),(0,56296),(13,56299),(0,56310)]
private def c1992g4 := absTableU 16 29713 c1992g4Quotes
private theorem c1992g4OK : p271.wheel.CapTable c1992g4 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 29713 c1992g4Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g5Quotes : List (ℕ×ℕ) := [(0,56316)]
private def c1992g5 := absTableU 16 29805 c1992g5Quotes
private theorem c1992g5OK : p271.wheel.CapTable c1992g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 29805 c1992g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g6 := [(477984,56348),(478944,56350),(479024,56353),(479312,56409),(479472,56439),(479888,56511),(480384,56590),(480448,56603),(481040,56705),(481136,56722),(481248,56741),(481408,56760),(481552,56787),(481760,56819),(481856,56834),(481952,56848)]
private theorem c1992g6OK : p271.wheel.CapTable c1992g6 :=
  recover97 c1992g6 [(477984,55164),(478944,55164),(479024,55167),(479312,55222),(479472,55251),(479888,55323),(480384,55402),(480448,55415),(481040,55516),(481136,55532),(481248,55551),(481408,55570),(481552,55597),(481760,55629),(481856,55644),(481952,55658)] [(446,624),(446,624),(446,624),(40,446),(51,446),(83,446),(106,446),(109,446),(113,446),(116,446),(118,446),(122,446),(125,446),(130,446),(132,446),(133,446)] (by decide +kernel) (by decide +kernel)
private def c1992g7 := [(482000,56851)]
private theorem c1992g7OK : p271.wheel.CapTable c1992g7 :=
  recover97 c1992g7 [(482000,55660)] [(134,446)] (by decide +kernel) (by decide +kernel)
private def c1992g8Quotes : List (ℕ×ℕ) := [(0,56883),(8,56886),(7,56903),(8,56917),(13,56930),(2,56953),(0,56962),(5,56965),(7,56979),(9,56993),(11,57013),(0,57024),(8,57027),(1,57040),(7,57046),(0,57069)]
private def c1992g8 := absTableU 16 30137 c1992g8Quotes
private theorem c1992g8OK : p271.wheel.CapTable c1992g8 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 30137 c1992g8Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g9Quotes : List (ℕ×ℕ) := [(1,57079),(18,57083),(8,57109),(11,57120),(0,57145),(9,57150),(2,57169),(1,57179),(7,57183),(13,57190),(2,57210),(5,57217),(0,57230)]
private def c1992g9 := absTableU 16 30241 c1992g9Quotes
private theorem c1992g9OK : p271.wheel.CapTable c1992g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 30241 c1992g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g10 := [(487104,57235),(487168,57247),(487264,57270),(487504,57315),(487648,57336),(487936,57387),(488016,57399),(488448,57470),(488608,57499),(488640,57504),(489088,57592),(489296,57613),(489392,57627),(489600,57660),(489648,57670),(489808,57700)]
private theorem c1992g10OK : p271.wheel.CapTable c1992g10 :=
  recover97 c1992g10 [(487104,56033),(487168,56045),(487264,56068),(487504,56112),(487648,56133),(487936,56184),(488016,56196),(488448,56266),(488608,56294),(488640,56298),(489088,56385),(489296,56406),(489392,56420),(489600,56451),(489648,56461),(489808,56491)] [(447,624),(7,447),(23,447),(50,447),(58,447),(80,447),(84,447),(105,447),(111,447),(112,447),(113,447),(117,447),(119,447),(124,447),(125,447),(129,447)] (by decide +kernel) (by decide +kernel)
private def c1992g11 := [(490096,57739)]
private theorem c1992g11OK : p271.wheel.CapTable c1992g11 :=
  recover97 c1992g11 [(490096,56529)] [(134,447)] (by decide +kernel) (by decide +kernel)
private def c1992g12Quotes : List (ℕ×ℕ) := [(1,57768),(0,57775)]
private def c1992g12 := absTableU 16 30642 c1992g12Quotes
private theorem c1992g12OK : p271.wheel.CapTable c1992g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 30642 c1992g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g13 := [(490416,57795)]
private theorem c1992g13OK : p271.wheel.CapTable c1992g13 :=
  recover97 c1992g13 [(490416,56584)] [(140,447)] (by decide +kernel) (by decide +kernel)
private def c1992g14Quotes : List (ℕ×ℕ) := [(5,57805),(9,57815),(1,57829),(1,57836),(16,57843),(2,57860),(2,57871),(5,57881),(1,57890),(4,57897),(3,57909),(9,57923),(0,57940),(5,57941),(1,57951),(0,57955)]
private def c1992g14 := absTableU 16 30657 c1992g14Quotes
private theorem c1992g14OK : p271.wheel.CapTable c1992g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 30657 c1992g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g15Quotes : List (ℕ×ℕ) := [(13,57959),(3,57977),(1,57990),(3,57997),(2,58005),(1,58012),(4,58018),(6,58032),(2,58039),(3,58045),(0,58058)]
private def c1992g15 := absTableU 16 30747 c1992g15Quotes
private theorem c1992g15OK : p271.wheel.CapTable c1992g15 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 30747 c1992g15Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g16 := [(494784,58072),(494832,58083),(494880,58093),(495072,58129),(495104,58134),(495168,58149),(495392,58186),(495696,58238),(495760,58250),(496240,58332),(496336,58361),(496880,58437),(497216,58487),(497408,58525),(497456,58529),(497552,58544)]
private theorem c1992g16OK : p271.wheel.CapTable c1992g16 :=
  recover97 c1992g16 [(494784,56851),(494832,56862),(494880,56872),(495072,56908),(495104,56913),(495168,56928),(495392,56964),(495696,57015),(495760,57026),(496240,57107),(496336,57136),(496880,57214),(497216,57261),(497408,57298),(497456,57302),(497552,57316)] [(448,624),(6,448),(16,448),(39,448),(43,448),(50,448),(64,448),(85,448),(88,448),(110,448),(112,448),(115,448),(123,448),(127,448),(128,448),(130,448)] (by decide +kernel) (by decide +kernel)
private def c1992g17 := [(497664,58563),(497872,58592),(498064,58627),(498272,58660)]
private theorem c1992g17OK : p271.wheel.CapTable c1992g17 :=
  recover97 c1992g17 [(497664,57335),(497872,57364),(498064,57398),(498272,57429)] [(132,448),(136,448),(140,448),(144,448)] (by decide +kernel) (by decide +kernel)
private def c1992g18Quotes : List (ℕ×ℕ) := [(4,58672),(16,58688),(9,58715),(5,58736),(15,58752),(4,58781),(13,58792),(8,58810),(28,58825),(12,58866),(25,58897),(0,58931)]
private def c1992g18 := absTableU 16 31148 c1992g18Quotes
private theorem c1992g18OK : p271.wheel.CapTable c1992g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 31148 c1992g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g19 := [(500896,58938),(502672,58946),(502880,58987),(503120,59032),(503232,59052),(503280,59059),(503392,59079),(503856,59152),(504240,59259),(504256,59275),(504672,59298),(504768,59312),(504784,59315),(505168,59374),(505584,59434)]
private theorem c1992g19OK : p271.wheel.CapTable c1992g19 :=
  recover97 c1992g19 [(500896,57701),(502672,57706),(502880,57746),(503120,57789),(503232,57809),(503280,57816),(503392,57836),(503856,57911),(504240,58016),(504256,58032),(504672,58053),(504768,58066),(504784,58069),(505168,58129),(505584,58188)] [(449,624),(0,449),(30,449),(52,449),(61,449),(65,449),(73,449),(99,449),(112,449),(112,449),(113,449),(115,449),(116,449),(125,449),(133,449)] (by decide +kernel) (by decide +kernel)
private def c1992g20Quotes : List (ℕ×ℕ) := [(8,59499),(15,59519),(12,59554),(24,59581),(21,59620),(1,59658),(8,59661),(46,59674),(20,59759),(7,59789),(0,59813)]
private def c1992g20 := absTableU 16 31626 c1992g20Quotes
private theorem c1992g20OK : p271.wheel.CapTable c1992g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 31626 c1992g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g21 := [(510928,59851),(511152,59897),(511728,59998),(512080,60057),(512464,60122),(512768,60209),(513408,60276)]
private theorem c1992g21OK : p271.wheel.CapTable c1992g21 :=
  recover97 c1992g21 [(510928,58592),(511152,58637),(511728,58736),(512080,58795),(512464,58859),(512768,58944),(513408,59010)] [(450,624),(30,450),(78,450),(97,450),(112,450),(113,450),(124,450)] (by decide +kernel) (by decide +kernel)
private def c1992g22Quotes : List (ℕ×ℕ) := [(18,60347),(29,60387),(55,60432),(21,60525),(60,60560),(9,60675),(0,60703)]
private def c1992g22 := absTableU 16 32124 c1992g22Quotes
private theorem c1992g22OK : p271.wheel.CapTable c1992g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32124 c1992g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g23 := [(518896,60743),(519280,60806),(519648,60873),(519728,60887),(521664,61206),(521936,61243)]
private theorem c1992g23OK : p271.wheel.CapTable c1992g23 :=
  recover97 c1992g23 [(518896,59462),(519280,59525),(519648,59591),(519728,59604),(521664,59920),(521936,59958)] [(451,624),(44,451),(71,451),(77,451),(129,451),(134,451)] (by decide +kernel) (by decide +kernel)
private def c1992g24Quotes : List (ℕ×ℕ) := [(88,61315),(45,61476),(0,61549)]
private def c1992g24 := absTableU 16 32654 c1992g24Quotes
private theorem c1992g24OK : p271.wheel.CapTable c1992g24 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 32654 c1992g24Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1992g25 := [(527504,61679),(529456,62019)]
private theorem c1992g25OK : p271.wheel.CapTable c1992g25 :=
  recover97 c1992g25 [(527504,60379),(529456,60715)] [(11,452),(113,452)] (by decide +kernel) (by decide +kernel)
def box1992 := ((((c1992g0 ++ (c1992g1 ++ c1992g2)) ++ (c1992g3 ++ (c1992g4 ++ c1992g5))) ++ ((c1992g6 ++ (c1992g7 ++ c1992g8)) ++ ((c1992g9 ++ c1992g10) ++ (c1992g11 ++ c1992g12)))) ++ (((c1992g13 ++ (c1992g14 ++ c1992g15)) ++ (c1992g16 ++ (c1992g17 ++ c1992g18))) ++ ((c1992g19 ++ (c1992g20 ++ c1992g21)) ++ ((c1992g22 ++ c1992g23) ++ (c1992g24 ++ c1992g25)))))
theorem paid1992 : PrimeHeightJob row job step1992 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1992g0OK (PhysicalCap.append c1992g1OK c1992g2OK)) (PhysicalCap.append c1992g3OK (PhysicalCap.append c1992g4OK c1992g5OK))) (PhysicalCap.append (PhysicalCap.append c1992g6OK (PhysicalCap.append c1992g7OK c1992g8OK)) (PhysicalCap.append (PhysicalCap.append c1992g9OK c1992g10OK) (PhysicalCap.append c1992g11OK c1992g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1992g13OK (PhysicalCap.append c1992g14OK c1992g15OK)) (PhysicalCap.append c1992g16OK (PhysicalCap.append c1992g17OK c1992g18OK))) (PhysicalCap.append (PhysicalCap.append c1992g19OK (PhysicalCap.append c1992g20OK c1992g21OK)) (PhysicalCap.append (PhysicalCap.append c1992g22OK c1992g23OK) (PhysicalCap.append c1992g24OK c1992g25OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1992 rfl (by decide +kernel) (by decide +kernel)
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1327149203189000000 242933000000 765006636000000
private def c1994g0Quotes : List (ℕ×ℕ) := [(76,50636),(78,50704),(29,50776),(55,50807),(27,50850),(72,50864),(10,50930),(44,50941),(41,50979),(2,51021),(21,51026),(67,51048),(7,51103),(18,51111),(23,51121),(0,51151)]
private def c1994g0 := absTableU 8 53980 c1994g0Quotes
private theorem c1994g0OK : p271.wheel.CapTable c1994g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53980 c1994g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g1Quotes : List (ℕ×ℕ) := [(4,51183),(24,51188),(27,51208),(27,51231),(10,51256),(4,51269),(57,51276),(6,51324),(2,51333),(1,51337),(32,51340),(13,51364),(24,51376),(17,51397),(16,51416),(0,51432)]
private def c1994g1 := absTableU 8 54600 c1994g1Quotes
private theorem c1994g1OK : p271.wheel.CapTable c1994g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 54600 c1994g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g2Quotes : List (ℕ×ℕ) := [(26,51447),(3,51464),(18,51469),(17,51486),(10,51497),(39,51502),(1,51541),(2,51544),(13,51547),(10,51557),(37,51567),(1,51599),(9,51602),(21,51611),(41,51624),(0,51658)]
private def c1994g2 := absTableU 8 54889 c1994g2Quotes
private theorem c1994g2OK : p271.wheel.CapTable c1994g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 54889 c1994g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g3Quotes : List (ℕ×ℕ) := [(18,51672),(3,51682),(2,51685),(16,51687),(21,51705),(2,51720),(5,51725),(41,51730),(14,51775),(24,51789),(10,51808),(15,51817),(4,51824),(5,51831),(6,51838),(0,51847)]
private def c1994g3 := absTableU 8 55163 c1994g3Quotes
private theorem c1994g3OK : p271.wheel.CapTable c1994g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55163 c1994g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g4Quotes : List (ℕ×ℕ) := [(12,51848),(18,51862),(12,51886),(19,51898),(18,51916),(3,51942),(18,51945),(5,51957),(4,51958),(15,51961),(1,51977),(22,51980),(31,51997),(7,52021),(12,52029),(0,52041)]
private def c1994g4 := absTableU 8 55367 c1994g4Quotes
private theorem c1994g4OK : p271.wheel.CapTable c1994g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55367 c1994g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g5Quotes : List (ℕ×ℕ) := [(6,52044),(16,52051),(9,52065),(9,52074),(4,52086),(24,52092),(5,52109),(9,52114),(21,52129),(8,52143),(6,52153),(3,52156),(34,52162),(2,52191),(15,52197),(0,52207)]
private def c1994g5 := absTableU 8 55581 c1994g5Quotes
private theorem c1994g5OK : p271.wheel.CapTable c1994g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55581 c1994g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g6Quotes : List (ℕ×ℕ) := [(6,52209),(11,52215),(9,52230),(28,52238),(6,52261),(1,52269),(2,52273),(20,52276),(29,52286),(3,52312),(0,52316),(5,52319),(21,52327),(10,52347),(1,52356),(0,52358)]
private def c1994g6 := absTableU 8 55772 c1994g6Quotes
private theorem c1994g6OK : p271.wheel.CapTable c1994g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55772 c1994g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g7Quotes : List (ℕ×ℕ) := [(9,52363),(9,52374),(0,52381),(16,52383),(16,52399),(3,52410),(10,52417),(0,52425),(0,52426),(21,52428),(0,52450),(30,52453),(16,52473),(16,52491),(1,52511),(0,52513)]
private def c1994g7 := absTableU 8 55950 c1994g7Quotes
private theorem c1994g7OK : p271.wheel.CapTable c1994g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55950 c1994g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g8Quotes : List (ℕ×ℕ) := [(22,52521),(6,52536),(2,52546),(30,52552),(3,52575),(3,52581),(11,52586),(8,52595),(2,52598),(9,52602),(23,52614),(7,52633),(7,52643),(4,52649),(23,52656),(0,52668)]
private def c1994g8 := absTableU 8 56124 c1994g8Quotes
private theorem c1994g8OK : p271.wheel.CapTable c1994g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56124 c1994g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g9Quotes : List (ℕ×ℕ) := [(6,52670),(6,52674),(10,52687),(8,52697),(31,52704),(2,52728),(8,52732),(0,52743),(18,52744),(3,52762),(1,52767),(6,52768),(8,52776),(6,52786),(12,52791),(0,52799)]
private def c1994g9 := absTableU 8 56300 c1994g9Quotes
private theorem c1994g9OK : p271.wheel.CapTable c1994g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56300 c1994g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g10Quotes : List (ℕ×ℕ) := [(0,52803),(16,52805),(47,52819),(0,52856),(11,52858),(17,52871),(14,52889),(1,52902),(1,52904),(4,52907),(12,52915),(9,52930),(20,52934),(0,52945),(0,52947),(0,52949)]
private def c1994g10 := absTableU 8 56451 c1994g10Quotes
private theorem c1994g10OK : p271.wheel.CapTable c1994g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56451 c1994g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g11Quotes : List (ℕ×ℕ) := [(1,52960),(25,52963),(10,52982),(3,52993),(31,52997),(0,53024),(5,53025),(23,53031),(0,53049),(8,53051),(19,53057),(1,53071),(9,53073),(0,53084),(7,53087),(0,53092)]
private def c1994g11 := absTableU 8 56631 c1994g11Quotes
private theorem c1994g11OK : p271.wheel.CapTable c1994g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56631 c1994g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g12Quotes : List (ℕ×ℕ) := [(4,53098),(2,53104),(0,53109),(4,53111),(0,53119),(4,53121),(6,53124),(5,53138),(13,53144),(1,53157),(0,53159),(7,53161),(2,53168),(2,53172),(0,53176),(0,53178)]
private def c1994g12 := absTableU 8 56793 c1994g12Quotes
private theorem c1994g12OK : p271.wheel.CapTable c1994g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56793 c1994g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g13Quotes : List (ℕ×ℕ) := [(0,53191),(2,53192),(6,53195),(2,53200),(2,53202),(12,53207),(4,53216),(2,53223),(25,53225),(19,53241),(1,53258),(9,53259),(3,53266),(5,53267),(3,53271),(0,53274)]
private def c1994g13 := absTableU 8 56876 c1994g13Quotes
private theorem c1994g13OK : p271.wheel.CapTable c1994g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56876 c1994g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g14Quotes : List (ℕ×ℕ) := [(3,53279),(0,53282),(0,53284),(18,53285),(2,53298),(0,53302),(5,53304),(0,53309),(26,53311),(2,53331),(10,53338),(12,53348),(3,53363),(1,53368),(19,53371),(0,53383)]
private def c1994g14 := absTableU 8 56997 c1994g14Quotes
private theorem c1994g14OK : p271.wheel.CapTable c1994g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56997 c1994g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g15Quotes : List (ℕ×ℕ) := [(0,53391),(16,53393),(14,53411),(0,53420),(1,53422),(1,53425),(6,53427),(9,53432),(5,53440),(5,53447),(6,53450),(33,53458),(0,53478),(2,53479),(5,53485),(0,53491)]
private def c1994g15 := absTableU 8 57123 c1994g15Quotes
private theorem c1994g15OK : p271.wheel.CapTable c1994g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57123 c1994g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g16Quotes : List (ℕ×ℕ) := [(1,53492),(22,53496),(25,53521),(6,53535),(1,53546),(11,53550),(11,53560),(5,53572),(4,53582),(18,53589),(9,53606),(6,53613),(1,53618),(7,53620),(5,53628),(0,53634)]
private def c1994g16 := absTableU 8 57242 c1994g16Quotes
private theorem c1994g16OK : p271.wheel.CapTable c1994g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57242 c1994g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g17Quotes : List (ℕ×ℕ) := [(0,53640),(18,53641),(1,53657),(7,53660),(19,53664),(21,53681),(0,53695),(2,53697),(12,53703),(10,53712),(0,53720),(4,53723),(1,53729),(13,53732),(28,53737),(0,53744)]
private def c1994g17 := absTableU 8 57395 c1994g17Quotes
private theorem c1994g17OK : p271.wheel.CapTable c1994g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57395 c1994g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g18Quotes : List (ℕ×ℕ) := [(0,53746),(25,53748),(0,53777),(30,53779),(4,53817),(20,53820),(14,53834),(8,53846),(16,53854),(3,53860),(12,53865),(1,53877),(5,53880),(8,53888),(1,53895),(0,53898)]
private def c1994g18 := absTableU 8 57547 c1994g18Quotes
private theorem c1994g18OK : p271.wheel.CapTable c1994g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57547 c1994g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g19Quotes : List (ℕ×ℕ) := [(25,53916),(8,53946),(1,53954),(1,53956),(5,53957),(7,53962),(19,53969),(1,53985),(3,53988),(6,53995),(38,54000),(8,54024),(20,54036),(12,54054),(22,54070),(0,54088)]
private def c1994g19 := absTableU 8 57727 c1994g19Quotes
private theorem c1994g19OK : p271.wheel.CapTable c1994g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57727 c1994g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g20Quotes : List (ℕ×ℕ) := [(6,54093),(32,54106),(0,54130),(12,54132),(3,54138),(17,54147),(18,54161),(12,54178),(10,54188),(5,54199),(2,54206),(16,54211),(0,54224),(8,54225),(28,54233),(0,54255)]
private def c1994g20 := absTableU 8 57922 c1994g20Quotes
private theorem c1994g20OK : p271.wheel.CapTable c1994g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 57922 c1994g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g21Quotes : List (ℕ×ℕ) := [(10,54259),(10,54266),(16,54275),(11,54289),(0,54302),(9,54304),(17,54313),(31,54322),(1,54344),(5,54347),(16,54354),(41,54377),(33,54414),(0,54435),(9,54436),(0,54449)]
private def c1994g21 := absTableU 8 58108 c1994g21Quotes
private theorem c1994g21OK : p271.wheel.CapTable c1994g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 58108 c1994g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g22Quotes : List (ℕ×ℕ) := [(19,54453),(3,54471),(5,54479),(3,54487),(21,54492),(1,54504),(23,54507),(1,54535),(20,54538),(1,54555),(2,54559),(13,54561),(2,54574),(87,54578),(1,54653),(0,54655)]
private def c1994g22 := absTableU 8 58334 c1994g22Quotes
private theorem c1994g22OK : p271.wheel.CapTable c1994g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 58334 c1994g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g23Quotes : List (ℕ×ℕ) := [(19,54656),(9,54666),(2,54674),(6,54679),(6,54685),(6,54696),(54,54703),(3,54752),(6,54758),(39,54764),(9,54793),(0,54801),(2,54804),(28,54808),(2,54837),(0,54843)]
private def c1994g23 := absTableU 8 58552 c1994g23Quotes
private theorem c1994g23OK : p271.wheel.CapTable c1994g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 58552 c1994g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g24Quotes : List (ℕ×ℕ) := [(0,54865),(17,54867),(4,54885),(60,54890),(36,54935),(0,54970),(12,54972),(4,54983),(33,54985),(25,55004),(24,55029),(0,55045),(24,55047),(7,55069),(16,55077),(0,55096)]
private def c1994g24 := absTableU 8 58790 c1994g24Quotes
private theorem c1994g24OK : p271.wheel.CapTable c1994g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 58790 c1994g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g25Quotes : List (ℕ×ℕ) := [(3,55110),(33,55116),(1,55144),(99,55147),(10,55242),(5,55251),(8,55259),(18,55272),(31,55290),(32,55322),(1,55338),(16,55341),(32,55355),(44,55387),(6,55419),(0,55427)]
private def c1994g25 := absTableU 8 59099 c1994g25Quotes
private theorem c1994g25OK : p271.wheel.CapTable c1994g25 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 59099 c1994g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g26Quotes : List (ℕ×ℕ) := [(13,55482),(55,55493),(38,55539),(32,55572),(8,55602),(6,55603),(47,55613),(66,55665),(25,55720),(5,55748),(44,55753),(8,55797),(9,55806),(82,55819),(102,55885),(0,55973)]
private def c1994g26 := absTableU 8 59509 c1994g26Quotes
private theorem c1994g26OK : p271.wheel.CapTable c1994g26 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 59509 c1994g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g27Quotes : List (ℕ×ℕ) := [(5,55974),(34,55983),(29,56015),(23,56039),(153,56056),(20,56183),(32,56207),(11,56231),(37,56242),(134,56291),(67,56410),(21,56462),(87,56477),(80,56556),(121,56634),(0,56730)]
private def c1994g27 := absTableU 8 60067 c1994g27Quotes
private theorem c1994g27OK : p271.wheel.CapTable c1994g27 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 60067 c1994g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1994g28Quotes : List (ℕ×ℕ) := [(115,56734),(54,56829),(150,56876),(153,57010),(91,57153),(0,57218)]
private def c1994g28 := absTableU 8 60940 c1994g28Quotes
private theorem c1994g28OK : p271.wheel.CapTable c1994g28 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 60940 c1994g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box1994 := ((((c1994g0 ++ (c1994g1 ++ c1994g2)) ++ ((c1994g3 ++ c1994g4) ++ (c1994g5 ++ c1994g6))) ++ ((c1994g7 ++ (c1994g8 ++ c1994g9)) ++ ((c1994g10 ++ c1994g11) ++ (c1994g12 ++ c1994g13)))) ++ (((c1994g14 ++ (c1994g15 ++ c1994g16)) ++ ((c1994g17 ++ c1994g18) ++ (c1994g19 ++ c1994g20))) ++ (((c1994g21 ++ c1994g22) ++ (c1994g23 ++ c1994g24)) ++ ((c1994g25 ++ c1994g26) ++ (c1994g27 ++ c1994g28)))))
theorem paid1994 : PrimeHeightJob row job step1994 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g0OK (PhysicalCap.append c1994g1OK c1994g2OK)) (PhysicalCap.append (PhysicalCap.append c1994g3OK c1994g4OK) (PhysicalCap.append c1994g5OK c1994g6OK))) (PhysicalCap.append (PhysicalCap.append c1994g7OK (PhysicalCap.append c1994g8OK c1994g9OK)) (PhysicalCap.append (PhysicalCap.append c1994g10OK c1994g11OK) (PhysicalCap.append c1994g12OK c1994g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g14OK (PhysicalCap.append c1994g15OK c1994g16OK)) (PhysicalCap.append (PhysicalCap.append c1994g17OK c1994g18OK) (PhysicalCap.append c1994g19OK c1994g20OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g21OK c1994g22OK) (PhysicalCap.append c1994g23OK c1994g24OK)) (PhysicalCap.append (PhysicalCap.append c1994g25OK c1994g26OK) (PhysicalCap.append c1994g27OK c1994g28OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1994 rfl (by decide +kernel) (by decide +kernel)
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1324898462171000000 242376000000 764421848000000
private def c1996g0Quotes : List (ℕ×ℕ) := [(34,47300),(39,47335),(46,47369),(51,47407),(9,47451),(43,47460),(30,47499),(18,47536),(19,47551),(40,47567),(2,47599),(18,47604),(21,47619),(2,47645),(7,47647),(0,47655)]
private def c1996g0 := absTableU 8 50155 c1996g0Quotes
private theorem c1996g0OK : p271.wheel.CapTable c1996g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50155 c1996g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g1Quotes : List (ℕ×ℕ) := [(35,47684),(4,47708),(25,47712),(25,47733),(22,47758),(23,47780),(16,47796),(7,47807),(41,47814),(12,47855),(2,47861),(1,47864),(51,47867),(20,47913),(13,47931),(0,47942)]
private def c1996g1 := absTableU 8 50590 c1996g1Quotes
private theorem c1996g1OK : p271.wheel.CapTable c1996g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50590 c1996g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g2Quotes : List (ℕ×ℕ) := [(23,47943),(12,47966),(26,47977),(20,48000),(12,48024),(14,48029),(31,48041),(15,48066),(1,48076),(14,48079),(32,48101),(1,48122),(20,48124),(9,48141),(7,48150),(0,48155)]
private def c1996g2 := absTableU 8 50904 c1996g2Quotes
private theorem c1996g2OK : p271.wheel.CapTable c1996g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50904 c1996g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g3Quotes : List (ℕ×ℕ) := [(31,48166),(4,48188),(27,48194),(7,48228),(27,48238),(5,48252),(0,48260),(0,48261),(6,48263),(48,48273),(22,48314),(2,48331),(28,48335),(7,48361),(28,48370),(0,48395)]
private def c1996g3 := absTableU 8 51163 c1996g3Quotes
private theorem c1996g3OK : p271.wheel.CapTable c1996g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51163 c1996g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g4Quotes : List (ℕ×ℕ) := [(6,48401),(3,48403),(18,48408),(7,48425),(33,48433),(1,48454),(13,48456),(19,48466),(3,48488),(3,48493),(13,48501),(17,48512),(6,48520),(43,48530),(8,48558),(0,48574)]
private def c1996g4 := absTableU 8 51425 c1996g4Quotes
private theorem c1996g4OK : p271.wheel.CapTable c1996g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51425 c1996g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g5Quotes : List (ℕ×ℕ) := [(4,48581),(0,48589),(9,48590),(24,48598),(13,48623),(29,48625),(8,48656),(9,48661),(0,48673),(5,48675),(0,48679),(26,48680),(6,48707),(8,48711),(10,48720),(0,48726)]
private def c1996g5 := absTableU 8 51637 c1996g5Quotes
private theorem c1996g5OK : p271.wheel.CapTable c1996g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51637 c1996g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g6Quotes : List (ℕ×ℕ) := [(6,48730),(22,48735),(0,48751),(15,48753),(21,48768),(13,48783),(6,48796),(7,48803),(9,48811),(2,48822),(13,48826),(4,48841),(3,48844),(7,48847),(20,48854),(0,48876)]
private def c1996g6 := absTableU 8 51807 c1996g6Quotes
private theorem c1996g6OK : p271.wheel.CapTable c1996g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51807 c1996g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g7Quotes : List (ℕ×ℕ) := [(3,48878),(5,48885),(11,48895),(0,48902),(13,48904),(22,48914),(2,48940),(11,48944),(5,48951),(1,48955),(13,48957),(17,48972),(2,48985),(3,48989),(7,48993),(0,48997)]
private def c1996g7 := absTableU 8 51971 c1996g7Quotes
private theorem c1996g7OK : p271.wheel.CapTable c1996g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51971 c1996g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g8Quotes : List (ℕ×ℕ) := [(0,49011),(0,49014),(5,49015),(13,49021),(2,49031),(26,49034),(3,49052),(9,49057),(5,49069),(17,49074),(12,49083),(9,49104),(6,49112),(6,49119),(0,49129),(0,49131)]
private def c1996g8 := absTableU 8 52125 c1996g8Quotes
private theorem c1996g8OK : p271.wheel.CapTable c1996g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52125 c1996g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g9Quotes : List (ℕ×ℕ) := [(12,49132),(4,49140),(21,49146),(17,49166),(15,49177),(5,49187),(0,49193),(7,49194),(2,49201),(4,49204),(1,49212),(26,49215),(2,49238),(11,49243),(3,49254),(0,49259)]
private def c1996g9 := absTableU 8 52254 c1996g9Quotes
private theorem c1996g9OK : p271.wheel.CapTable c1996g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52254 c1996g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g10Quotes : List (ℕ×ℕ) := [(6,49265),(8,49273),(1,49286),(9,49288),(10,49292),(15,49300),(2,49318),(3,49325),(4,49329),(15,49337),(9,49353),(4,49361),(4,49368),(15,49371),(1,49383),(0,49387)]
private def c1996g10 := absTableU 8 52407 c1996g10Quotes
private theorem c1996g10OK : p271.wheel.CapTable c1996g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52407 c1996g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g11Quotes : List (ℕ×ℕ) := [(4,49390),(5,49393),(6,49394),(7,49402),(0,49409),(4,49411),(15,49416),(1,49427),(2,49431),(16,49435),(3,49447),(5,49450),(11,49460),(1,49472),(5,49473),(0,49476)]
private def c1996g11 := absTableU 8 52538 c1996g11Quotes
private theorem c1996g11OK : p271.wheel.CapTable c1996g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52538 c1996g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g12Quotes : List (ℕ×ℕ) := [(13,49487),(13,49498),(10,49515),(4,49521),(1,49526),(6,49529),(20,49533),(7,49547),(5,49553),(2,49558),(0,49565),(5,49567),(2,49571),(6,49575),(14,49579),(0,49593)]
private def c1996g12 := absTableU 8 52657 c1996g12Quotes
private theorem c1996g12OK : p271.wheel.CapTable c1996g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52657 c1996g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g13Quotes : List (ℕ×ℕ) := [(4,49596),(4,49598),(4,49605),(9,49612),(2,49620),(1,49624),(19,49628),(14,49644),(10,49656),(18,49663),(13,49677),(1,49685),(5,49687),(3,49691),(0,49697),(0,49698)]
private def c1996g13 := absTableU 8 52783 c1996g13Quotes
private theorem c1996g13OK : p271.wheel.CapTable c1996g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52783 c1996g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g14Quotes : List (ℕ×ℕ) := [(2,49704),(6,49709),(4,49716),(4,49719),(11,49724),(13,49740),(5,49750),(3,49756),(1,49761),(9,49762),(0,49765),(11,49766),(0,49776),(5,49779),(16,49785),(0,49801)]
private def c1996g14 := absTableU 8 52911 c1996g14Quotes
private theorem c1996g14OK : p271.wheel.CapTable c1996g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52911 c1996g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g15Quotes : List (ℕ×ℕ) := [(14,49803),(1,49813),(3,49817),(11,49821),(0,49828),(2,49829),(0,49831),(12,49832),(7,49841),(0,49848),(22,49849),(2,49866),(12,49869),(6,49881),(2,49889),(0,49892)]
private def c1996g15 := absTableU 8 53017 c1996g15Quotes
private theorem c1996g15OK : p271.wheel.CapTable c1996g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53017 c1996g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g16Quotes : List (ℕ×ℕ) := [(2,49895),(0,49899),(7,49901),(4,49906),(34,49912),(1,49934),(5,49937),(5,49942),(15,49949),(0,49968),(1,49971),(4,49974),(15,49980),(1,49996),(11,49999),(0,50005)]
private def c1996g16 := absTableU 8 53134 c1996g16Quotes
private theorem c1996g16OK : p271.wheel.CapTable c1996g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53134 c1996g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g17Quotes : List (ℕ×ℕ) := [(5,50015),(4,50023),(25,50029),(0,50043),(4,50044),(1,50053),(0,50054),(10,50057),(10,50064),(17,50078),(15,50087),(2,50101),(0,50107),(12,50109),(14,50120),(0,50125)]
private def c1996g17 := absTableU 8 53269 c1996g17Quotes
private theorem c1996g17OK : p271.wheel.CapTable c1996g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53269 c1996g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g18Quotes : List (ℕ×ℕ) := [(12,50144),(21,50154),(2,50168),(10,50171),(28,50183),(0,50211),(22,50214),(1,50235),(2,50237),(13,50241),(2,50246),(0,50251),(4,50253),(4,50258),(11,50265),(0,50277)]
private def c1996g18 := absTableU 8 53423 c1996g18Quotes
private theorem c1996g18OK : p271.wheel.CapTable c1996g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53423 c1996g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g19Quotes : List (ℕ×ℕ) := [(20,50281),(3,50300),(7,50302),(4,50316),(11,50320),(3,50334),(1,50341),(14,50344),(49,50359),(10,50396),(26,50408),(9,50427),(10,50433),(2,50441),(3,50446),(0,50452)]
private def c1996g19 := absTableU 8 53576 c1996g19Quotes
private theorem c1996g19OK : p271.wheel.CapTable c1996g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53576 c1996g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g20Quotes : List (ℕ×ℕ) := [(5,50455),(1,50457),(21,50460),(1,50482),(29,50484),(2,50501),(1,50506),(35,50508),(17,50533),(25,50545),(1,50570),(4,50573),(26,50581),(0,50596),(15,50598),(0,50618)]
private def c1996g20 := absTableU 8 53766 c1996g20Quotes
private theorem c1996g20OK : p271.wheel.CapTable c1996g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53766 c1996g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g21Quotes : List (ℕ×ℕ) := [(12,50622),(30,50636),(3,50664),(7,50668),(37,50677),(3,50709),(11,50714),(22,50728),(23,50747),(11,50769),(1,50776),(8,50780),(6,50788),(10,50797),(49,50806),(0,50841)]
private def c1996g21 := absTableU 8 53967 c1996g21Quotes
private theorem c1996g21OK : p271.wheel.CapTable c1996g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 53967 c1996g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g22Quotes : List (ℕ×ℕ) := [(13,50845),(27,50858),(11,50875),(21,50888),(0,50900),(9,50902),(0,50912),(24,50914),(47,50935),(8,50978),(0,50991),(9,50993),(13,51001),(7,51014),(24,51019),(0,51047)]
private def c1996g22 := absTableU 8 54217 c1996g22Quotes
private theorem c1996g22OK : p271.wheel.CapTable c1996g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 54217 c1996g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g23Quotes : List (ℕ×ℕ) := [(4,51060),(34,51064),(10,51094),(26,51106),(2,51124),(9,51129),(5,51138),(12,51146),(9,51154),(19,51167),(25,51188),(0,51210),(12,51212),(50,51222),(7,51267),(0,51278)]
private def c1996g23 := absTableU 8 54465 c1996g23Quotes
private theorem c1996g23OK : p271.wheel.CapTable c1996g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 54465 c1996g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g24Quotes : List (ℕ×ℕ) := [(4,51281),(48,51288),(1,51330),(20,51331),(3,51347),(14,51352),(38,51368),(3,51399),(5,51402),(23,51409),(7,51432),(17,51443),(66,51454),(24,51507),(8,51531),(0,51539)]
private def c1996g24 := absTableU 8 54710 c1996g24Quotes
private theorem c1996g24OK : p271.wheel.CapTable c1996g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 54710 c1996g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g25Quotes : List (ℕ×ℕ) := [(17,51586),(7,51602),(15,51608),(11,51621),(67,51630),(8,51682),(13,51690),(12,51703),(37,51712),(6,51754),(82,51765),(33,51824),(12,51862),(2,51877),(36,51881),(0,51918)]
private def c1996g25 := absTableU 8 55060 c1996g25Quotes
private theorem c1996g25OK : p271.wheel.CapTable c1996g25 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55060 c1996g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g26Quotes : List (ℕ×ℕ) := [(14,51921),(31,51939),(29,51960),(20,51988),(45,52006),(28,52041),(57,52069),(0,52122),(19,52123),(10,52138),(17,52147),(73,52166),(39,52229),(66,52261),(6,52316),(0,52327)]
private def c1996g26 := absTableU 8 55435 c1996g26Quotes
private theorem c1996g26OK : p271.wheel.CapTable c1996g26 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55435 c1996g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g27Quotes : List (ℕ×ℕ) := [(39,52341),(59,52375),(104,52426),(28,52522),(35,52547),(5,52579),(56,52588),(7,52633),(154,52643),(67,52785),(44,52834),(8,52871),(173,52884),(33,53031),(60,53057),(0,53121)]
private def c1996g27 := absTableU 8 55921 c1996g27Quotes
private theorem c1996g27OK : p271.wheel.CapTable c1996g27 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 55921 c1996g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1996g28Quotes : List (ℕ×ℕ) := [(158,53253),(49,53384),(0,53432)]
private def c1996g28 := absTableU 8 56955 c1996g28Quotes
private theorem c1996g28OK : p271.wheel.CapTable c1996g28 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 56955 c1996g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box1996 := ((((c1996g0 ++ (c1996g1 ++ c1996g2)) ++ ((c1996g3 ++ c1996g4) ++ (c1996g5 ++ c1996g6))) ++ ((c1996g7 ++ (c1996g8 ++ c1996g9)) ++ ((c1996g10 ++ c1996g11) ++ (c1996g12 ++ c1996g13)))) ++ (((c1996g14 ++ (c1996g15 ++ c1996g16)) ++ ((c1996g17 ++ c1996g18) ++ (c1996g19 ++ c1996g20))) ++ (((c1996g21 ++ c1996g22) ++ (c1996g23 ++ c1996g24)) ++ ((c1996g25 ++ c1996g26) ++ (c1996g27 ++ c1996g28)))))
theorem paid1996 : PrimeHeightJob row job step1996 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g0OK (PhysicalCap.append c1996g1OK c1996g2OK)) (PhysicalCap.append (PhysicalCap.append c1996g3OK c1996g4OK) (PhysicalCap.append c1996g5OK c1996g6OK))) (PhysicalCap.append (PhysicalCap.append c1996g7OK (PhysicalCap.append c1996g8OK c1996g9OK)) (PhysicalCap.append (PhysicalCap.append c1996g10OK c1996g11OK) (PhysicalCap.append c1996g12OK c1996g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g14OK (PhysicalCap.append c1996g15OK c1996g16OK)) (PhysicalCap.append (PhysicalCap.append c1996g17OK c1996g18OK) (PhysicalCap.append c1996g19OK c1996g20OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g21OK c1996g22OK) (PhysicalCap.append c1996g23OK c1996g24OK)) (PhysicalCap.append (PhysicalCap.append c1996g25OK c1996g26OK) (PhysicalCap.append c1996g27OK c1996g28OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step1996 rfl (by decide +kernel) (by decide +kernel)
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1322921438427000000 241821000000 763837953000000
private def c1998g0Quotes : List (ℕ×ℕ) := [(49,44196),(64,44235),(59,44285),(2,44344),(50,44346),(13,44392),(45,44407),(21,44442),(28,44468),(14,44491),(29,44500),(7,44533),(29,44535),(32,44561),(23,44584),(0,44604)]
private def c1998g0 := absTableU 8 46638 c1998g0Quotes
private theorem c1998g0OK : p271.wheel.CapTable c1998g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46638 c1998g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g1Quotes : List (ℕ×ℕ) := [(11,44627),(6,44640),(38,44645),(1,44691),(14,44694),(4,44705),(33,44711),(38,44735),(5,44767),(4,44775),(14,44777),(0,44788),(48,44790),(0,44836),(6,44838),(0,44845)]
private def c1998g1 := absTableU 8 47144 c1998g1Quotes
private theorem c1998g1OK : p271.wheel.CapTable c1998g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47144 c1998g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g2Quotes : List (ℕ×ℕ) := [(10,44859),(9,44869),(17,44883),(8,44904),(10,44910),(14,44921),(0,44938),(18,44940),(6,44952),(6,44958),(8,44964),(15,44972),(9,44984),(9,44997),(5,45003),(0,45012)]
private def c1998g2 := absTableU 8 47392 c1998g2Quotes
private theorem c1998g2OK : p271.wheel.CapTable c1998g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47392 c1998g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g3Quotes : List (ℕ×ℕ) := [(22,45015),(0,45037),(9,45039),(12,45044),(2,45056),(18,45060),(2,45075),(11,45079),(3,45089),(10,45091),(4,45101),(0,45108),(3,45110),(14,45117),(9,45125),(0,45130)]
private def c1998g3 := absTableU 8 47556 c1998g3Quotes
private theorem c1998g3OK : p271.wheel.CapTable c1998g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47556 c1998g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g4Quotes : List (ℕ×ℕ) := [(13,45143),(1,45154),(19,45158),(3,45172),(1,45175),(0,45177),(25,45180),(10,45206),(11,45218),(5,45229),(12,45231),(0,45238),(18,45240),(1,45254),(1,45256),(0,45258)]
private def c1998g4 := absTableU 8 47698 c1998g4Quotes
private theorem c1998g4OK : p271.wheel.CapTable c1998g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47698 c1998g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g5Quotes : List (ℕ×ℕ) := [(7,45272),(14,45278),(1,45293),(4,45296),(7,45302),(2,45310),(16,45312),(2,45323),(11,45328),(7,45336),(3,45343),(10,45346),(21,45356),(1,45366),(0,45368),(0,45370)]
private def c1998g5 := absTableU 8 47842 c1998g5Quotes
private theorem c1998g5OK : p271.wheel.CapTable c1998g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47842 c1998g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g6Quotes : List (ℕ×ℕ) := [(10,45376),(0,45391),(4,45393),(4,45396),(6,45400),(17,45412),(14,45429),(1,45435),(3,45436),(8,45439),(2,45446),(10,45451),(12,45467),(10,45470),(5,45474),(0,45479)]
private def c1998g6 := absTableU 8 47975 c1998g6Quotes
private theorem c1998g6OK : p271.wheel.CapTable c1998g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47975 c1998g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g7Quotes : List (ℕ×ℕ) := [(5,45492),(9,45495),(8,45510),(13,45517),(14,45523),(4,45539),(15,45542),(1,45551),(13,45554),(13,45570),(4,45578),(5,45583),(13,45591),(10,45599),(22,45608),(0,45627)]
private def c1998g7 := absTableU 8 48108 c1998g7Quotes
private theorem c1998g7OK : p271.wheel.CapTable c1998g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48108 c1998g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g8Quotes : List (ℕ×ℕ) := [(6,45632),(2,45636),(4,45640),(4,45650),(7,45658),(15,45664),(3,45676),(8,45678),(6,45685),(10,45695),(0,45708),(13,45709),(0,45718),(22,45719),(6,45739),(0,45745)]
private def c1998g8 := absTableU 8 48275 c1998g8Quotes
private theorem c1998g8OK : p271.wheel.CapTable c1998g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48275 c1998g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g9Quotes : List (ℕ×ℕ) := [(0,45752),(0,45753),(10,45756),(1,45766),(6,45770),(1,45774),(4,45778),(11,45784),(1,45792),(0,45796),(6,45798),(24,45801),(9,45828),(27,45835),(0,45846),(0,45848)]
private def c1998g9 := absTableU 8 48404 c1998g9Quotes
private theorem c1998g9OK : p271.wheel.CapTable c1998g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48404 c1998g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g10Quotes : List (ℕ×ℕ) := [(6,45853),(8,45860),(1,45876),(19,45877),(3,45892),(1,45897),(2,45900),(20,45902),(1,45915),(3,45918),(8,45921),(20,45929),(3,45946),(0,45952),(19,45954),(0,45965)]
private def c1998g10 := absTableU 8 48522 c1998g10Quotes
private theorem c1998g10OK : p271.wheel.CapTable c1998g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48522 c1998g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g11Quotes : List (ℕ×ℕ) := [(4,45970),(0,45975),(0,45977),(3,45979),(14,45983),(11,46001),(5,46012),(0,46017),(8,46019),(15,46025),(2,46035),(6,46037),(3,46043),(4,46047),(0,46054),(0,46056)]
private def c1998g11 := absTableU 8 48657 c1998g11Quotes
private theorem c1998g11OK : p271.wheel.CapTable c1998g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48657 c1998g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g12Quotes : List (ℕ×ℕ) := [(3,46059),(1,46063),(21,46066),(0,46081),(28,46083),(3,46103),(2,46107),(1,46110),(12,46114),(2,46124),(2,46129),(16,46132),(5,46144),(0,46153),(13,46155),(0,46165)]
private def c1998g12 := absTableU 8 48752 c1998g12Quotes
private theorem c1998g12OK : p271.wheel.CapTable c1998g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48752 c1998g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g13Quotes : List (ℕ×ℕ) := [(5,46173),(5,46178),(11,46180),(15,46193),(8,46202),(0,46216),(0,46218),(0,46219),(1,46220),(11,46223),(10,46234),(5,46241),(1,46247),(0,46252),(0,46254),(0,46256)]
private def c1998g13 := absTableU 8 48883 c1998g13Quotes
private theorem c1998g13OK : p271.wheel.CapTable c1998g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48883 c1998g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g14Quotes : List (ℕ×ℕ) := [(1,46267),(21,46270),(1,46290),(1,46294),(23,46297),(0,46308),(9,46309),(0,46319),(0,46321),(4,46323),(4,46328),(10,46330),(14,46339),(0,46353),(5,46355),(0,46360)]
private def c1998g14 := absTableU 8 48990 c1998g14Quotes
private theorem c1998g14OK : p271.wheel.CapTable c1998g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48990 c1998g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g15Quotes : List (ℕ×ℕ) := [(2,46375),(0,46380),(3,46383),(0,46389),(0,46391),(12,46393),(5,46398),(3,46405),(9,46410),(4,46415),(9,46420),(8,46429),(6,46438),(0,46443),(21,46444),(0,46458)]
private def c1998g15 := absTableU 8 49114 c1998g15Quotes
private theorem c1998g15OK : p271.wheel.CapTable c1998g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49114 c1998g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g16Quotes : List (ℕ×ℕ) := [(3,46461),(0,46469),(2,46471),(1,46480),(4,46483),(2,46485),(11,46490),(1,46497),(0,46501),(1,46503),(4,46506),(0,46509),(0,46511),(0,46512),(0,46514),(0,46515)]
private def c1998g16 := absTableU 8 49219 c1998g16Quotes
private theorem c1998g16OK : p271.wheel.CapTable c1998g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49219 c1998g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g17Quotes : List (ℕ×ℕ) := [(7,46524),(4,46529),(13,46533),(24,46542),(6,46564),(5,46568),(16,46576),(1,46594),(0,46595),(0,46596),(1,46598),(0,46599),(1,46600),(16,46604),(3,46618),(0,46623)]
private def c1998g17 := absTableU 8 49280 c1998g17Quotes
private theorem c1998g17OK : p271.wheel.CapTable c1998g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49280 c1998g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g18Quotes : List (ℕ×ℕ) := [(10,46629),(2,46642),(3,46645),(0,46648),(5,46649),(2,46658),(6,46662),(8,46670),(19,46676),(16,46686),(4,46697),(1,46706),(11,46708),(0,46712),(11,46715),(0,46720)]
private def c1998g18 := absTableU 8 49397 c1998g18Quotes
private theorem c1998g18OK : p271.wheel.CapTable c1998g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49397 c1998g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g19Quotes : List (ℕ×ℕ) := [(4,46730),(19,46738),(0,46748),(0,46750),(3,46751),(14,46756),(8,46772),(7,46781),(3,46788),(8,46794),(5,46799),(5,46807),(4,46812),(1,46824),(7,46826),(0,46831)]
private def c1998g19 := absTableU 8 49521 c1998g19Quotes
private theorem c1998g19OK : p271.wheel.CapTable c1998g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49521 c1998g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g20Quotes : List (ℕ×ℕ) := [(23,46841),(6,46861),(0,46866),(7,46868),(4,46878),(2,46881),(3,46886),(11,46890),(9,46897),(3,46907),(0,46912),(22,46913),(9,46934),(2,46948),(0,46950),(0,46951)]
private def c1998g20 := absTableU 8 49635 c1998g20Quotes
private theorem c1998g20OK : p271.wheel.CapTable c1998g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49635 c1998g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g21Quotes : List (ℕ×ℕ) := [(3,46961),(1,46965),(17,46966),(13,46984),(2,46990),(2,46995),(1,46999),(8,47002),(8,47005),(7,47014),(0,47022),(1,47023),(16,47025),(1,47040),(9,47043),(0,47054)]
private def c1998g21 := absTableU 8 49767 c1998g21Quotes
private theorem c1998g21OK : p271.wheel.CapTable c1998g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49767 c1998g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g22Quotes : List (ℕ×ℕ) := [(6,47073),(2,47084),(0,47087),(30,47089),(0,47109),(7,47110),(14,47120),(16,47130),(0,47140),(15,47141),(8,47157),(13,47167),(0,47180),(41,47182),(0,47212),(0,47213)]
private def c1998g22 := absTableU 8 49891 c1998g22Quotes
private theorem c1998g22OK : p271.wheel.CapTable c1998g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 49891 c1998g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g23Quotes : List (ℕ×ℕ) := [(2,47222),(18,47227),(5,47241),(5,47248),(21,47252),(3,47277),(8,47282),(0,47288),(6,47290),(28,47293),(6,47318),(3,47329),(3,47331),(14,47335),(5,47344),(0,47353)]
private def c1998g23 := absTableU 8 50069 c1998g23Quotes
private theorem c1998g23OK : p271.wheel.CapTable c1998g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50069 c1998g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g24Quotes : List (ℕ×ℕ) := [(7,47359),(61,47366),(4,47422),(9,47427),(24,47434),(0,47452),(0,47453),(0,47455),(11,47456),(6,47467),(12,47470),(12,47484),(2,47491),(1,47495),(22,47499),(0,47525)]
private def c1998g24 := absTableU 8 50220 c1998g24Quotes
private theorem c1998g24OK : p271.wheel.CapTable c1998g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50220 c1998g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g25Quotes : List (ℕ×ℕ) := [(5,47529),(3,47536),(8,47538),(5,47547),(40,47551),(10,47582),(46,47590),(0,47632),(0,47635),(0,47637),(12,47638),(31,47653),(0,47670),(0,47672),(49,47673),(0,47714)]
private def c1998g25 := absTableU 8 50408 c1998g25Quotes
private theorem c1998g25OK : p271.wheel.CapTable c1998g25 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50408 c1998g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g26Quotes : List (ℕ×ℕ) := [(14,47716),(3,47730),(2,47732),(5,47736),(14,47742),(0,47751),(16,47754),(49,47770),(1,47809),(4,47810),(6,47814),(50,47821),(9,47864),(17,47881),(4,47891),(0,47895)]
private def c1998g26 := absTableU 8 50637 c1998g26Quotes
private theorem c1998g26OK : p271.wheel.CapTable c1998g26 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50637 c1998g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g27Quotes : List (ℕ×ℕ) := [(36,47900),(50,47934),(15,47977),(8,47990),(1,47998),(1,48000),(9,48003),(31,48014),(6,48039),(49,48044),(62,48084),(10,48136),(7,48146),(24,48153),(35,48174),(0,48204)]
private def c1998g27 := absTableU 8 50853 c1998g27Quotes
private theorem c1998g27OK : p271.wheel.CapTable c1998g27 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 50853 c1998g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g28Quotes : List (ℕ×ℕ) := [(11,48211),(53,48230),(11,48276),(8,48288),(40,48292),(27,48322),(50,48351),(47,48400),(14,48436),(9,48445),(15,48454),(27,48466),(7,48501),(31,48507),(43,48531),(0,48560)]
private def c1998g28 := absTableU 8 51217 c1998g28Quotes
private theorem c1998g28OK : p271.wheel.CapTable c1998g28 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51217 c1998g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g29Quotes : List (ℕ×ℕ) := [(52,48595),(45,48636),(19,48682),(40,48700),(4,48734),(75,48736),(11,48799),(18,48810),(73,48831),(37,48908),(53,48945),(72,48989),(12,49038),(1,49048),(69,49052),(0,49123)]
private def c1998g29 := absTableU 8 51651 c1998g29Quotes
private theorem c1998g29OK : p271.wheel.CapTable c1998g29 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 51651 c1998g29Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c1998g30Quotes : List (ℕ×ℕ) := [(47,49223),(40,49264),(15,49302),(33,49321),(167,49359),(75,49495),(40,49554),(160,49595),(183,49740),(0,49894)]
private def c1998g30 := absTableU 8 52358 c1998g30Quotes
private theorem c1998g30OK : p271.wheel.CapTable c1998g30 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 52358 c1998g30Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box1998 := ((((c1998g0 ++ (c1998g1 ++ c1998g2)) ++ ((c1998g3 ++ c1998g4) ++ (c1998g5 ++ c1998g6))) ++ (((c1998g7 ++ c1998g8) ++ (c1998g9 ++ c1998g10)) ++ ((c1998g11 ++ c1998g12) ++ (c1998g13 ++ c1998g14)))) ++ ((((c1998g15 ++ c1998g16) ++ (c1998g17 ++ c1998g18)) ++ ((c1998g19 ++ c1998g20) ++ (c1998g21 ++ c1998g22))) ++ (((c1998g23 ++ c1998g24) ++ (c1998g25 ++ c1998g26)) ++ ((c1998g27 ++ c1998g28) ++ (c1998g29 ++ c1998g30)))))
theorem paid1998 : PrimeHeightJob row job step1998 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g0OK (PhysicalCap.append c1998g1OK c1998g2OK)) (PhysicalCap.append (PhysicalCap.append c1998g3OK c1998g4OK) (PhysicalCap.append c1998g5OK c1998g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g7OK c1998g8OK) (PhysicalCap.append c1998g9OK c1998g10OK)) (PhysicalCap.append (PhysicalCap.append c1998g11OK c1998g12OK) (PhysicalCap.append c1998g13OK c1998g14OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g15OK c1998g16OK) (PhysicalCap.append c1998g17OK c1998g18OK)) (PhysicalCap.append (PhysicalCap.append c1998g19OK c1998g20OK) (PhysicalCap.append c1998g21OK c1998g22OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g23OK c1998g24OK) (PhysicalCap.append c1998g25OK c1998g26OK)) (PhysicalCap.append (PhysicalCap.append c1998g27OK c1998g28OK) (PhysicalCap.append c1998g29OK c1998g30OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1998 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid1998
end ClosedCusp.SmallWheel216
