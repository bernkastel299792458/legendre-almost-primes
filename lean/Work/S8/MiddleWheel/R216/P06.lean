import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.ShortShelves.U4
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1290580512291000000 236900000000 758622769000000
private def c2016g0Quotes : List (ℕ×ℕ) := [(66,23769),(66,23800),(17,23833),(50,23844),(2,23866),(42,23868),(11,23894),(35,23899),(14,23915),(14,23919),(15,23928),(42,23939),(16,23955),(0,23961),(42,23962),(0,23976)]
private def c2016g0 := absTableU 4 48414 c2016g0Quotes
private theorem c2016g0OK : p271.wheel.CapTable c2016g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48414 c2016g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g1Quotes : List (ℕ×ℕ) := [(14,23991),(6,23994),(18,23998),(34,24006),(33,24025),(6,24038),(49,24042),(3,24062),(19,24065),(33,24071),(6,24089),(23,24094),(14,24107),(13,24111),(14,24118),(0,24124)]
private def c2016g1 := absTableU 4 48885 c2016g1Quotes
private theorem c2016g1OK : p271.wheel.CapTable c2016g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48885 c2016g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g2Quotes : List (ℕ×ℕ) := [(2,24142),(5,24146),(16,24150),(12,24158),(17,24165),(32,24170),(15,24182),(1,24189),(12,24190),(7,24196),(11,24198),(24,24207),(19,24222),(11,24229),(1,24232),(0,24234)]
private def c2016g2 := absTableU 4 49224 c2016g2Quotes
private theorem c2016g2OK : p271.wheel.CapTable c2016g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49224 c2016g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g3Quotes : List (ℕ×ℕ) := [(1,24236),(34,24238),(27,24251),(1,24260),(7,24261),(4,24268),(21,24269),(29,24283),(7,24294),(10,24297),(2,24305),(3,24306),(16,24309),(0,24316),(24,24317),(0,24327)]
private def c2016g3 := absTableU 4 49426 c2016g3Quotes
private theorem c2016g3OK : p271.wheel.CapTable c2016g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49426 c2016g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g4Quotes : List (ℕ×ℕ) := [(0,24329),(5,24330),(1,24334),(24,24335),(18,24345),(8,24355),(3,24358),(2,24360),(9,24362),(25,24368),(16,24377),(3,24388),(0,24389),(9,24390),(11,24393),(0,24397)]
private def c2016g4 := absTableU 4 49635 c2016g4Quotes
private theorem c2016g4OK : p271.wheel.CapTable c2016g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49635 c2016g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g5Quotes : List (ℕ×ℕ) := [(0,24400),(17,24402),(16,24413),(24,24418),(8,24428),(3,24432),(6,24434),(17,24438),(2,24449),(5,24452),(15,24456),(4,24462),(13,24465),(12,24469),(3,24477),(0,24480)]
private def c2016g5 := absTableU 4 49791 c2016g5Quotes
private theorem c2016g5OK : p271.wheel.CapTable c2016g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49791 c2016g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g6Quotes : List (ℕ×ℕ) := [(14,24481),(19,24485),(24,24491),(2,24504),(3,24506),(15,24511),(10,24517),(3,24519),(4,24521),(11,24522),(12,24528),(2,24535),(6,24537),(1,24540),(28,24543),(0,24554)]
private def c2016g6 := absTableU 4 49952 c2016g6Quotes
private theorem c2016g6OK : p271.wheel.CapTable c2016g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49952 c2016g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g7Quotes : List (ℕ×ℕ) := [(3,24560),(12,24562),(3,24567),(3,24569),(12,24571),(3,24575),(1,24578),(0,24580),(17,24581),(16,24591),(18,24595),(5,24602),(10,24603),(0,24606),(10,24607),(0,24612)]
private def c2016g7 := absTableU 4 50131 c2016g7Quotes
private theorem c2016g7OK : p271.wheel.CapTable c2016g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50131 c2016g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g8Quotes : List (ℕ×ℕ) := [(9,24619),(3,24626),(23,24629),(2,24636),(13,24638),(1,24645),(4,24647),(1,24648),(0,24651),(10,24653),(10,24658),(34,24663),(7,24674),(3,24679),(6,24683),(0,24687)]
private def c2016g8 := absTableU 4 50276 c2016g8Quotes
private theorem c2016g8OK : p271.wheel.CapTable c2016g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50276 c2016g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g9Quotes : List (ℕ×ℕ) := [(16,24688),(10,24697),(5,24701),(22,24704),(4,24713),(13,24714),(17,24721),(8,24732),(3,24735),(9,24737),(0,24742),(3,24743),(8,24744),(18,24750),(11,24759),(0,24764)]
private def c2016g9 := absTableU 4 50419 c2016g9Quotes
private theorem c2016g9OK : p271.wheel.CapTable c2016g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50419 c2016g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g10Quotes : List (ℕ×ℕ) := [(10,24767),(9,24771),(1,24777),(6,24779),(11,24781),(2,24786),(13,24787),(21,24795),(6,24801),(9,24803),(8,24808),(7,24813),(0,24816),(33,24817),(12,24829),(0,24833)]
private def c2016g10 := absTableU 4 50590 c2016g10Quotes
private theorem c2016g10OK : p271.wheel.CapTable c2016g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50590 c2016g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g11Quotes : List (ℕ×ℕ) := [(1,24834),(4,24836),(5,24838),(1,24839),(6,24841),(6,24848),(8,24850),(15,24856),(1,24863),(2,24865),(7,24868),(14,24872),(14,24879),(1,24882),(3,24883),(0,24886)]
private def c2016g11 := absTableU 4 50754 c2016g11Quotes
private theorem c2016g11OK : p271.wheel.CapTable c2016g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50754 c2016g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g12Quotes : List (ℕ×ℕ) := [(0,24888),(5,24889),(0,24890),(2,24891),(22,24892),(3,24904),(8,24905),(3,24909),(1,24911),(16,24912),(7,24917),(2,24919),(13,24920),(1,24929),(7,24931),(0,24936)]
private def c2016g12 := absTableU 4 50859 c2016g12Quotes
private theorem c2016g12OK : p271.wheel.CapTable c2016g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50859 c2016g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g13Quotes : List (ℕ×ℕ) := [(2,24939),(12,24941),(2,24947),(0,24950),(2,24951),(12,24954),(0,24955),(11,24957),(10,24962),(26,24966),(4,24974),(0,24976),(0,24977),(2,24978),(13,24980),(0,24988)]
private def c2016g13 := absTableU 4 50970 c2016g13Quotes
private theorem c2016g13OK : p271.wheel.CapTable c2016g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50970 c2016g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g14Quotes : List (ℕ×ℕ) := [(6,24993),(21,24998),(10,25008),(6,25010),(3,25014),(9,25017),(1,25021),(15,25022),(0,25029),(0,25030),(15,25031),(18,25035),(2,25044),(1,25045),(2,25049),(0,25051)]
private def c2016g14 := absTableU 4 51096 c2016g14Quotes
private theorem c2016g14OK : p271.wheel.CapTable c2016g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51096 c2016g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g15Quotes : List (ℕ×ℕ) := [(34,25057),(6,25066),(3,25069),(5,25070),(14,25075),(7,25081),(15,25085),(26,25095),(7,25106),(1,25112),(12,25114),(1,25119),(7,25121),(0,25126),(3,25127),(0,25129)]
private def c2016g15 := absTableU 4 51227 c2016g15Quotes
private theorem c2016g15OK : p271.wheel.CapTable c2016g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51227 c2016g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g16Quotes : List (ℕ×ℕ) := [(4,25137),(0,25139),(13,25140),(15,25143),(3,25147),(13,25150),(25,25158),(0,25168),(9,25169),(1,25176),(1,25177),(6,25178),(26,25183),(5,25194),(2,25198),(0,25200)]
private def c2016g16 := absTableU 4 51400 c2016g16Quotes
private theorem c2016g16OK : p271.wheel.CapTable c2016g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51400 c2016g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g17Quotes : List (ℕ×ℕ) := [(13,25202),(7,25205),(8,25208),(37,25213),(13,25225),(0,25228),(3,25230),(0,25233),(3,25234),(2,25238),(1,25241),(14,25242),(39,25249),(34,25262),(3,25279),(0,25283)]
private def c2016g17 := absTableU 4 51541 c2016g17Quotes
private theorem c2016g17OK : p271.wheel.CapTable c2016g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51541 c2016g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g18Quotes : List (ℕ×ℕ) := [(4,25289),(0,25291),(3,25292),(11,25297),(4,25300),(4,25303),(5,25305),(17,25308),(18,25319),(2,25327),(19,25329),(27,25336),(0,25343),(0,25344),(15,25345),(0,25354)]
private def c2016g18 := absTableU 4 51750 c2016g18Quotes
private theorem c2016g18OK : p271.wheel.CapTable c2016g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51750 c2016g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g19Quotes : List (ℕ×ℕ) := [(31,25356),(0,25369),(15,25371),(23,25376),(5,25390),(17,25393),(12,25399),(2,25407),(3,25409),(15,25411),(29,25422),(4,25434),(0,25437),(7,25438),(16,25439),(0,25447)]
private def c2016g19 := absTableU 4 51898 c2016g19Quotes
private theorem c2016g19OK : p271.wheel.CapTable c2016g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 51898 c2016g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g20Quotes : List (ℕ×ℕ) := [(14,25466),(28,25471),(3,25481),(8,25484),(5,25487),(21,25490),(1,25500),(6,25504),(13,25509),(1,25514),(29,25516),(0,25526),(32,25527),(3,25538),(34,25540),(0,25555)]
private def c2016g20 := absTableU 4 52131 c2016g20Quotes
private theorem c2016g20OK : p271.wheel.CapTable c2016g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52131 c2016g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g21Quotes : List (ℕ×ℕ) := [(2,25569),(0,25573),(37,25574),(24,25590),(0,25603),(15,25604),(7,25613),(2,25615),(1,25616),(2,25618),(14,25622),(13,25628),(29,25637),(25,25653),(24,25656),(0,25664)]
private def c2016g21 := absTableU 4 52365 c2016g21Quotes
private theorem c2016g21OK : p271.wheel.CapTable c2016g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52365 c2016g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g22Quotes : List (ℕ×ℕ) := [(5,25692),(24,25695),(1,25706),(17,25708),(11,25717),(2,25721),(4,25724),(13,25726),(8,25731),(7,25734),(44,25737),(31,25760),(7,25779),(76,25784),(0,25814),(0,25815)]
private def c2016g22 := absTableU 4 52647 c2016g22Quotes
private theorem c2016g22OK : p271.wheel.CapTable c2016g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52647 c2016g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g23Quotes : List (ℕ×ℕ) := [(26,25817),(0,25830),(1,25831),(48,25833),(13,25854),(28,25864),(8,25876),(2,25878),(51,25879),(22,25899),(46,25907),(13,25928),(22,25936),(2,25951),(9,25953),(0,25958)]
private def c2016g23 := absTableU 4 52914 c2016g23Quotes
private theorem c2016g23OK : p271.wheel.CapTable c2016g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52914 c2016g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g24Quotes : List (ℕ×ℕ) := [(41,25973),(65,25991),(59,26025),(2,26052),(0,26054),(43,26055),(6,26075),(6,26079),(6,26081),(25,26085),(82,26095),(39,26138),(33,26154),(25,26171),(0,26179),(0,26180)]
private def c2016g24 := absTableU 4 53250 c2016g24Quotes
private theorem c2016g24OK : p271.wheel.CapTable c2016g24 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53250 c2016g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g25Quotes : List (ℕ×ℕ) := [(55,26189),(54,26215),(64,26238),(39,26261),(19,26283),(32,26292),(5,26308),(31,26313),(116,26327),(22,26386),(89,26398),(11,26431),(148,26439),(10,26507),(150,26511),(0,26576)]
private def c2016g25 := absTableU 4 53716 c2016g25Quotes
private theorem c2016g25OK : p271.wheel.CapTable c2016g25 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53716 c2016g25Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2016g26Quotes : List (ℕ×ℕ) := [(128,26582),(12,26639),(46,26642),(189,26668),(0,26761)]
private def c2016g26 := absTableU 4 54585 c2016g26Quotes
private theorem c2016g26OK : p271.wheel.CapTable c2016g26 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54585 c2016g26Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2016 := ((((c2016g0 ++ (c2016g1 ++ c2016g2)) ++ (c2016g3 ++ (c2016g4 ++ c2016g5))) ++ ((c2016g6 ++ (c2016g7 ++ c2016g8)) ++ ((c2016g9 ++ c2016g10) ++ (c2016g11 ++ c2016g12)))) ++ (((c2016g13 ++ (c2016g14 ++ c2016g15)) ++ ((c2016g16 ++ c2016g17) ++ (c2016g18 ++ c2016g19))) ++ ((c2016g20 ++ (c2016g21 ++ c2016g22)) ++ ((c2016g23 ++ c2016g24) ++ (c2016g25 ++ c2016g26)))))
theorem paid2016 : PrimeHeightJob row job step2016 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2016g0OK (PhysicalCap.append c2016g1OK c2016g2OK)) (PhysicalCap.append c2016g3OK (PhysicalCap.append c2016g4OK c2016g5OK))) (PhysicalCap.append (PhysicalCap.append c2016g6OK (PhysicalCap.append c2016g7OK c2016g8OK)) (PhysicalCap.append (PhysicalCap.append c2016g9OK c2016g10OK) (PhysicalCap.append c2016g11OK c2016g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2016g13OK (PhysicalCap.append c2016g14OK c2016g15OK)) (PhysicalCap.append (PhysicalCap.append c2016g16OK c2016g17OK) (PhysicalCap.append c2016g18OK c2016g19OK))) (PhysicalCap.append (PhysicalCap.append c2016g20OK (PhysicalCap.append c2016g21OK c2016g22OK)) (PhysicalCap.append (PhysicalCap.append c2016g23OK c2016g24OK) (PhysicalCap.append c2016g25OK c2016g26OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2016 rfl (by decide +kernel) (by decide +kernel)
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1287465581237000000 236361000000 758047697000000
private def c2018g0Quotes : List (ℕ×ℕ) := [(44,22199),(54,22219),(66,22241),(44,22268),(12,22295),(30,22302),(29,22316),(14,22330),(3,22338),(37,22339),(8,22355),(4,22360),(24,22363),(24,22376),(14,22388),(0,22393)]
private def c2018g0 := absTableU 4 44993 c2018g0Quotes
private theorem c2018g0OK : p271.wheel.CapTable c2018g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44993 c2018g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g1Quotes : List (ℕ×ℕ) := [(40,22395),(7,22408),(2,22414),(27,22416),(2,22428),(30,22430),(13,22442),(7,22447),(36,22451),(2,22468),(6,22472),(1,22476),(20,22478),(22,22486),(11,22494),(0,22500)]
private def c2018g1 := absTableU 4 45418 c2018g1Quotes
private theorem c2018g1OK : p271.wheel.CapTable c2018g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45418 c2018g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g2Quotes : List (ℕ×ℕ) := [(23,22503),(12,22514),(13,22516),(22,22524),(23,22528),(10,22539),(7,22544),(30,22548),(6,22564),(6,22569),(5,22571),(4,22577),(16,22579),(35,22587),(13,22602),(0,22609)]
private def c2018g2 := absTableU 4 45667 c2018g2Quotes
private theorem c2018g2OK : p271.wheel.CapTable c2018g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45667 c2018g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g3Quotes : List (ℕ×ℕ) := [(18,22611),(9,22619),(10,22625),(8,22631),(12,22633),(1,22642),(8,22645),(9,22651),(20,22658),(29,22663),(3,22677),(1,22679),(1,22680),(11,22682),(6,22686),(0,22688)]
private def c2018g3 := absTableU 4 45909 c2018g3Quotes
private theorem c2018g3OK : p271.wheel.CapTable c2018g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45909 c2018g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g4Quotes : List (ℕ×ℕ) := [(18,22689),(5,22702),(10,22706),(11,22708),(14,22710),(10,22718),(17,22721),(4,22728),(3,22731),(6,22733),(0,22736),(19,22737),(0,22748),(13,22749),(0,22759),(0,22760)]
private def c2018g4 := absTableU 4 46071 c2018g4Quotes
private theorem c2018g4OK : p271.wheel.CapTable c2018g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46071 c2018g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g5Quotes : List (ℕ×ℕ) := [(3,22770),(6,22772),(8,22776),(6,22780),(13,22784),(1,22787),(7,22788),(9,22795),(14,22799),(5,22806),(14,22809),(21,22815),(5,22824),(5,22825),(2,22830),(0,22832)]
private def c2018g5 := absTableU 4 46250 c2018g5Quotes
private theorem c2018g5OK : p271.wheel.CapTable c2018g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46250 c2018g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g6Quotes : List (ℕ×ℕ) := [(5,22835),(1,22838),(15,22840),(3,22846),(2,22849),(6,22852),(0,22858),(21,22860),(0,22867),(15,22868),(9,22871),(0,22877),(6,22878),(11,22881),(0,22885),(0,22886)]
private def c2018g6 := absTableU 4 46387 c2018g6Quotes
private theorem c2018g6OK : p271.wheel.CapTable c2018g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46387 c2018g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g7Quotes : List (ℕ×ℕ) := [(8,22888),(12,22892),(14,22898),(3,22903),(1,22905),(10,22906),(16,22908),(11,22915),(15,22920),(0,22928),(8,22930),(7,22932),(9,22937),(9,22941),(10,22945),(0,22951)]
private def c2018g7 := absTableU 4 46500 c2018g7Quotes
private theorem c2018g7OK : p271.wheel.CapTable c2018g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46500 c2018g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g8Quotes : List (ℕ×ℕ) := [(24,22953),(4,22961),(10,22963),(4,22968),(9,22970),(4,22975),(2,22978),(18,22979),(12,22986),(7,22991),(10,22994),(11,22998),(0,23004),(0,23005),(1,23007),(0,23011)]
private def c2018g8 := absTableU 4 46650 c2018g8Quotes
private theorem c2018g8OK : p271.wheel.CapTable c2018g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46650 c2018g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g9Quotes : List (ℕ×ℕ) := [(14,23018),(12,23022),(19,23029),(2,23036),(10,23040),(5,23045),(2,23047),(1,23050),(14,23052),(0,23062),(15,23063),(9,23071),(0,23073),(6,23074),(13,23077),(0,23081)]
private def c2018g9 := absTableU 4 46795 c2018g9Quotes
private theorem c2018g9OK : p271.wheel.CapTable c2018g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46795 c2018g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g10Quotes : List (ℕ×ℕ) := [(0,23085),(0,23087),(0,23088),(17,23089),(7,23098),(1,23100),(1,23101),(11,23103),(3,23106),(9,23108),(0,23117),(0,23118),(13,23119),(19,23125),(2,23130),(0,23131)]
private def c2018g10 := absTableU 4 46942 c2018g10Quotes
private theorem c2018g10OK : p271.wheel.CapTable c2018g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46942 c2018g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g11Quotes : List (ℕ×ℕ) := [(28,23132),(4,23144),(6,23145),(16,23148),(0,23156),(2,23157),(8,23158),(20,23163),(6,23171),(1,23174),(1,23175),(18,23176),(0,23184),(1,23185),(12,23186),(0,23191)]
private def c2018g11 := absTableU 4 47042 c2018g11Quotes
private theorem c2018g11OK : p271.wheel.CapTable c2018g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47042 c2018g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g12Quotes : List (ℕ×ℕ) := [(8,23193),(4,23196),(0,23198),(6,23199),(14,23205),(4,23213),(3,23214),(1,23218),(17,23219),(0,23225),(1,23227),(8,23228),(0,23230),(19,23231),(11,23234),(0,23240)]
private def c2018g12 := absTableU 4 47184 c2018g12Quotes
private theorem c2018g12OK : p271.wheel.CapTable c2018g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47184 c2018g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g13Quotes : List (ℕ×ℕ) := [(4,23246),(2,23248),(4,23251),(24,23253),(0,23262),(12,23264),(1,23271),(2,23273),(14,23275),(3,23280),(2,23284),(7,23286),(3,23289),(8,23292),(2,23295),(0,23297)]
private def c2018g13 := absTableU 4 47318 c2018g13Quotes
private theorem c2018g13OK : p271.wheel.CapTable c2018g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47318 c2018g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g14Quotes : List (ℕ×ℕ) := [(11,23300),(2,23302),(40,23305),(2,23326),(3,23328),(0,23330),(11,23331),(19,23336),(0,23342),(0,23343),(3,23344),(0,23346),(15,23348),(7,23355),(10,23360),(0,23364)]
private def c2018g14 := absTableU 4 47428 c2018g14Quotes
private theorem c2018g14OK : p271.wheel.CapTable c2018g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47428 c2018g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g15Quotes : List (ℕ×ℕ) := [(7,23365),(1,23370),(0,23371),(24,23372),(4,23386),(13,23389),(2,23394),(11,23396),(0,23402),(4,23403),(11,23408),(3,23412),(2,23416),(19,23418),(29,23425),(0,23434)]
private def c2018g15 := absTableU 4 47567 c2018g15Quotes
private theorem c2018g15OK : p271.wheel.CapTable c2018g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47567 c2018g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g16Quotes : List (ℕ×ℕ) := [(2,23436),(5,23439),(16,23442),(3,23449),(10,23451),(1,23457),(9,23459),(4,23467),(7,23470),(14,23475),(24,23483),(2,23493),(4,23494),(3,23496),(1,23499),(0,23500)]
private def c2018g16 := absTableU 4 47715 c2018g16Quotes
private theorem c2018g16OK : p271.wheel.CapTable c2018g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47715 c2018g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g17Quotes : List (ℕ×ℕ) := [(5,23504),(5,23508),(4,23512),(8,23516),(3,23521),(18,23524),(18,23528),(0,23535),(1,23536),(1,23538),(2,23540),(3,23541),(12,23543),(3,23545),(27,23549),(0,23555)]
private def c2018g17 := absTableU 4 47840 c2018g17Quotes
private theorem c2018g17OK : p271.wheel.CapTable c2018g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47840 c2018g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g18Quotes : List (ℕ×ℕ) := [(13,23557),(5,23565),(2,23569),(7,23572),(2,23574),(1,23576),(17,23578),(9,23585),(42,23588),(2,23608),(2,23610),(17,23612),(0,23617),(8,23618),(7,23623),(0,23626)]
private def c2018g18 := absTableU 4 47966 c2018g18Quotes
private theorem c2018g18OK : p271.wheel.CapTable c2018g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 47966 c2018g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g19Quotes : List (ℕ×ℕ) := [(7,23641),(16,23644),(1,23653),(10,23655),(3,23657),(5,23659),(16,23663),(1,23672),(14,23675),(33,23684),(7,23692),(0,23698),(4,23699),(0,23703),(14,23705),(0,23711)]
private def c2018g19 := absTableU 4 48145 c2018g19Quotes
private theorem c2018g19OK : p271.wheel.CapTable c2018g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48145 c2018g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g20Quotes : List (ℕ×ℕ) := [(13,23720),(13,23725),(4,23733),(1,23737),(7,23738),(22,23741),(4,23746),(4,23748),(13,23752),(1,23759),(2,23761),(0,23763),(7,23765),(1,23769),(19,23770),(0,23782)]
private def c2018g20 := absTableU 4 48310 c2018g20Quotes
private theorem c2018g20OK : p271.wheel.CapTable c2018g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48310 c2018g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g21Quotes : List (ℕ×ℕ) := [(13,23803),(9,23806),(23,23809),(3,23828),(10,23830),(4,23835),(18,23837),(13,23850),(16,23856),(2,23861),(11,23864),(13,23870),(1,23880),(2,23883),(20,23884),(0,23894)]
private def c2018g21 := absTableU 4 48490 c2018g21Quotes
private theorem c2018g21OK : p271.wheel.CapTable c2018g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48490 c2018g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g22Quotes : List (ℕ×ℕ) := [(4,23896),(5,23897),(18,23899),(1,23906),(9,23907),(7,23912),(17,23916),(25,23923),(27,23940),(0,23950),(9,23951),(2,23953),(6,23955),(29,23957),(24,23970),(0,23977)]
private def c2018g22 := absTableU 4 48664 c2018g22Quotes
private theorem c2018g22OK : p271.wheel.CapTable c2018g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48664 c2018g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g23Quotes : List (ℕ×ℕ) := [(6,23978),(14,23981),(14,23991),(6,23994),(22,23998),(1,24009),(6,24012),(15,24017),(36,24023),(1,24036),(11,24037),(24,24044),(18,24055),(26,24061),(11,24073),(0,24079)]
private def c2018g23 := absTableU 4 48863 c2018g23Quotes
private theorem c2018g23OK : p271.wheel.CapTable c2018g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 48863 c2018g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g24Quotes : List (ℕ×ℕ) := [(1,24094),(2,24096),(38,24099),(9,24113),(5,24119),(11,24122),(30,24127),(4,24139),(7,24143),(0,24150),(1,24152),(13,24153),(1,24158),(60,24159),(51,24181),(0,24207)]
private def c2018g24 := absTableU 4 49117 c2018g24Quotes
private theorem c2018g24OK : p271.wheel.CapTable c2018g24 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49117 c2018g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g25Quotes : List (ℕ×ℕ) := [(6,24217),(29,24224),(3,24233),(9,24237),(3,24243),(20,24244),(47,24250),(4,24273),(42,24275),(7,24294),(47,24297),(53,24324),(0,24344),(27,24345),(8,24358),(0,24363)]
private def c2018g25 := absTableU 4 49386 c2018g25Quotes
private theorem c2018g25OK : p271.wheel.CapTable c2018g25 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49386 c2018g25Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g26Quotes : List (ℕ×ℕ) := [(17,24370),(16,24375),(71,24386),(12,24415),(64,24422),(12,24458),(31,24462),(9,24477),(55,24483),(34,24505),(64,24520),(43,24550),(3,24572),(35,24573),(15,24592),(0,24598)]
private def c2018g26 := absTableU 4 49717 c2018g26Quotes
private theorem c2018g26OK : p271.wheel.CapTable c2018g26 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 49717 c2018g26Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2018g27Quotes : List (ℕ×ℕ) := [(46,24630),(67,24648),(1,24679),(141,24682),(17,24750),(63,24758),(33,24786),(154,24799),(56,24872),(28,24896),(174,24910),(0,24989)]
private def c2018g27 := absTableU 4 50291 c2018g27Quotes
private theorem c2018g27OK : p271.wheel.CapTable c2018g27 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 50291 c2018g27Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2018 := ((((c2018g0 ++ (c2018g1 ++ c2018g2)) ++ ((c2018g3 ++ c2018g4) ++ (c2018g5 ++ c2018g6))) ++ ((c2018g7 ++ (c2018g8 ++ c2018g9)) ++ ((c2018g10 ++ c2018g11) ++ (c2018g12 ++ c2018g13)))) ++ (((c2018g14 ++ (c2018g15 ++ c2018g16)) ++ ((c2018g17 ++ c2018g18) ++ (c2018g19 ++ c2018g20))) ++ ((c2018g21 ++ (c2018g22 ++ c2018g23)) ++ ((c2018g24 ++ c2018g25) ++ (c2018g26 ++ c2018g27)))))
theorem paid2018 : PrimeHeightJob row job step2018 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2018g0OK (PhysicalCap.append c2018g1OK c2018g2OK)) (PhysicalCap.append (PhysicalCap.append c2018g3OK c2018g4OK) (PhysicalCap.append c2018g5OK c2018g6OK))) (PhysicalCap.append (PhysicalCap.append c2018g7OK (PhysicalCap.append c2018g8OK c2018g9OK)) (PhysicalCap.append (PhysicalCap.append c2018g10OK c2018g11OK) (PhysicalCap.append c2018g12OK c2018g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2018g14OK (PhysicalCap.append c2018g15OK c2018g16OK)) (PhysicalCap.append (PhysicalCap.append c2018g17OK c2018g18OK) (PhysicalCap.append c2018g19OK c2018g20OK))) (PhysicalCap.append (PhysicalCap.append c2018g21OK (PhysicalCap.append c2018g22OK c2018g23OK)) (PhysicalCap.append (PhysicalCap.append c2018g24OK c2018g25OK) (PhysicalCap.append c2018g26OK c2018g27OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2018 rfl (by decide +kernel) (by decide +kernel)
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1285453749597000000 235824000000 757473496000000
private def c2020g0Quotes : List (ℕ×ℕ) := [(90,20751),(46,20792),(49,20815),(36,20837),(51,20854),(10,20880),(18,20885),(37,20898),(40,20917),(9,20935),(15,20938),(13,20945),(59,20951),(9,20978),(3,20982),(0,20984)]
private def c2020g0 := absTableU 4 41874 c2020g0Quotes
private theorem c2020g0OK : p271.wheel.CapTable c2020g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41874 c2020g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g1Quotes : List (ℕ×ℕ) := [(38,20991),(4,21010),(40,21015),(18,21032),(9,21040),(51,21048),(5,21072),(9,21075),(2,21081),(39,21083),(6,21096),(16,21099),(21,21103),(25,21115),(26,21128),(0,21141)]
private def c2020g1 := absTableU 4 42383 c2020g1Quotes
private theorem c2020g1OK : p271.wheel.CapTable c2020g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42383 c2020g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g2Quotes : List (ℕ×ℕ) := [(37,21144),(4,21156),(2,21161),(8,21162),(9,21167),(18,21169),(2,21183),(33,21185),(11,21200),(5,21203),(5,21206),(22,21211),(3,21223),(0,21225),(18,21226),(0,21234)]
private def c2020g2 := absTableU 4 42712 c2020g2Quotes
private theorem c2020g2OK : p271.wheel.CapTable c2020g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42712 c2020g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g3Quotes : List (ℕ×ℕ) := [(8,21237),(28,21244),(4,21260),(18,21262),(11,21269),(6,21272),(7,21276),(2,21277),(26,21282),(15,21294),(16,21300),(11,21304),(3,21308),(7,21312),(34,21316),(0,21336)]
private def c2020g3 := absTableU 4 42910 c2020g3Quotes
private theorem c2020g3OK : p271.wheel.CapTable c2020g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42910 c2020g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g4Quotes : List (ℕ×ℕ) := [(22,21338),(4,21344),(24,21345),(7,21358),(1,21363),(3,21365),(6,21369),(2,21374),(22,21376),(33,21384),(5,21402),(1,21403),(5,21405),(7,21408),(0,21413),(0,21414)]
private def c2020g4 := absTableU 4 43127 c2020g4Quotes
private theorem c2020g4OK : p271.wheel.CapTable c2020g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43127 c2020g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g5Quotes : List (ℕ×ℕ) := [(0,21420),(0,21421),(11,21423),(2,21429),(3,21432),(3,21434),(21,21438),(0,21445),(4,21446),(3,21450),(18,21452),(4,21455),(3,21456),(4,21460),(13,21464),(0,21468)]
private def c2020g5 := absTableU 4 43299 c2020g5Quotes
private theorem c2020g5OK : p271.wheel.CapTable c2020g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43299 c2020g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g6Quotes : List (ℕ×ℕ) := [(3,21471),(1,21472),(8,21474),(15,21482),(4,21488),(9,21491),(7,21496),(9,21500),(0,21501),(0,21502),(18,21503),(11,21511),(6,21517),(4,21520),(1,21523),(0,21526)]
private def c2020g6 := absTableU 4 43413 c2020g6Quotes
private theorem c2020g6OK : p271.wheel.CapTable c2020g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43413 c2020g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g7Quotes : List (ℕ×ℕ) := [(4,21532),(0,21534),(3,21535),(0,21538),(11,21539),(2,21545),(12,21546),(9,21549),(9,21553),(5,21554),(20,21559),(8,21566),(5,21571),(0,21573),(32,21575),(0,21588)]
private def c2020g7 := absTableU 4 43534 c2020g7Quotes
private theorem c2020g7OK : p271.wheel.CapTable c2020g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43534 c2020g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g8Quotes : List (ℕ×ℕ) := [(9,21590),(1,21592),(4,21594),(6,21598),(1,21603),(5,21605),(0,21608),(21,21609),(9,21616),(0,21621),(1,21622),(5,21623),(5,21625),(1,21628),(1,21630),(0,21632)]
private def c2020g8 := absTableU 4 43671 c2020g8Quotes
private theorem c2020g8OK : p271.wheel.CapTable c2020g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43671 c2020g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g9Quotes : List (ℕ×ℕ) := [(17,21634),(1,21642),(1,21644),(0,21646),(0,21647),(17,21648),(22,21655),(1,21661),(0,21663),(0,21665),(4,21666),(7,21669),(2,21672),(15,21674),(9,21679),(0,21683)]
private def c2020g9 := absTableU 4 43756 c2020g9Quotes
private theorem c2020g9OK : p271.wheel.CapTable c2020g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43756 c2020g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g10Quotes : List (ℕ×ℕ) := [(3,21685),(1,21688),(19,21689),(6,21693),(1,21697),(2,21698),(0,21700),(9,21701),(4,21706),(19,21707),(16,21716),(6,21725),(7,21730),(1,21735),(1,21736),(0,21739)]
private def c2020g10 := absTableU 4 43876 c2020g10Quotes
private theorem c2020g10OK : p271.wheel.CapTable c2020g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43876 c2020g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g11Quotes : List (ℕ×ℕ) := [(10,21741),(10,21746),(9,21751),(11,21756),(0,21763),(9,21764),(1,21767),(9,21768),(3,21775),(5,21778),(4,21780),(11,21784),(1,21785),(2,21786),(6,21789),(0,21791)]
private def c2020g11 := absTableU 4 43995 c2020g11Quotes
private theorem c2020g11OK : p271.wheel.CapTable c2020g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43995 c2020g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g12Quotes : List (ℕ×ℕ) := [(7,21798),(0,21803),(0,21804),(22,21805),(2,21810),(7,21812),(15,21817),(12,21822),(10,21829),(2,21834),(3,21835),(0,21840),(6,21841),(9,21844),(1,21847),(0,21848)]
private def c2020g12 := absTableU 4 44118 c2020g12Quotes
private theorem c2020g12OK : p271.wheel.CapTable c2020g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44118 c2020g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g13Quotes : List (ℕ×ℕ) := [(6,21854),(12,21860),(1,21865),(6,21866),(1,21867),(7,21869),(5,21872),(2,21877),(0,21880),(15,21883),(6,21895),(0,21897),(0,21898),(1,21899),(7,21900),(0,21903)]
private def c2020g13 := absTableU 4 44241 c2020g13Quotes
private theorem c2020g13OK : p271.wheel.CapTable c2020g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44241 c2020g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g14Quotes : List (ℕ×ℕ) := [(4,21908),(0,21910),(7,21911),(0,21914),(2,21915),(0,21917),(2,21918),(1,21920),(1,21921),(16,21923),(4,21928),(28,21932),(16,21940),(4,21944),(2,21948),(0,21950)]
private def c2020g14 := absTableU 4 44334 c2020g14Quotes
private theorem c2020g14OK : p271.wheel.CapTable c2020g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44334 c2020g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g15Quotes : List (ℕ×ℕ) := [(3,21955),(12,21957),(0,21958),(4,21959),(0,21963),(24,21964),(1,21974),(0,21976),(5,21977),(2,21978),(16,21979),(5,21983),(13,21987),(18,21993),(14,22001),(0,22007)]
private def c2020g15 := absTableU 4 44451 c2020g15Quotes
private theorem c2020g15OK : p271.wheel.CapTable c2020g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44451 c2020g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g16Quotes : List (ℕ×ℕ) := [(11,22010),(0,22015),(21,22016),(13,22023),(10,22029),(1,22034),(17,22036),(17,22047),(6,22056),(5,22059),(4,22062),(11,22064),(0,22071),(6,22072),(0,22075),(0,22076)]
private def c2020g16 := absTableU 4 44587 c2020g16Quotes
private theorem c2020g16OK : p271.wheel.CapTable c2020g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44587 c2020g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g17Quotes : List (ℕ×ℕ) := [(7,22088),(6,22093),(9,22099),(7,22104),(3,22107),(3,22111),(21,22112),(41,22121),(14,22131),(0,22142),(4,22143),(6,22145),(18,22149),(0,22156),(27,22157),(0,22171)]
private def c2020g17 := absTableU 4 44754 c2020g17Quotes
private theorem c2020g17OK : p271.wheel.CapTable c2020g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44754 c2020g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g18Quotes : List (ℕ×ℕ) := [(3,22177),(11,22181),(1,22183),(1,22184),(4,22185),(2,22189),(33,22191),(12,22211),(14,22214),(22,22218),(9,22228),(13,22231),(31,22237),(1,22254),(10,22255),(0,22259)]
private def c2020g18 := absTableU 4 44947 c2020g18Quotes
private theorem c2020g18OK : p271.wheel.CapTable c2020g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 44947 c2020g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g19Quotes : List (ℕ×ℕ) := [(19,22270),(2,22280),(15,22282),(2,22294),(2,22296),(38,22298),(32,22316),(20,22332),(3,22341),(1,22342),(14,22343),(12,22348),(24,22356),(24,22369),(39,22384),(0,22397)]
private def c2020g19 := absTableU 4 45165 c2020g19Quotes
private theorem c2020g19OK : p271.wheel.CapTable c2020g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45165 c2020g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g20Quotes : List (ℕ×ℕ) := [(4,22411),(9,22416),(1,22419),(13,22421),(3,22427),(27,22429),(21,22439),(19,22449),(22,22458),(21,22470),(3,22484),(20,22485),(2,22490),(23,22492),(22,22503),(0,22512)]
private def c2020g20 := absTableU 4 45465 c2020g20Quotes
private theorem c2020g20OK : p271.wheel.CapTable c2020g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45465 c2020g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g21Quotes : List (ℕ×ℕ) := [(34,22529),(5,22545),(44,22548),(0,22571),(1,22572),(2,22573),(39,22577),(19,22597),(10,22603),(2,22608),(3,22611),(100,22615),(15,22664),(2,22673),(41,22674),(0,22692)]
private def c2020g21 := absTableU 4 45743 c2020g21Quotes
private theorem c2020g21OK : p271.wheel.CapTable c2020g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 45743 c2020g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g22Quotes : List (ℕ×ℕ) := [(31,22699),(11,22710),(24,22715),(52,22726),(40,22755),(27,22770),(30,22785),(26,22798),(39,22812),(9,22826),(31,22833),(59,22852),(34,22879),(113,22894),(14,22941),(0,22948)]
private def c2020g22 := absTableU 4 46087 c2020g22Quotes
private theorem c2020g22OK : p271.wheel.CapTable c2020g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46087 c2020g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2020g23Quotes : List (ℕ×ℕ) := [(22,22954),(36,22959),(34,22978),(151,22991),(24,23070),(26,23079),(65,23093),(167,23124),(35,23193),(92,23211),(161,23245),(0,23320)]
private def c2020g23 := absTableU 4 46651 c2020g23Quotes
private theorem c2020g23OK : p271.wheel.CapTable c2020g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 46651 c2020g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2020 := ((((c2020g0 ++ (c2020g1 ++ c2020g2)) ++ (c2020g3 ++ (c2020g4 ++ c2020g5))) ++ ((c2020g6 ++ (c2020g7 ++ c2020g8)) ++ (c2020g9 ++ (c2020g10 ++ c2020g11)))) ++ (((c2020g12 ++ (c2020g13 ++ c2020g14)) ++ (c2020g15 ++ (c2020g16 ++ c2020g17))) ++ ((c2020g18 ++ (c2020g19 ++ c2020g20)) ++ (c2020g21 ++ (c2020g22 ++ c2020g23)))))
theorem paid2020 : PrimeHeightJob row job step2020 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2020g0OK (PhysicalCap.append c2020g1OK c2020g2OK)) (PhysicalCap.append c2020g3OK (PhysicalCap.append c2020g4OK c2020g5OK))) (PhysicalCap.append (PhysicalCap.append c2020g6OK (PhysicalCap.append c2020g7OK c2020g8OK)) (PhysicalCap.append c2020g9OK (PhysicalCap.append c2020g10OK c2020g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2020g12OK (PhysicalCap.append c2020g13OK c2020g14OK)) (PhysicalCap.append c2020g15OK (PhysicalCap.append c2020g16OK c2020g17OK))) (PhysicalCap.append (PhysicalCap.append c2020g18OK (PhysicalCap.append c2020g19OK c2020g20OK)) (PhysicalCap.append c2020g21OK (PhysicalCap.append c2020g22OK c2020g23OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2020 rfl (by decide +kernel) (by decide +kernel)
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1282313747343000000 235289000000 756900164000000
private def c2022g0Quotes : List (ℕ×ℕ) := [(48,19381),(43,19404),(26,19429),(22,19441),(20,19451),(28,19458),(5,19474),(47,19480),(1,19498),(2,19500),(36,19501),(1,19519),(10,19522),(23,19528),(21,19537),(0,19544)]
private def c2022g0 := absTableU 4 38899 c2022g0Quotes
private theorem c2022g0OK : p271.wheel.CapTable c2022g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38899 c2022g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g1Quotes : List (ℕ×ℕ) := [(15,19555),(25,19561),(3,19572),(5,19574),(10,19577),(31,19586),(7,19597),(32,19601),(13,19615),(10,19617),(17,19622),(13,19631),(7,19637),(22,19643),(7,19655),(0,19660)]
private def c2022g1 := absTableU 4 39263 c2022g1Quotes
private theorem c2022g1OK : p271.wheel.CapTable c2022g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39263 c2022g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g2Quotes : List (ℕ×ℕ) := [(5,19663),(7,19664),(26,19669),(7,19682),(7,19686),(15,19689),(20,19695),(4,19701),(15,19704),(7,19713),(8,19716),(10,19721),(31,19729),(9,19743),(0,19746),(0,19747)]
private def c2022g2 := absTableU 4 39498 c2022g2Quotes
private theorem c2022g2OK : p271.wheel.CapTable c2022g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39498 c2022g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g3Quotes : List (ℕ×ℕ) := [(2,19750),(9,19752),(19,19756),(14,19766),(4,19773),(26,19777),(5,19790),(2,19793),(3,19795),(21,19797),(10,19805),(25,19811),(58,19819),(1,19838),(5,19839),(0,19844)]
private def c2022g3 := absTableU 4 39702 c2022g3Quotes
private theorem c2022g3OK : p271.wheel.CapTable c2022g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39702 c2022g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g4Quotes : List (ℕ×ℕ) := [(0,19850),(13,19852),(6,19861),(15,19865),(18,19871),(11,19879),(12,19883),(3,19888),(12,19890),(0,19897),(1,19898),(8,19899),(2,19904),(5,19907),(31,19912),(0,19926)]
private def c2022g4 := absTableU 4 39930 c2022g4Quotes
private theorem c2022g4OK : p271.wheel.CapTable c2022g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39930 c2022g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g5Quotes : List (ℕ×ℕ) := [(9,19929),(7,19933),(20,19936),(6,19944),(2,19949),(12,19952),(1,19954),(1,19956),(12,19959),(17,19968),(8,19972),(8,19976),(0,19981),(11,19982),(1,19986),(0,19987)]
private def c2022g5 := absTableU 4 40085 c2022g5Quotes
private theorem c2022g5OK : p271.wheel.CapTable c2022g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40085 c2022g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g6Quotes : List (ℕ×ℕ) := [(5,19994),(9,19997),(37,20003),(0,20015),(7,20016),(6,20018),(9,20020),(4,20026),(1,20029),(29,20030),(1,20047),(6,20049),(15,20052),(4,20059),(2,20063),(0,20066)]
private def c2022g6 := absTableU 4 40233 c2022g6Quotes
private theorem c2022g6OK : p271.wheel.CapTable c2022g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40233 c2022g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g7Quotes : List (ℕ×ℕ) := [(5,20068),(18,20070),(13,20080),(6,20085),(1,20090),(15,20091),(6,20096),(5,20100),(0,20106),(6,20107),(11,20110),(2,20113),(7,20115),(14,20118),(25,20123),(0,20133)]
private def c2022g7 := absTableU 4 40389 c2022g7Quotes
private theorem c2022g7OK : p271.wheel.CapTable c2022g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40389 c2022g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g8Quotes : List (ℕ×ℕ) := [(13,20134),(4,20138),(9,20142),(7,20147),(4,20150),(3,20152),(0,20155),(23,20156),(0,20170),(1,20171),(4,20172),(6,20175),(4,20180),(4,20182),(19,20184),(0,20191)]
private def c2022g8 := absTableU 4 40540 c2022g8Quotes
private theorem c2022g8OK : p271.wheel.CapTable c2022g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40540 c2022g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g9Quotes : List (ℕ×ℕ) := [(9,20195),(8,20200),(1,20204),(7,20206),(0,20210),(5,20211),(0,20214),(18,20215),(5,20230),(0,20232),(6,20233),(0,20234),(2,20235),(6,20236),(19,20239),(0,20240)]
private def c2022g9 := absTableU 4 40671 c2022g9Quotes
private theorem c2022g9OK : p271.wheel.CapTable c2022g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40671 c2022g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g10Quotes : List (ℕ×ℕ) := [(2,20241),(3,20243),(2,20246),(16,20249),(14,20255),(2,20259),(2,20263),(6,20265),(2,20268),(9,20270),(0,20274),(13,20275),(17,20283),(0,20287),(2,20288),(0,20290)]
private def c2022g10 := absTableU 4 40773 c2022g10Quotes
private theorem c2022g10OK : p271.wheel.CapTable c2022g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40773 c2022g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g11Quotes : List (ℕ×ℕ) := [(0,20291),(19,20292),(4,20297),(5,20298),(10,20302),(17,20304),(1,20311),(8,20313),(19,20317),(8,20324),(14,20331),(0,20337),(0,20338),(1,20339),(6,20340),(0,20344)]
private def c2022g11 := absTableU 4 40879 c2022g11Quotes
private theorem c2022g11OK : p271.wheel.CapTable c2022g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40879 c2022g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g12Quotes : List (ℕ×ℕ) := [(4,20354),(2,20356),(0,20360),(12,20361),(5,20363),(21,20367),(6,20373),(2,20376),(4,20379),(9,20381),(19,20385),(12,20397),(7,20403),(4,20407),(0,20410),(0,20411)]
private def c2022g12 := absTableU 4 41020 c2022g12Quotes
private theorem c2022g12OK : p271.wheel.CapTable c2022g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41020 c2022g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g13Quotes : List (ℕ×ℕ) := [(2,20418),(0,20421),(4,20422),(29,20425),(20,20436),(2,20440),(11,20443),(11,20451),(2,20454),(0,20456),(1,20457),(5,20458),(11,20462),(31,20468),(17,20485),(0,20492)]
private def c2022g13 := absTableU 4 41160 c2022g13Quotes
private theorem c2022g13OK : p271.wheel.CapTable c2022g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41160 c2022g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g14Quotes : List (ℕ×ℕ) := [(3,20495),(18,20498),(5,20510),(7,20511),(1,20515),(7,20518),(4,20522),(7,20523),(9,20529),(22,20534),(8,20538),(32,20543),(16,20558),(2,20565),(1,20568),(0,20569)]
private def c2022g14 := absTableU 4 41333 c2022g14Quotes
private theorem c2022g14OK : p271.wheel.CapTable c2022g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41333 c2022g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g15Quotes : List (ℕ×ℕ) := [(6,20570),(0,20576),(0,20577),(17,20578),(4,20589),(0,20591),(48,20592),(0,20611),(10,20614),(12,20620),(20,20627),(8,20635),(10,20638),(6,20641),(27,20645),(0,20658)]
private def c2022g15 := absTableU 4 41498 c2022g15Quotes
private theorem c2022g15OK : p271.wheel.CapTable c2022g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41498 c2022g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g16Quotes : List (ℕ×ℕ) := [(3,20659),(1,20663),(1,20664),(12,20666),(55,20670),(3,20695),(9,20697),(7,20703),(5,20706),(9,20712),(29,20718),(13,20732),(13,20736),(4,20742),(3,20746),(0,20750)]
private def c2022g16 := absTableU 4 41685 c2022g16Quotes
private theorem c2022g16OK : p271.wheel.CapTable c2022g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41685 c2022g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g17Quotes : List (ℕ×ℕ) := [(1,20753),(2,20754),(0,20757),(34,20759),(14,20773),(26,20779),(5,20791),(11,20794),(13,20799),(1,20809),(17,20810),(22,20816),(23,20826),(15,20836),(10,20844),(0,20849)]
private def c2022g17 := absTableU 4 41878 c2022g17Quotes
private theorem c2022g17OK : p271.wheel.CapTable c2022g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 41878 c2022g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g18Quotes : List (ℕ×ℕ) := [(13,20850),(9,20856),(0,20861),(0,20862),(3,20863),(8,20865),(73,20871),(12,20904),(4,20915),(14,20917),(0,20922),(11,20923),(10,20927),(1,20933),(42,20935),(0,20952)]
private def c2022g18 := absTableU 4 42088 c2022g18Quotes
private theorem c2022g18OK : p271.wheel.CapTable c2022g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42088 c2022g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g19Quotes : List (ℕ×ℕ) := [(18,20954),(14,20960),(21,20966),(9,20979),(33,20983),(4,21001),(0,21002),(5,21003),(29,21008),(17,21022),(23,21031),(1,21043),(13,21044),(18,21051),(31,21059),(0,21077)]
private def c2022g19 := absTableU 4 42306 c2022g19Quotes
private theorem c2022g19OK : p271.wheel.CapTable c2022g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42306 c2022g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g20Quotes : List (ℕ×ℕ) := [(8,21083),(4,21084),(42,21086),(28,21102),(31,21115),(3,21134),(20,21135),(15,21143),(40,21148),(8,21168),(3,21169),(28,21174),(43,21191),(6,21208),(32,21214),(0,21232)]
private def c2022g20 := absTableU 4 42568 c2022g20Quotes
private theorem c2022g20OK : p271.wheel.CapTable c2022g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42568 c2022g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g21Quotes : List (ℕ×ℕ) := [(16,21234),(26,21246),(23,21260),(12,21269),(34,21273),(81,21288),(17,21322),(40,21335),(2,21349),(27,21350),(8,21367),(97,21374),(44,21420),(5,21443),(8,21448),(0,21453)]
private def c2022g21 := absTableU 4 42904 c2022g21Quotes
private theorem c2022g21OK : p271.wheel.CapTable c2022g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 42904 c2022g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2022g22Quotes : List (ℕ×ℕ) := [(1,21456),(45,21457),(83,21482),(26,21518),(1,21534),(78,21536),(54,21566),(67,21591),(3,21624),(5,21626),(70,21630),(146,21665),(0,21728),(149,21729),(0,21800)]
private def c2022g22 := absTableU 4 43380 c2022g22Quotes
private theorem c2022g22OK : p271.wheel.CapTable c2022g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 43380 c2022g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2022 := ((((c2022g0 ++ c2022g1) ++ (c2022g2 ++ (c2022g3 ++ c2022g4))) ++ ((c2022g5 ++ (c2022g6 ++ c2022g7)) ++ (c2022g8 ++ (c2022g9 ++ c2022g10)))) ++ (((c2022g11 ++ (c2022g12 ++ c2022g13)) ++ (c2022g14 ++ (c2022g15 ++ c2022g16))) ++ ((c2022g17 ++ (c2022g18 ++ c2022g19)) ++ (c2022g20 ++ (c2022g21 ++ c2022g22)))))
theorem paid2022 : PrimeHeightJob row job step2022 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2022g0OK c2022g1OK) (PhysicalCap.append c2022g2OK (PhysicalCap.append c2022g3OK c2022g4OK))) (PhysicalCap.append (PhysicalCap.append c2022g5OK (PhysicalCap.append c2022g6OK c2022g7OK)) (PhysicalCap.append c2022g8OK (PhysicalCap.append c2022g9OK c2022g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2022g11OK (PhysicalCap.append c2022g12OK c2022g13OK)) (PhysicalCap.append c2022g14OK (PhysicalCap.append c2022g15OK c2022g16OK))) (PhysicalCap.append (PhysicalCap.append c2022g17OK (PhysicalCap.append c2022g18OK c2022g19OK)) (PhysicalCap.append c2022g20OK (PhysicalCap.append c2022g21OK c2022g22OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2022 rfl (by decide +kernel) (by decide +kernel)
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1280206051778000000 234755000000 756327699000000
private def c2024g0Quotes : List (ℕ×ℕ) := [(92,18117),(34,18154),(69,18173),(12,18201),(38,18213),(56,18229),(1,18254),(23,18255),(33,18269),(38,18284),(7,18304),(1,18308),(25,18310),(44,18323),(23,18340),(0,18352)]
private def c2024g0 := absTableU 4 36195 c2024g0Quotes
private theorem c2024g0OK : p271.wheel.CapTable c2024g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36195 c2024g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g1Quotes : List (ℕ×ℕ) := [(7,18360),(38,18362),(42,18377),(1,18397),(9,18399),(16,18404),(1,18417),(30,18419),(18,18434),(18,18445),(4,18451),(13,18453),(5,18461),(37,18465),(14,18476),(0,18481)]
private def c2024g1 := absTableU 4 36715 c2024g1Quotes
private theorem c2024g1OK : p271.wheel.CapTable c2024g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36715 c2024g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g2Quotes : List (ℕ×ℕ) := [(6,18485),(4,18491),(5,18496),(26,18500),(6,18510),(6,18515),(28,18517),(7,18535),(2,18538),(0,18540),(0,18541),(24,18542),(2,18553),(29,18554),(4,18566),(0,18569)]
private def c2024g2 := absTableU 4 36996 c2024g2Quotes
private theorem c2024g2OK : p271.wheel.CapTable c2024g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36996 c2024g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g3Quotes : List (ℕ×ℕ) := [(4,18573),(25,18577),(10,18583),(2,18586),(2,18590),(27,18592),(10,18601),(2,18607),(4,18610),(24,18615),(14,18623),(5,18630),(7,18636),(3,18639),(14,18642),(0,18647)]
private def c2024g3 := absTableU 4 37167 c2024g3Quotes
private theorem c2024g3OK : p271.wheel.CapTable c2024g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37167 c2024g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g4Quotes : List (ℕ×ℕ) := [(13,18654),(3,18659),(40,18663),(3,18676),(10,18677),(2,18680),(2,18681),(3,18683),(5,18686),(10,18691),(30,18695),(1,18710),(2,18711),(4,18713),(10,18714),(0,18723)]
private def c2024g4 := absTableU 4 37345 c2024g4Quotes
private theorem c2024g4OK : p271.wheel.CapTable c2024g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37345 c2024g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g5Quotes : List (ℕ×ℕ) := [(6,18730),(14,18732),(16,18738),(3,18748),(3,18750),(2,18755),(24,18759),(2,18773),(9,18774),(15,18781),(3,18788),(7,18790),(1,18793),(7,18795),(3,18798),(0,18802)]
private def c2024g5 := absTableU 4 37527 c2024g5Quotes
private theorem c2024g5OK : p271.wheel.CapTable c2024g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37527 c2024g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g6Quotes : List (ℕ×ℕ) := [(4,18816),(10,18819),(8,18824),(9,18828),(4,18833),(5,18836),(6,18838),(5,18844),(12,18850),(8,18853),(6,18857),(0,18860),(20,18862),(4,18870),(1,18875),(0,18876)]
private def c2024g6 := absTableU 4 37691 c2024g6Quotes
private theorem c2024g6OK : p271.wheel.CapTable c2024g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37691 c2024g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g7Quotes : List (ℕ×ℕ) := [(9,18879),(1,18884),(4,18885),(4,18886),(3,18887),(12,18889),(6,18891),(3,18895),(14,18898),(5,18906),(0,18909),(0,18910),(1,18911),(0,18913),(6,18914),(0,18918)]
private def c2024g7 := absTableU 4 37815 c2024g7Quotes
private theorem c2024g7OK : p271.wheel.CapTable c2024g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37815 c2024g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g8Quotes : List (ℕ×ℕ) := [(0,18921),(3,18922),(12,18926),(7,18930),(10,18934),(1,18939),(2,18941),(5,18944),(11,18949),(8,18953),(0,18955),(1,18957),(2,18958),(4,18959),(0,18962),(0,18963)]
private def c2024g8 := absTableU 4 37911 c2024g8Quotes
private theorem c2024g8OK : p271.wheel.CapTable c2024g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37911 c2024g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g9Quotes : List (ℕ×ℕ) := [(4,18965),(6,18968),(1,18972),(4,18974),(5,18976),(17,18978),(1,18989),(2,18992),(0,18993),(4,18995),(2,18998),(4,19000),(9,19003),(0,19006),(8,19008),(0,19011)]
private def c2024g9 := absTableU 4 37998 c2024g9Quotes
private theorem c2024g9OK : p271.wheel.CapTable c2024g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37998 c2024g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g10Quotes : List (ℕ×ℕ) := [(0,19012),(0,19013),(7,19014),(11,19018),(0,19020),(1,19021),(0,19023),(14,19024),(2,19028),(11,19031),(0,19035),(0,19036),(2,19037),(1,19038),(15,19040),(0,19045)]
private def c2024g10 := absTableU 4 38082 c2024g10Quotes
private theorem c2024g10OK : p271.wheel.CapTable c2024g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38082 c2024g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g11Quotes : List (ℕ×ℕ) := [(4,19050),(35,19052),(0,19062),(1,19063),(3,19065),(15,19068),(0,19070),(1,19071),(6,19073),(11,19079),(3,19082),(20,19083),(10,19094),(8,19100),(3,19102),(0,19106)]
private def c2024g11 := absTableU 4 38170 c2024g11Quotes
private theorem c2024g11OK : p271.wheel.CapTable c2024g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38170 c2024g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g12Quotes : List (ℕ×ℕ) := [(13,19108),(34,19114),(8,19125),(1,19129),(2,19130),(9,19131),(1,19135),(3,19137),(0,19140),(12,19141),(1,19149),(3,19150),(16,19153),(10,19161),(0,19165),(0,19166)]
private def c2024g12 := absTableU 4 38307 c2024g12Quotes
private theorem c2024g12OK : p271.wheel.CapTable c2024g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38307 c2024g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g13Quotes : List (ℕ×ℕ) := [(0,19171),(20,19173),(12,19182),(3,19187),(9,19188),(2,19191),(12,19194),(0,19199),(6,19201),(32,19202),(2,19222),(2,19225),(25,19227),(10,19237),(10,19241),(0,19245)]
private def c2024g13 := absTableU 4 38451 c2024g13Quotes
private theorem c2024g13OK : p271.wheel.CapTable c2024g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38451 c2024g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g14Quotes : List (ℕ×ℕ) := [(22,19246),(10,19256),(2,19259),(17,19261),(0,19267),(0,19268),(26,19269),(8,19283),(15,19288),(24,19295),(38,19309),(0,19323),(6,19324),(2,19328),(10,19330),(0,19338)]
private def c2024g14 := absTableU 4 38613 c2024g14Quotes
private theorem c2024g14OK : p271.wheel.CapTable c2024g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38613 c2024g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g15Quotes : List (ℕ×ℕ) := [(4,19345),(1,19347),(1,19349),(2,19350),(3,19353),(15,19356),(5,19361),(40,19366),(3,19381),(16,19384),(3,19391),(12,19393),(11,19400),(23,19405),(0,19419),(0,19420)]
private def c2024g15 := absTableU 4 38820 c2024g15Quotes
private theorem c2024g15OK : p271.wheel.CapTable c2024g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38820 c2024g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g16Quotes : List (ℕ×ℕ) := [(5,19421),(12,19426),(0,19431),(18,19432),(26,19438),(20,19451),(6,19458),(9,19461),(17,19468),(7,19480),(9,19481),(18,19486),(2,19492),(2,19495),(2,19496),(0,19497)]
private def c2024g16 := absTableU 4 38976 c2024g16Quotes
private theorem c2024g16OK : p271.wheel.CapTable c2024g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 38976 c2024g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g17Quotes : List (ℕ×ℕ) := [(3,19499),(19,19501),(8,19508),(6,19514),(17,19516),(5,19531),(50,19534),(8,19554),(30,19557),(2,19570),(7,19572),(9,19576),(1,19583),(35,19585),(0,19598),(0,19599)]
private def c2024g17 := absTableU 4 39147 c2024g17Quotes
private theorem c2024g17OK : p271.wheel.CapTable c2024g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39147 c2024g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g18Quotes : List (ℕ×ℕ) := [(2,19605),(1,19606),(11,19607),(29,19612),(11,19622),(29,19627),(22,19645),(14,19657),(12,19664),(4,19672),(27,19675),(20,19688),(15,19695),(12,19700),(2,19706),(0,19708)]
private def c2024g18 := absTableU 4 39377 c2024g18Quotes
private theorem c2024g18OK : p271.wheel.CapTable c2024g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39377 c2024g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g19Quotes : List (ℕ×ℕ) := [(33,19713),(38,19732),(26,19749),(9,19755),(16,19762),(11,19769),(12,19774),(15,19781),(67,19789),(41,19815),(21,19829),(13,19838),(2,19848),(36,19850),(2,19870),(0,19873)]
private def c2024g19 := absTableU 4 39613 c2024g19Quotes
private theorem c2024g19OK : p271.wheel.CapTable c2024g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39613 c2024g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g20Quotes : List (ℕ×ℕ) := [(12,19875),(100,19881),(54,19933),(12,19958),(0,19967),(12,19968),(41,19971),(90,19990),(69,20024),(8,20063),(12,20068),(54,20076),(78,20098),(77,20131),(38,20172),(0,20189)]
private def c2024g20 := absTableU 4 39981 c2024g20Quotes
private theorem c2024g20OK : p271.wheel.CapTable c2024g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 39981 c2024g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2024g21Quotes : List (ℕ×ℕ) := [(91,20243),(137,20287),(0,20344)]
private def c2024g21 := absTableU 4 40776 c2024g21Quotes
private theorem c2024g21OK : p271.wheel.CapTable c2024g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 40776 c2024g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2024 := ((((c2024g0 ++ c2024g1) ++ (c2024g2 ++ (c2024g3 ++ c2024g4))) ++ ((c2024g5 ++ (c2024g6 ++ c2024g7)) ++ (c2024g8 ++ (c2024g9 ++ c2024g10)))) ++ (((c2024g11 ++ c2024g12) ++ (c2024g13 ++ (c2024g14 ++ c2024g15))) ++ ((c2024g16 ++ (c2024g17 ++ c2024g18)) ++ (c2024g19 ++ (c2024g20 ++ c2024g21)))))
theorem paid2024 : PrimeHeightJob row job step2024 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2024g0OK c2024g1OK) (PhysicalCap.append c2024g2OK (PhysicalCap.append c2024g3OK c2024g4OK))) (PhysicalCap.append (PhysicalCap.append c2024g5OK (PhysicalCap.append c2024g6OK c2024g7OK)) (PhysicalCap.append c2024g8OK (PhysicalCap.append c2024g9OK c2024g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2024g11OK c2024g12OK) (PhysicalCap.append c2024g13OK (PhysicalCap.append c2024g14OK c2024g15OK))) (PhysicalCap.append (PhysicalCap.append c2024g16OK (PhysicalCap.append c2024g17OK c2024g18OK)) (PhysicalCap.append c2024g19OK (PhysicalCap.append c2024g20OK c2024g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2024 rfl (by decide +kernel) (by decide +kernel)
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1277018979582000000 234223000000 755756100000000
private def c2026g0Quotes : List (ℕ×ℕ) := [(36,16922),(39,16941),(40,16959),(13,16974),(31,16979),(27,16995),(32,17007),(16,17019),(20,17026),(16,17038),(10,17049),(44,17053),(5,17073),(43,17077),(9,17098),(0,17103)]
private def c2026g0 := absTableU 4 33618 c2026g0Quotes
private theorem c2026g0OK : p271.wheel.CapTable c2026g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33618 c2026g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g1Quotes : List (ℕ×ℕ) := [(2,17108),(17,17109),(11,17120),(1,17129),(40,17130),(0,17144),(0,17145),(6,17146),(7,17151),(20,17157),(10,17169),(24,17173),(2,17182),(8,17183),(2,17186),(0,17187)]
private def c2026g1 := absTableU 4 34032 c2026g1Quotes
private theorem c2026g1OK : p271.wheel.CapTable c2026g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34032 c2026g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g2Quotes : List (ℕ×ℕ) := [(5,17192),(17,17197),(21,17200),(13,17213),(1,17220),(12,17222),(0,17224),(25,17225),(6,17234),(9,17237),(19,17240),(8,17250),(4,17257),(0,17259),(6,17260),(0,17263)]
private def c2026g2 := absTableU 4 34206 c2026g2Quotes
private theorem c2026g2OK : p271.wheel.CapTable c2026g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34206 c2026g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g3Quotes : List (ℕ×ℕ) := [(9,17277),(2,17282),(2,17284),(11,17286),(14,17292),(1,17300),(19,17302),(5,17309),(8,17313),(37,17316),(13,17334),(2,17339),(0,17342),(15,17343),(0,17348),(0,17350)]
private def c2026g3 := absTableU 4 34403 c2026g3Quotes
private theorem c2026g3OK : p271.wheel.CapTable c2026g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34403 c2026g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g4Quotes : List (ℕ×ℕ) := [(14,17352),(4,17357),(2,17360),(6,17362),(15,17367),(24,17374),(5,17386),(2,17389),(1,17390),(17,17392),(0,17402),(7,17403),(3,17406),(5,17410),(11,17413),(0,17418)]
private def c2026g4 := absTableU 4 34558 c2026g4Quotes
private theorem c2026g4OK : p271.wheel.CapTable c2026g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34558 c2026g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g5Quotes : List (ℕ×ℕ) := [(8,17424),(2,17426),(3,17427),(15,17431),(0,17439),(8,17440),(4,17445),(11,17447),(2,17455),(10,17456),(24,17459),(6,17466),(2,17469),(12,17473),(5,17479),(0,17483)]
private def c2026g5 := absTableU 4 34704 c2026g5Quotes
private theorem c2026g5OK : p271.wheel.CapTable c2026g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34704 c2026g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g6Quotes : List (ℕ×ℕ) := [(2,17489),(2,17490),(12,17492),(25,17498),(4,17507),(0,17508),(0,17509),(0,17511),(3,17512),(0,17515),(32,17516),(13,17528),(3,17533),(6,17537),(3,17541),(0,17542)]
private def c2026g6 := absTableU 4 34842 c2026g6Quotes
private theorem c2026g6OK : p271.wheel.CapTable c2026g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34842 c2026g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g7Quotes : List (ℕ×ℕ) := [(9,17543),(1,17544),(8,17545),(0,17546),(5,17548),(7,17551),(6,17554),(1,17560),(31,17561),(6,17570),(0,17573),(15,17575),(16,17579),(1,17590),(12,17591),(0,17601)]
private def c2026g7 := absTableU 4 34965 c2026g7Quotes
private theorem c2026g7OK : p271.wheel.CapTable c2026g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34965 c2026g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g8Quotes : List (ℕ×ℕ) := [(2,17604),(0,17606),(5,17607),(5,17609),(4,17613),(3,17616),(5,17618),(7,17623),(4,17625),(1,17628),(6,17630),(2,17635),(5,17638),(13,17643),(2,17648),(0,17651)]
private def c2026g8 := absTableU 4 35103 c2026g8Quotes
private theorem c2026g8OK : p271.wheel.CapTable c2026g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35103 c2026g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g9Quotes : List (ℕ×ℕ) := [(1,17658),(10,17660),(9,17663),(7,17665),(6,17666),(4,17671),(6,17674),(1,17677),(3,17679),(9,17682),(1,17683),(3,17685),(3,17687),(5,17691),(7,17695),(0,17702)]
private def c2026g9 := absTableU 4 35198 c2026g9Quotes
private theorem c2026g9OK : p271.wheel.CapTable c2026g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35198 c2026g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g10Quotes : List (ℕ×ℕ) := [(8,17704),(3,17707),(11,17709),(0,17712),(0,17714),(7,17715),(0,17718),(12,17719),(0,17722),(12,17723),(7,17725),(4,17729),(1,17733),(5,17735),(0,17737),(0,17738)]
private def c2026g10 := absTableU 4 35290 c2026g10Quotes
private theorem c2026g10OK : p271.wheel.CapTable c2026g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35290 c2026g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g11Quotes : List (ℕ×ℕ) := [(5,17748),(10,17749),(3,17752),(2,17754),(0,17756),(1,17757),(3,17759),(0,17761),(8,17762),(23,17765),(4,17770),(2,17772),(6,17775),(2,17778),(10,17780),(0,17782)]
private def c2026g11 := absTableU 4 35389 c2026g11Quotes
private theorem c2026g11OK : p271.wheel.CapTable c2026g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35389 c2026g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g12Quotes : List (ℕ×ℕ) := [(7,17787),(2,17789),(2,17791),(5,17794),(3,17795),(14,17797),(1,17803),(17,17804),(1,17813),(10,17815),(9,17818),(24,17824),(0,17838),(5,17839),(1,17841),(0,17842)]
private def c2026g12 := absTableU 4 35494 c2026g12Quotes
private theorem c2026g12OK : p271.wheel.CapTable c2026g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35494 c2026g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g13Quotes : List (ℕ×ℕ) := [(15,17850),(1,17854),(10,17855),(6,17859),(1,17863),(5,17865),(9,17868),(2,17870),(23,17873),(13,17881),(4,17886),(5,17887),(2,17891),(28,17893),(0,17906),(0,17908)]
private def c2026g13 := absTableU 4 35622 c2026g13Quotes
private theorem c2026g13OK : p271.wheel.CapTable c2026g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35622 c2026g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g14Quotes : List (ℕ×ℕ) := [(3,17911),(11,17914),(15,17919),(10,17926),(18,17928),(8,17938),(12,17944),(7,17951),(0,17954),(5,17955),(7,17958),(4,17961),(4,17967),(7,17968),(10,17972),(0,17979)]
private def c2026g14 := absTableU 4 35766 c2026g14Quotes
private theorem c2026g14OK : p271.wheel.CapTable c2026g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35766 c2026g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g15Quotes : List (ℕ×ℕ) := [(7,17984),(7,17989),(13,17991),(8,17998),(3,18002),(2,18003),(12,18005),(1,18011),(4,18013),(25,18017),(2,18034),(3,18036),(15,18038),(14,18048),(0,18051),(0,18052)]
private def c2026g15 := absTableU 4 35916 c2026g15Quotes
private theorem c2026g15OK : p271.wheel.CapTable c2026g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35916 c2026g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g16Quotes : List (ℕ×ℕ) := [(8,18056),(12,18060),(1,18066),(14,18068),(1,18077),(0,18079),(0,18080),(40,18081),(6,18095),(20,18098),(0,18105),(21,18107),(1,18117),(6,18120),(0,18123),(0,18124)]
private def c2026g16 := absTableU 4 36060 c2026g16Quotes
private theorem c2026g16OK : p271.wheel.CapTable c2026g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36060 c2026g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g17Quotes : List (ℕ×ℕ) := [(35,18125),(11,18140),(0,18144),(0,18145),(3,18146),(11,18149),(56,18150),(5,18177),(5,18182),(5,18186),(31,18192),(2,18197),(4,18199),(9,18205),(12,18210),(0,18214)]
private def c2026g17 := absTableU 4 36214 c2026g17Quotes
private theorem c2026g17OK : p271.wheel.CapTable c2026g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36214 c2026g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g18Quotes : List (ℕ×ℕ) := [(5,18217),(7,18218),(37,18223),(7,18237),(10,18240),(12,18248),(1,18256),(14,18257),(13,18264),(55,18272),(16,18298),(14,18308),(11,18317),(3,18322),(8,18325),(0,18330)]
private def c2026g18 := absTableU 4 36421 c2026g18Quotes
private theorem c2026g18OK : p271.wheel.CapTable c2026g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36421 c2026g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g19Quotes : List (ℕ×ℕ) := [(3,18337),(1,18339),(6,18341),(39,18342),(30,18363),(24,18376),(12,18386),(7,18394),(29,18399),(7,18420),(3,18423),(5,18429),(27,18431),(2,18443),(22,18445),(0,18452)]
private def c2026g19 := absTableU 4 36677 c2026g19Quotes
private theorem c2026g19OK : p271.wheel.CapTable c2026g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36677 c2026g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g20Quotes : List (ℕ×ℕ) := [(21,18461),(48,18469),(9,18484),(27,18493),(4,18507),(61,18508),(36,18543),(35,18558),(6,18578),(29,18581),(40,18588),(24,18603),(74,18620),(10,18655),(20,18662),(0,18667)]
private def c2026g20 := absTableU 4 36924 c2026g20Quotes
private theorem c2026g20OK : p271.wheel.CapTable c2026g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 36924 c2026g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2026g21Quotes : List (ℕ×ℕ) := [(17,18697),(5,18708),(73,18712),(19,18741),(26,18756),(69,18773),(69,18807),(39,18843),(98,18863),(58,18907),(42,18937),(126,18958),(0,19026)]
private def c2026g21 := absTableU 4 37457 c2026g21Quotes
private theorem c2026g21OK : p271.wheel.CapTable c2026g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 37457 c2026g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2026 := ((((c2026g0 ++ c2026g1) ++ (c2026g2 ++ (c2026g3 ++ c2026g4))) ++ ((c2026g5 ++ (c2026g6 ++ c2026g7)) ++ (c2026g8 ++ (c2026g9 ++ c2026g10)))) ++ (((c2026g11 ++ c2026g12) ++ (c2026g13 ++ (c2026g14 ++ c2026g15))) ++ ((c2026g16 ++ (c2026g17 ++ c2026g18)) ++ (c2026g19 ++ (c2026g20 ++ c2026g21)))))
theorem paid2026 : PrimeHeightJob row job step2026 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2026g0OK c2026g1OK) (PhysicalCap.append c2026g2OK (PhysicalCap.append c2026g3OK c2026g4OK))) (PhysicalCap.append (PhysicalCap.append c2026g5OK (PhysicalCap.append c2026g6OK c2026g7OK)) (PhysicalCap.append c2026g8OK (PhysicalCap.append c2026g9OK c2026g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2026g11OK c2026g12OK) (PhysicalCap.append c2026g13OK (PhysicalCap.append c2026g14OK c2026g15OK))) (PhysicalCap.append (PhysicalCap.append c2026g16OK (PhysicalCap.append c2026g17OK c2026g18OK)) (PhysicalCap.append c2026g19OK (PhysicalCap.append c2026g20OK c2026g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2026 rfl (by decide +kernel) (by decide +kernel)
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1274507185040000000 233693000000 755185364000000
private def c2028g0Quotes : List (ℕ×ℕ) := [(56,15815),(33,15840),(22,15863),(19,15869),(22,15882),(2,15898),(25,15903),(12,15911),(4,15916),(12,15920),(28,15925),(17,15936),(33,15943),(7,15960),(18,15963),(0,15972)]
private def c2028g0 := absTableU 4 31269 c2028g0Quotes
private theorem c2028g0OK : p271.wheel.CapTable c2028g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31269 c2028g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g1Quotes : List (ℕ×ℕ) := [(20,15977),(22,15986),(14,15994),(9,16004),(4,16009),(1,16014),(10,16016),(15,16022),(27,16033),(2,16038),(8,16041),(20,16045),(5,16051),(23,16056),(6,16066),(0,16071)]
private def c2028g1 := absTableU 4 31600 c2028g1Quotes
private theorem c2028g1OK : p271.wheel.CapTable c2028g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31600 c2028g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g2Quotes : List (ℕ×ℕ) := [(1,16074),(13,16075),(5,16081),(5,16086),(10,16092),(9,16097),(3,16102),(19,16105),(4,16113),(0,16115),(18,16116),(12,16123),(10,16131),(1,16136),(3,16137),(0,16142)]
private def c2028g2 := absTableU 4 31811 c2028g2Quotes
private theorem c2028g2OK : p271.wheel.CapTable c2028g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31811 c2028g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g3Quotes : List (ℕ×ℕ) := [(16,16147),(0,16152),(8,16154),(3,16158),(10,16160),(8,16165),(9,16170),(2,16173),(14,16175),(7,16183),(11,16186),(10,16188),(9,16192),(23,16197),(0,16204),(0,16205)]
private def c2028g3 := absTableU 4 31956 c2028g3Quotes
private theorem c2028g3OK : p271.wheel.CapTable c2028g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31956 c2028g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g4Quotes : List (ℕ×ℕ) := [(8,16209),(10,16214),(7,16216),(16,16218),(4,16229),(20,16233),(6,16240),(10,16245),(1,16249),(1,16251),(3,16252),(14,16253),(2,16263),(25,16267),(6,16275),(0,16276)]
private def c2028g4 := absTableU 4 32105 c2028g4Quotes
private theorem c2028g4OK : p271.wheel.CapTable c2028g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32105 c2028g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g5Quotes : List (ℕ×ℕ) := [(0,16280),(9,16282),(27,16284),(13,16301),(4,16304),(4,16307),(6,16309),(16,16315),(8,16321),(9,16328),(8,16331),(6,16335),(6,16340),(11,16343),(3,16348),(0,16352)]
private def c2028g5 := absTableU 4 32259 c2028g5Quotes
private theorem c2028g5OK : p271.wheel.CapTable c2028g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32259 c2028g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g6Quotes : List (ℕ×ℕ) := [(17,16353),(0,16360),(19,16361),(8,16370),(0,16371),(0,16372),(1,16373),(6,16374),(9,16378),(15,16383),(4,16391),(7,16393),(7,16398),(2,16403),(15,16405),(0,16407)]
private def c2028g6 := absTableU 4 32407 c2028g6Quotes
private theorem c2028g6OK : p271.wheel.CapTable c2028g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32407 c2028g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g7Quotes : List (ℕ×ℕ) := [(6,16409),(10,16413),(0,16418),(4,16419),(3,16422),(9,16424),(12,16428),(1,16437),(22,16438),(1,16442),(5,16443),(1,16446),(2,16448),(17,16451),(5,16457),(0,16461)]
private def c2028g7 := absTableU 4 32534 c2028g7Quotes
private theorem c2028g7OK : p271.wheel.CapTable c2028g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32534 c2028g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g8Quotes : List (ℕ×ℕ) := [(7,16463),(5,16469),(0,16472),(1,16473),(6,16474),(17,16477),(0,16484),(5,16485),(15,16489),(8,16493),(3,16497),(1,16502),(7,16503),(3,16509),(15,16513),(0,16519)]
private def c2028g8 := absTableU 4 32648 c2028g8Quotes
private theorem c2028g8OK : p271.wheel.CapTable c2028g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32648 c2028g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g9Quotes : List (ℕ×ℕ) := [(1,16522),(17,16524),(0,16528),(3,16529),(9,16530),(0,16536),(7,16539),(0,16541),(7,16543),(6,16546),(5,16548),(1,16552),(2,16554),(4,16556),(9,16560),(0,16562)]
private def c2028g9 := absTableU 4 32770 c2028g9Quotes
private theorem c2028g9OK : p271.wheel.CapTable c2028g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32770 c2028g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g10Quotes : List (ℕ×ℕ) := [(12,16563),(0,16566),(2,16567),(11,16570),(0,16572),(17,16573),(11,16574),(16,16580),(1,16591),(0,16592),(0,16593),(8,16596),(1,16600),(3,16601),(7,16603),(0,16606)]
private def c2028g10 := absTableU 4 32857 c2028g10Quotes
private theorem c2028g10OK : p271.wheel.CapTable c2028g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32857 c2028g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g11Quotes : List (ℕ×ℕ) := [(6,16608),(13,16613),(16,16617),(15,16621),(15,16627),(2,16635),(7,16637),(4,16645),(19,16649),(0,16654),(1,16656),(0,16658),(4,16659),(2,16661),(4,16663),(0,16668)]
private def c2028g11 := absTableU 4 32970 c2028g11Quotes
private theorem c2028g11OK : p271.wheel.CapTable c2028g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32970 c2028g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g12Quotes : List (ℕ×ℕ) := [(2,16671),(0,16674),(8,16675),(9,16681),(2,16685),(3,16686),(2,16690),(9,16691),(20,16697),(5,16703),(13,16707),(7,16711),(4,16713),(4,16718),(7,16721),(0,16729)]
private def c2028g12 := absTableU 4 33102 c2028g12Quotes
private theorem c2028g12OK : p271.wheel.CapTable c2028g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33102 c2028g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g13Quotes : List (ℕ×ℕ) := [(17,16733),(0,16741),(3,16742),(11,16745),(0,16751),(35,16752),(0,16763),(10,16764),(0,16770),(6,16772),(3,16777),(1,16779),(10,16780),(5,16782),(10,16786),(0,16791)]
private def c2028g13 := absTableU 4 33225 c2028g13Quotes
private theorem c2028g13OK : p271.wheel.CapTable c2028g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33225 c2028g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g14Quotes : List (ℕ×ℕ) := [(4,16799),(13,16801),(18,16807),(12,16814),(0,16820),(16,16821),(0,16829),(3,16830),(9,16832),(0,16836),(7,16837),(16,16841),(29,16844),(0,16855),(1,16856),(0,16858)]
private def c2028g14 := absTableU 4 33361 c2028g14Quotes
private theorem c2028g14OK : p271.wheel.CapTable c2028g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33361 c2028g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g15Quotes : List (ℕ×ℕ) := [(8,16859),(13,16862),(2,16869),(12,16871),(4,16881),(11,16884),(2,16891),(17,16894),(3,16902),(0,16907),(18,16908),(38,16916),(5,16932),(0,16936),(26,16937),(0,16951)]
private def c2028g15 := absTableU 4 33505 c2028g15Quotes
private theorem c2028g15OK : p271.wheel.CapTable c2028g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33505 c2028g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g16Quotes : List (ℕ×ℕ) := [(0,16954),(0,16955),(0,16956),(1,16957),(0,16958),(11,16959),(16,16962),(12,16970),(0,16974),(32,16975),(1,16988),(7,16990),(6,16994),(18,16997),(22,17006),(0,17012)]
private def c2028g16 := absTableU 4 33688 c2028g16Quotes
private theorem c2028g16OK : p271.wheel.CapTable c2028g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33688 c2028g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g17Quotes : List (ℕ×ℕ) := [(14,17016),(29,17023),(14,17037),(1,17046),(10,17048),(1,17051),(0,17053),(8,17054),(2,17057),(14,17059),(53,17065),(4,17090),(13,17092),(0,17101),(26,17102),(0,17111)]
private def c2028g17 := absTableU 4 33834 c2028g17Quotes
private theorem c2028g17OK : p271.wheel.CapTable c2028g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 33834 c2028g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g18Quotes : List (ℕ×ℕ) := [(5,17112),(12,17117),(18,17123),(13,17132),(36,17137),(17,17159),(2,17169),(28,17172),(6,17179),(2,17183),(20,17184),(3,17194),(45,17198),(3,17216),(17,17219),(0,17224)]
private def c2028g18 := absTableU 4 34039 c2028g18Quotes
private theorem c2028g18OK : p271.wheel.CapTable c2028g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34039 c2028g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g19Quotes : List (ℕ×ℕ) := [(13,17230),(31,17233),(4,17248),(12,17249),(34,17257),(5,17274),(24,17276),(9,17287),(2,17291),(54,17294),(23,17317),(0,17330),(25,17331),(11,17343),(35,17344),(0,17366)]
private def c2028g19 := absTableU 4 34290 c2028g19Quotes
private theorem c2028g19OK : p271.wheel.CapTable c2028g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34290 c2028g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g20Quotes : List (ℕ×ℕ) := [(14,17368),(83,17375),(37,17418),(18,17436),(9,17445),(3,17450),(43,17452),(29,17467),(52,17485),(42,17507),(10,17525),(8,17531),(156,17535),(20,17607),(23,17618),(0,17633)]
private def c2028g20 := absTableU 4 34590 c2028g20Quotes
private theorem c2028g20OK : p271.wheel.CapTable c2028g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 34590 c2028g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2028g21Quotes : List (ℕ×ℕ) := [(93,17718),(0,17761)]
private def c2028g21 := absTableU 4 35325 c2028g21Quotes
private theorem c2028g21OK : p271.wheel.CapTable c2028g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 35325 c2028g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2028 := ((((c2028g0 ++ c2028g1) ++ (c2028g2 ++ (c2028g3 ++ c2028g4))) ++ ((c2028g5 ++ (c2028g6 ++ c2028g7)) ++ (c2028g8 ++ (c2028g9 ++ c2028g10)))) ++ (((c2028g11 ++ c2028g12) ++ (c2028g13 ++ (c2028g14 ++ c2028g15))) ++ ((c2028g16 ++ (c2028g17 ++ c2028g18)) ++ (c2028g19 ++ (c2028g20 ++ c2028g21)))))
theorem paid2028 : PrimeHeightJob row job step2028 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2028g0OK c2028g1OK) (PhysicalCap.append c2028g2OK (PhysicalCap.append c2028g3OK c2028g4OK))) (PhysicalCap.append (PhysicalCap.append c2028g5OK (PhysicalCap.append c2028g6OK c2028g7OK)) (PhysicalCap.append c2028g8OK (PhysicalCap.append c2028g9OK c2028g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2028g11OK c2028g12OK) (PhysicalCap.append c2028g13OK (PhysicalCap.append c2028g14OK c2028g15OK))) (PhysicalCap.append (PhysicalCap.append c2028g16OK (PhysicalCap.append c2028g17OK c2028g18OK)) (PhysicalCap.append c2028g19OK (PhysicalCap.append c2028g20OK c2028g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2028 rfl (by decide +kernel) (by decide +kernel)
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1271559671543000000 233164000000 754615490000000
private def c2030g0Quotes : List (ℕ×ℕ) := [(55,14777),(43,14802),(12,14820),(28,14830),(26,14848),(10,14859),(9,14864),(27,14870),(6,14885),(11,14888),(21,14894),(12,14904),(9,14910),(1,14916),(11,14918),(0,14925)]
private def c2030g0 := absTableU 4 29075 c2030g0Quotes
private theorem c2030g0OK : p271.wheel.CapTable c2030g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29075 c2030g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g1Quotes : List (ℕ×ℕ) := [(26,14927),(3,14942),(0,14944),(31,14945),(0,14955),(12,14956),(5,14962),(0,14970),(10,14971),(9,14975),(12,14980),(9,14986),(1,14990),(10,14992),(9,14998),(0,15000)]
private def c2030g1 := absTableU 4 29376 c2030g1Quotes
private theorem c2030g1OK : p271.wheel.CapTable c2030g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29376 c2030g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g2Quotes : List (ℕ×ℕ) := [(1,15004),(4,15007),(4,15008),(16,15011),(14,15016),(0,15022),(3,15023),(1,15026),(18,15030),(7,15040),(0,15044),(2,15045),(8,15048),(0,15052),(9,15053),(0,15056)]
private def c2030g2 := absTableU 4 29541 c2030g2Quotes
private theorem c2030g2OK : p271.wheel.CapTable c2030g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29541 c2030g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g3Quotes : List (ℕ×ℕ) := [(1,15059),(2,15061),(4,15064),(18,15069),(3,15072),(1,15074),(3,15076),(5,15079),(10,15082),(3,15086),(0,15089),(9,15091),(2,15095),(0,15097),(10,15098),(0,15100)]
private def c2030g3 := absTableU 4 29652 c2030g3Quotes
private theorem c2030g3OK : p271.wheel.CapTable c2030g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29652 c2030g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g4Quotes : List (ℕ×ℕ) := [(9,15105),(7,15107),(2,15109),(11,15110),(4,15115),(1,15119),(20,15120),(2,15131),(0,15134),(7,15135),(4,15139),(1,15141),(0,15142),(3,15143),(9,15146),(0,15148)]
private def c2030g4 := absTableU 4 29742 c2030g4Quotes
private theorem c2030g4OK : p271.wheel.CapTable c2030g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29742 c2030g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g5Quotes : List (ℕ×ℕ) := [(5,15149),(14,15151),(4,15155),(19,15156),(7,15163),(16,15166),(6,15174),(2,15178),(0,15180),(1,15181),(2,15182),(16,15183),(5,15188),(10,15192),(6,15197),(0,15200)]
private def c2030g5 := absTableU 4 29839 c2030g5Quotes
private theorem c2030g5OK : p271.wheel.CapTable c2030g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29839 c2030g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g6Quotes : List (ℕ×ℕ) := [(4,15204),(8,15207),(7,15211),(0,15217),(7,15218),(11,15221),(0,15225),(0,15226),(9,15228),(10,15231),(5,15235),(2,15240),(6,15242),(3,15244),(9,15247),(0,15255)]
private def c2030g6 := absTableU 4 29979 c2030g6Quotes
private theorem c2030g6OK : p271.wheel.CapTable c2030g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 29979 c2030g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g7Quotes : List (ℕ×ℕ) := [(3,15259),(6,15260),(2,15264),(2,15265),(6,15267),(22,15272),(1,15278),(1,15279),(7,15280),(0,15284),(1,15285),(9,15286),(2,15290),(13,15292),(5,15302),(0,15306)]
private def c2030g7 := absTableU 4 30094 c2030g7Quotes
private theorem c2030g7OK : p271.wheel.CapTable c2030g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30094 c2030g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g8Quotes : List (ℕ×ℕ) := [(5,15309),(16,15312),(1,15317),(6,15318),(0,15322),(0,15326),(0,15327),(4,15328),(4,15332),(1,15335),(9,15336),(1,15340),(2,15341),(12,15344),(0,15347),(0,15348)]
private def c2030g8 := absTableU 4 30196 c2030g8Quotes
private theorem c2030g8OK : p271.wheel.CapTable c2030g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30196 c2030g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g9Quotes : List (ℕ×ℕ) := [(5,15351),(8,15353),(1,15356),(0,15358),(10,15359),(1,15360),(2,15362),(6,15364),(1,15368),(2,15370),(4,15371),(0,15374),(14,15376),(0,15382),(4,15383),(0,15385)]
private def c2030g9 := absTableU 4 30279 c2030g9Quotes
private theorem c2030g9OK : p271.wheel.CapTable c2030g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30279 c2030g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g10Quotes : List (ℕ×ℕ) := [(6,15391),(0,15396),(6,15397),(3,15398),(0,15400),(12,15401),(3,15407),(1,15409),(3,15410),(3,15411),(2,15413),(5,15415),(4,15416),(2,15420),(0,15423),(0,15424)]
private def c2030g10 := absTableU 4 30366 c2030g10Quotes
private theorem c2030g10OK : p271.wheel.CapTable c2030g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30366 c2030g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g11Quotes : List (ℕ×ℕ) := [(5,15425),(14,15428),(6,15431),(3,15432),(3,15433),(1,15436),(1,15438),(4,15439),(10,15441),(5,15447),(6,15451),(13,15453),(3,15456),(0,15459),(0,15460),(0,15461)]
private def c2030g11 := absTableU 4 30433 c2030g11Quotes
private theorem c2030g11OK : p271.wheel.CapTable c2030g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30433 c2030g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g12Quotes : List (ℕ×ℕ) := [(0,15465),(0,15466),(0,15467),(3,15468),(13,15471),(11,15480),(3,15484),(3,15486),(0,15489),(8,15490),(8,15493),(3,15498),(18,15500),(4,15508),(5,15511),(0,15515)]
private def c2030g12 := absTableU 4 30537 c2030g12Quotes
private theorem c2030g12OK : p271.wheel.CapTable c2030g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30537 c2030g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g13Quotes : List (ℕ×ℕ) := [(14,15516),(3,15524),(8,15526),(0,15529),(1,15530),(8,15532),(0,15534),(1,15535),(27,15536),(2,15547),(6,15548),(3,15551),(9,15555),(1,15559),(2,15561),(0,15562)]
private def c2030g13 := absTableU 4 30632 c2030g13Quotes
private theorem c2030g13OK : p271.wheel.CapTable c2030g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30632 c2030g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g14Quotes : List (ℕ×ℕ) := [(5,15563),(6,15565),(10,15568),(0,15572),(5,15573),(8,15577),(14,15582),(0,15588),(1,15589),(1,15590),(12,15592),(4,15597),(4,15599),(1,15601),(12,15603),(0,15610)]
private def c2030g14 := absTableU 4 30734 c2030g14Quotes
private theorem c2030g14OK : p271.wheel.CapTable c2030g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30734 c2030g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g15Quotes : List (ℕ×ℕ) := [(0,15613),(8,15614),(8,15617),(3,15622),(1,15623),(16,15625),(9,15631),(2,15636),(11,15638),(1,15644),(1,15646),(12,15648),(6,15655),(4,15658),(6,15659),(0,15661)]
private def c2030g15 := absTableU 4 30839 c2030g15Quotes
private theorem c2030g15OK : p271.wheel.CapTable c2030g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30839 c2030g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g16Quotes : List (ℕ×ℕ) := [(6,15663),(15,15669),(9,15675),(6,15678),(3,15682),(6,15685),(3,15688),(11,15689),(0,15692),(12,15693),(2,15701),(0,15703),(9,15704),(18,15709),(12,15716),(0,15724)]
private def c2030g16 := absTableU 4 30943 c2030g16Quotes
private theorem c2030g16OK : p271.wheel.CapTable c2030g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 30943 c2030g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g17Quotes : List (ℕ×ℕ) := [(0,15725),(3,15726),(9,15728),(2,15730),(0,15734),(14,15735),(16,15744),(2,15747),(0,15749),(23,15751),(0,15761),(24,15762),(0,15773),(1,15774),(6,15777),(0,15780)]
private def c2030g17 := absTableU 4 31071 c2030g17Quotes
private theorem c2030g17OK : p271.wheel.CapTable c2030g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31071 c2030g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g18Quotes : List (ℕ×ℕ) := [(2,15782),(0,15784),(1,15785),(28,15786),(21,15799),(5,15804),(4,15807),(4,15809),(25,15812),(6,15826),(2,15828),(1,15830),(7,15831),(11,15836),(5,15838),(0,15840)]
private def c2030g18 := absTableU 4 31189 c2030g18Quotes
private theorem c2030g18OK : p271.wheel.CapTable c2030g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31189 c2030g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g19Quotes : List (ℕ×ℕ) := [(2,15843),(4,15844),(6,15848),(43,15851),(2,15873),(8,15876),(2,15879),(0,15882),(14,15883),(8,15892),(0,15901),(8,15903),(17,15906),(19,15912),(2,15921),(0,15923)]
private def c2030g19 := absTableU 4 31329 c2030g19Quotes
private theorem c2030g19OK : p271.wheel.CapTable c2030g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31329 c2030g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g20Quotes : List (ℕ×ℕ) := [(9,15926),(2,15930),(14,15931),(15,15936),(4,15941),(3,15944),(34,15945),(10,15963),(7,15970),(5,15972),(21,15977),(10,15987),(9,15992),(6,15993),(9,15997),(0,16006)]
private def c2030g20 := absTableU 4 31487 c2030g20Quotes
private theorem c2030g20OK : p271.wheel.CapTable c2030g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31487 c2030g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g21Quotes : List (ℕ×ℕ) := [(11,16010),(1,16019),(11,16020),(5,16029),(49,16033),(16,16050),(6,16056),(13,16058),(3,16064),(2,16067),(2,16070),(0,16071),(27,16072),(20,16083),(39,16098),(0,16117)]
private def c2030g21 := absTableU 4 31671 c2030g21Quotes
private theorem c2030g21OK : p271.wheel.CapTable c2030g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31671 c2030g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g22Quotes : List (ℕ×ℕ) := [(1,16118),(18,16119),(1,16126),(0,16127),(26,16128),(37,16143),(16,16157),(14,16165),(3,16171),(11,16173),(20,16180),(22,16187),(32,16195),(16,16210),(10,16215),(0,16219)]
private def c2030g22 := absTableU 4 31892 c2030g22Quotes
private theorem c2030g22OK : p271.wheel.CapTable c2030g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 31892 c2030g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g23Quotes : List (ℕ×ℕ) := [(9,16231),(29,16236),(8,16249),(3,16254),(45,16257),(19,16276),(37,16288),(1,16303),(58,16305),(5,16333),(45,16338),(18,16359),(32,16368),(8,16383),(67,16391),(0,16419)]
private def c2030g23 := absTableU 4 32154 c2030g23Quotes
private theorem c2030g23OK : p271.wheel.CapTable c2030g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32154 c2030g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2030g24Quotes : List (ℕ×ℕ) := [(21,16423),(9,16435),(61,16439),(45,16467),(42,16490),(65,16516),(107,16540),(0,16580)]
private def c2030g24 := absTableU 4 32560 c2030g24Quotes
private theorem c2030g24OK : p271.wheel.CapTable c2030g24 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 32560 c2030g24Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2030 := ((((c2030g0 ++ (c2030g1 ++ c2030g2)) ++ (c2030g3 ++ (c2030g4 ++ c2030g5))) ++ ((c2030g6 ++ (c2030g7 ++ c2030g8)) ++ (c2030g9 ++ (c2030g10 ++ c2030g11)))) ++ (((c2030g12 ++ (c2030g13 ++ c2030g14)) ++ (c2030g15 ++ (c2030g16 ++ c2030g17))) ++ ((c2030g18 ++ (c2030g19 ++ c2030g20)) ++ ((c2030g21 ++ c2030g22) ++ (c2030g23 ++ c2030g24)))))
theorem paid2030 : PrimeHeightJob row job step2030 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2030g0OK (PhysicalCap.append c2030g1OK c2030g2OK)) (PhysicalCap.append c2030g3OK (PhysicalCap.append c2030g4OK c2030g5OK))) (PhysicalCap.append (PhysicalCap.append c2030g6OK (PhysicalCap.append c2030g7OK c2030g8OK)) (PhysicalCap.append c2030g9OK (PhysicalCap.append c2030g10OK c2030g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2030g12OK (PhysicalCap.append c2030g13OK c2030g14OK)) (PhysicalCap.append c2030g15OK (PhysicalCap.append c2030g16OK c2030g17OK))) (PhysicalCap.append (PhysicalCap.append c2030g18OK (PhysicalCap.append c2030g19OK c2030g20OK)) (PhysicalCap.append (PhysicalCap.append c2030g21OK c2030g22OK) (PhysicalCap.append c2030g23OK c2030g24OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2030 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2030
end ClosedCusp.SmallWheel216
