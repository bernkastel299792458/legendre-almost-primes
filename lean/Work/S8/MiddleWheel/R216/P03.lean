import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U16To293
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step1968 := priorityStep (10479153333333333333333347/12480000000000000000000000) (50338817333333333333333399/59904000000000000000000000) 1394718215227000000 250331000000 772691116000000
private def c1968g0 := [(1120352,126052),(1126240,126952),(1136256,127648),(1143392,128756),(1154304,129567),(1162464,130838),(1173792,131757),(1182496,133049),(1194272,133999),(1203648,135354),(1215744,136414),(1230400,137765),(1241280,139351),(1255200,140648),(1271424,142189),(1275040,142737)]
private theorem c1968g0OK : p271.wheel.CapTable c1968g0 :=
  recover c1968g0 [(1120352,122755),(1126240,123637),(1136256,124303),(1143392,125390),(1154304,126169),(1162464,127415),(1173792,128300),(1182496,129567),(1194272,130483),(1203648,131811),(1215744,132835),(1230400,134144),(1241280,135697),(1255200,136955),(1271424,138450),(1275040,138985)] [(121,499),(195,499),(51,500),(189,500),(58,501),(198,501),(113,502),(210,502),(147,503),(222,503),(178,504),(112,505),(219,505),(181,506),(130,507),(179,507)] (by decide +kernel) (by decide +kernel)
def box1968 := c1968g0
theorem paid1968 : PrimeHeightJob row job step1968 :=
  RowWheel.cap_paid (domain:=p271.wheel) c1968g0OK row admiss degree 217 rfl .leaf job step1968 rfl (by decide +kernel) (by decide +kernel)
def step1970 := priorityStep (50338817333333333333333399/59904000000000000000000000) (125944246666666666666666831/149760000000000000000000000) 1393905117354000000 249751000000 772094525000000
private def c1970g0 := [(1039872,117700),(1049216,118364),(1056544,119494),(1067104,120357),(1075424,121601),(1086720,122558),(1100256,123812),(1110432,125369),(1123232,126507),(1138272,127987),(1154976,129683),(1171552,131395),(1184992,133365)]
private theorem c1970g0OK : p271.wheel.CapTable c1970g0 :=
  recover c1970g0 [(1039872,114636),(1049216,115274),(1056544,116383),(1067104,117215),(1075424,118433),(1086720,119359),(1100256,120571),(1110432,122099),(1123232,123201),(1138272,124635),(1154976,126283),(1171552,127948),(1184992,129875)] [(190,494),(77,495),(193,495),(119,496),(209,496),(163,497),(53,498),(210,498),(167,499),(124,500),(100,501),(502,624),(503,624)] (by decide +kernel) (by decide +kernel)
def box1970 := c1970g0
theorem paid1970 : PrimeHeightJob row job step1970 :=
  RowWheel.cap_paid (domain:=p271.wheel) c1970g0OK row admiss degree 217 rfl .leaf job step1970 rfl (by decide +kernel) (by decide +kernel)
def step1972 := priorityStep (125944246666666666666666831/149760000000000000000000000) (84027633333333333333333443/99840000000000000000000000) 1392101454127000000 249173000000 771498855000000
private def c1972g0 := [(970688,109979),(978208,111140),(987808,111929),(1000032,113058),(1009440,114493),(1020992,115553),(1034528,116880),(1049280,118376),(1065600,120102),(1081920,121774),(1096992,123711),(1101312,123990)]
private theorem c1972g0OK : p271.wheel.CapTable c1972g0 :=
  recover c1972g0 [(970688,107118),(978208,108257),(987808,109019),(1000032,110112),(1009440,111520),(1020992,112546),(1034528,113834),(1049280,115285),(1065600,116965),(1081920,118590),(1096992,120480),(1101312,120747)] [(109,490),(199,490),(141,491),(492,624),(201,492),(162,493),(122,494),(80,495),(74,496),(11,497),(498,624),(112,498)] (by decide +kernel) (by decide +kernel)
def box1972 := c1972g0
theorem paid1972 : PrimeHeightJob row job step1972 :=
  RowWheel.cap_paid (domain:=p271.wheel) c1972g0OK row admiss degree 217 rfl .leaf job step1972 rfl (by decide +kernel) (by decide +kernel)
def step1974 := priorityStep (84027633333333333333333443/99840000000000000000000000) (4851486666666666666666673/5760000000000000000000000) 1363449980574000000 248597000000 770904103000000
private def c1974g0 := [(894944,101300),(896000,101366)]
private theorem c1974g0OK : p271.wheel.CapTable c1974g0 :=
  recover97 c1974g0 [(894944,99191),(896000,99255)] [(485,624),(45,485)] (by decide +kernel) (by decide +kernel)
private def c1974g1Quotes : List (ℕ×ℕ) := [(67,101528),(18,101643),(57,101669),(7,101764),(58,101770),(18,101891),(42,101906),(26,101999),(12,102033),(29,102062),(7,102111),(60,102131),(2,102213),(8,102223),(62,102238),(0,102339)]
private def c1974g1 := absTableU 16 56063 c1974g1Quotes
private theorem c1974g1OK : p271.wheel.CapTable c1974g1 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56063 c1974g1Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g2Quotes : List (ℕ×ℕ) := [(4,102385),(7,102392),(45,102402),(16,102468),(21,102495),(19,102529),(19,102567),(67,102607),(4,102709),(13,102721),(8,102751),(1,102769),(0,102775)]
private def c1974g2 := absTableU 16 56569 c1974g2Quotes
private theorem c1974g2OK : p271.wheel.CapTable c1974g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56569 c1974g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g3 := [(909952,102849),(910272,102906),(910624,102965)]
private theorem c1974g3OK : p271.wheel.CapTable c1974g3 :=
  recover97 c1974g3 [(909952,100709),(910272,100765),(910624,100823)] [(35,486),(61,486),(86,486)] (by decide +kernel) (by decide +kernel)
private def c1974g4Quotes : List (ℕ×ℕ) := [(23,103050),(43,103081),(26,103140),(12,103186),(10,103219),(6,103239),(39,103260),(17,103330),(32,103368),(7,103414),(19,103436),(4,103463),(24,103471),(0,103507),(34,103510),(0,103582)]
private def c1974g4 := absTableU 16 56957 c1974g4Quotes
private theorem c1974g4OK : p271.wheel.CapTable c1974g4 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56957 c1974g4Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g5Quotes : List (ℕ×ℕ) := [(14,103597),(15,103613),(19,103649),(2,103670),(11,103676),(5,103709),(34,103713),(18,103771),(15,103804),(2,103833),(4,103844),(19,103848),(15,103881),(8,103902),(3,103911),(0,103924)]
private def c1974g5 := absTableU 16 57271 c1974g5Quotes
private theorem c1974g5OK : p271.wheel.CapTable c1974g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57271 c1974g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g6Quotes : List (ℕ×ℕ) := [(18,103932),(9,103955),(5,103974),(22,103985),(12,104001),(9,104011),(5,104034),(44,104051),(5,104129),(0,104141),(1,104142),(13,104146),(10,104171),(11,104195),(26,104213),(0,104239)]
private def c1974g6 := absTableU 16 57472 c1974g6Quotes
private theorem c1974g6OK : p271.wheel.CapTable c1974g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57472 c1974g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g7Quotes : List (ℕ×ℕ) := [(6,104254),(16,104273),(0,104317)]
private def c1974g7 := absTableU 16 57687 c1974g7Quotes
private theorem c1974g7OK : p271.wheel.CapTable c1974g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57687 c1974g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g8 := [(923776,104328),(924432,104416)]
private theorem c1974g8OK : p271.wheel.CapTable c1974g8 :=
  recover97 c1974g8 [(923776,102159),(924432,102245)] [(487,624),(51,487)] (by decide +kernel) (by decide +kernel)
private def c1974g9Quotes : List (ℕ×ℕ) := [(17,104431),(24,104464),(9,104498),(2,104510),(21,104520),(7,104568),(23,104586),(0,104624),(23,104628),(4,104674),(1,104691),(5,104696),(11,104710),(1,104717),(6,104724),(0,104726)]
private def c1974g9 := absTableU 16 57786 c1974g9Quotes
private theorem c1974g9OK : p271.wheel.CapTable c1974g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57786 c1974g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g10Quotes : List (ℕ×ℕ) := [(3,104740),(46,104752),(0,104819),(13,104823),(21,104844),(8,104891),(0,104902),(3,104905),(4,104919),(16,104933),(0,104961),(0,104964),(19,104967),(10,104986),(13,105006),(0,105027)]
private def c1974g10 := absTableU 16 57961 c1974g10Quotes
private theorem c1974g10OK : p271.wheel.CapTable c1974g10 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57961 c1974g10Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g11Quotes : List (ℕ×ℕ) := [(11,105034),(2,105062),(2,105065),(22,105074),(8,105100),(12,105110),(15,105133),(0,105168),(2,105171),(4,105177),(11,105189),(6,105205),(13,105221),(3,105248),(13,105251),(0,105273)]
private def c1974g11 := absTableU 16 58142 c1974g11Quotes
private theorem c1974g11OK : p271.wheel.CapTable c1974g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58142 c1974g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g12Quotes : List (ℕ×ℕ) := [(18,105283),(8,105302),(18,105312),(3,105350),(5,105362),(12,105379),(0,105395),(14,105398),(14,105436),(1,105449),(4,105456),(5,105472),(5,105476),(2,105491),(9,105494),(0,105521)]
private def c1974g12 := absTableU 16 58284 c1974g12Quotes
private theorem c1974g12OK : p271.wheel.CapTable c1974g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58284 c1974g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g13Quotes : List (ℕ×ℕ) := [(10,105552),(4,105570),(1,105587),(7,105594),(5,105603),(6,105616),(4,105631),(0,105637),(22,105640),(32,105672),(0,105730),(0,105732),(10,105736),(1,105756),(13,105761),(0,105768)]
private def c1974g13 := absTableU 16 58439 c1974g13Quotes
private theorem c1974g13OK : p271.wheel.CapTable c1974g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58439 c1974g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g14Quotes : List (ℕ×ℕ) := [(0,105774),(10,105778),(1,105794),(5,105802),(8,105817),(0,105844),(0,105847)]
private def c1974g14 := absTableU 16 58572 c1974g14Quotes
private theorem c1974g14OK : p271.wheel.CapTable c1974g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58572 c1974g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g15 := [(938576,105878),(938816,105926),(939296,106012)]
private theorem c1974g15OK : p271.wheel.CapTable c1974g15 :=
  recover97 c1974g15 [(938576,103677),(938816,103724),(939296,103808)] [(488,624),(31,488),(71,488)] (by decide +kernel) (by decide +kernel)
private def c1974g16Quotes : List (ℕ×ℕ) := [(4,106060),(8,106071),(3,106092),(5,106098),(1,106101),(4,106105),(21,106113),(20,106141),(2,106168),(0,106175),(3,106177),(27,106183),(13,106221),(26,106245),(0,106280),(0,106282)]
private def c1974g16 := absTableU 16 58731 c1974g16Quotes
private theorem c1974g16OK : p271.wheel.CapTable c1974g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58731 c1974g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g17Quotes : List (ℕ×ℕ) := [(13,106310),(8,106337),(0,106351),(14,106354),(28,106379),(4,106415),(3,106425),(4,106430),(10,106437),(25,106459),(6,106496),(1,106509),(3,106512),(23,106524),(1,106560),(0,106566)]
private def c1974g17 := absTableU 16 58897 c1974g17Quotes
private theorem c1974g17OK : p271.wheel.CapTable c1974g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58897 c1974g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g18Quotes : List (ℕ×ℕ) := [(23,106590),(17,106613),(11,106652),(19,106668),(16,106694),(0,106727),(0,106730),(22,106734),(25,106762),(1,106820),(11,106827),(1,106847),(26,106851),(0,106906),(19,106909),(0,106955)]
private def c1974g18 := absTableU 16 59065 c1974g18Quotes
private theorem c1974g18OK : p271.wheel.CapTable c1974g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59065 c1974g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g19Quotes : List (ℕ×ℕ) := [(4,106964),(16,106971),(3,106991),(20,106994),(3,107030),(6,107038),(6,107044),(5,107049),(1,107058),(5,107064),(13,107081),(13,107101),(12,107136),(5,107159),(6,107165),(0,107186)]
private def c1974g19 := absTableU 16 59272 c1974g19Quotes
private theorem c1974g19OK : p271.wheel.CapTable c1974g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59272 c1974g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g20Quotes : List (ℕ×ℕ) := [(35,107190),(9,107224),(2,107244),(4,107255),(9,107262),(9,107283),(0,107300),(9,107304),(2,107320),(2,107331),(19,107336),(5,107354),(0,107372),(11,107375),(19,107391),(0,107424)]
private def c1974g20 := absTableU 16 59406 c1974g20Quotes
private theorem c1974g20OK : p271.wheel.CapTable c1974g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59406 c1974g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g21Quotes : List (ℕ×ℕ) := [(0,107428),(0,107431),(2,107434),(13,107445),(2,107453),(0,107459)]
private def c1974g21 := absTableU 16 59558 c1974g21Quotes
private theorem c1974g21OK : p271.wheel.CapTable c1974g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59558 c1974g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g22 := [(953360,107469)]
private theorem c1974g22OK : p271.wheel.CapTable c1974g22 :=
  recover97 c1974g22 [(953360,105232)] [(489,624)] (by decide +kernel) (by decide +kernel)
private def c1974g23Quotes : List (ℕ×ℕ) := [(29,107545),(5,107579),(8,107593),(11,107615),(2,107639),(12,107651),(12,107677),(0,107696),(25,107700),(1,107735),(5,107741),(14,107754),(2,107785),(10,107793),(12,107813),(0,107845)]
private def c1974g23 := absTableU 16 59628 c1974g23Quotes
private theorem c1974g23OK : p271.wheel.CapTable c1974g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59628 c1974g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g24Quotes : List (ℕ×ℕ) := [(8,107856),(10,107873),(8,107896),(0,107916),(12,107919),(6,107933),(2,107938),(18,107950),(3,107981),(1,107987),(3,107995),(7,108003),(22,108018),(2,108047),(24,108056),(0,108101)]
private def c1974g24 := absTableU 16 59794 c1974g24Quotes
private theorem c1974g24OK : p271.wheel.CapTable c1974g24 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59794 c1974g24Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g25Quotes : List (ℕ×ℕ) := [(41,108107),(9,108169),(7,108181),(0,108193),(10,108197),(7,108210),(17,108230),(2,108247),(15,108257),(12,108283),(2,108300),(7,108308),(3,108319),(24,108330),(12,108370),(0,108386)]
private def c1974g25 := absTableU 16 59938 c1974g25Quotes
private theorem c1974g25OK : p271.wheel.CapTable c1974g25 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 59938 c1974g25Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g26Quotes : List (ℕ×ℕ) := [(19,108392),(17,108438),(6,108461),(37,108472),(16,108537),(14,108567),(4,108579),(1,108589),(16,108596),(12,108623),(38,108650),(0,108712),(0,108714),(20,108715),(40,108754),(0,108817)]
private def c1974g26 := absTableU 16 60123 c1974g26Quotes
private theorem c1974g26OK : p271.wheel.CapTable c1974g26 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 60123 c1974g26Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g27Quotes : List (ℕ×ℕ) := [(4,108865),(10,108879),(0,108903),(4,108905),(45,108914),(33,108973),(1,109047),(0,109055),(30,109057),(6,109098),(12,109111),(0,109128)]
private def c1974g27 := absTableU 16 60403 c1974g27Quotes
private theorem c1974g27OK : p271.wheel.CapTable c1974g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 60403 c1974g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g28 := [(969168,109133),(969312,109149)]
private theorem c1974g28OK : p271.wheel.CapTable c1974g28 :=
  recover97 c1974g28 [(969168,106867),(969312,106883)] [(490,624),(11,490)] (by decide +kernel) (by decide +kernel)
private def c1974g29Quotes : List (ℕ×ℕ) := [(21,109184),(1,109223),(20,109227),(2,109257),(14,109265),(20,109291),(34,109327),(24,109381),(1,109425),(30,109428),(42,109488),(7,109561),(6,109566),(6,109573),(9,109587),(0,109601)]
private def c1974g29 := absTableU 16 60595 c1974g29Quotes
private theorem c1974g29OK : p271.wheel.CapTable c1974g29 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 60595 c1974g29Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g30Quotes : List (ℕ×ℕ) := [(9,109644),(51,109656),(8,109744),(42,109764),(0,109820),(0,109822),(2,109827),(11,109830),(21,109845),(49,109879),(44,109979),(8,110061),(23,110087),(19,110122),(1,110154),(0,110158)]
private def c1974g30 := absTableU 16 60869 c1974g30Quotes
private theorem c1974g30OK : p271.wheel.CapTable c1974g30 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 60869 c1974g30Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g31Quotes : List (ℕ×ℕ) := [(20,110179),(52,110220),(24,110311),(39,110354),(3,110405),(1,110419),(11,110423),(43,110440),(5,110516),(21,110534),(30,110583),(69,110619),(13,110715),(42,110742),(8,110811),(0,110833)]
private def c1974g31 := absTableU 16 61187 c1974g31Quotes
private theorem c1974g31OK : p271.wheel.CapTable c1974g31 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 61187 c1974g31Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g32Quotes : List (ℕ×ℕ) := [(6,110865),(72,110880),(15,111019),(1,111048),(27,111051),(7,111108),(86,111123),(14,111265),(44,111282),(6,111363),(56,111377),(27,111463),(16,111510),(96,111543),(1,111694),(0,111698)]
private def c1974g32 := absTableU 16 61603 c1974g32Quotes
private theorem c1974g32OK : p271.wheel.CapTable c1974g32 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 61603 c1974g32Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g33Quotes : List (ℕ×ℕ) := [(78,111723),(7,111859),(33,111873),(28,111949),(59,112006),(9,112101),(25,112112),(16,112147),(70,112184),(79,112286),(42,112430),(0,112506),(72,112510),(38,112620),(33,112684),(0,112745)]
private def c1974g33 := absTableU 16 62105 c1974g33Quotes
private theorem c1974g33OK : p271.wheel.CapTable c1974g33 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 62105 c1974g33Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1974g34Quotes : List (ℕ×ℕ) := [(92,112936),(31,113069),(58,113133),(0,113235),(108,113239),(167,113408),(43,113699),(100,113774),(42,113938),(196,114029),(82,114356),(215,114505),(0,114882)]
private def c1974g34 := absTableU 16 62824 c1974g34Quotes
private theorem c1974g34OK : p271.wheel.CapTable c1974g34 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 62824 c1974g34Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1974 := (((((c1974g0 ++ c1974g1) ++ (c1974g2 ++ c1974g3)) ++ ((c1974g4 ++ c1974g5) ++ (c1974g6 ++ c1974g7))) ++ (((c1974g8 ++ c1974g9) ++ (c1974g10 ++ c1974g11)) ++ ((c1974g12 ++ c1974g13) ++ (c1974g14 ++ (c1974g15 ++ c1974g16))))) ++ ((((c1974g17 ++ c1974g18) ++ (c1974g19 ++ c1974g20)) ++ ((c1974g21 ++ c1974g22) ++ (c1974g23 ++ (c1974g24 ++ c1974g25)))) ++ (((c1974g26 ++ c1974g27) ++ (c1974g28 ++ c1974g29)) ++ ((c1974g30 ++ c1974g31) ++ (c1974g32 ++ (c1974g33 ++ c1974g34))))))
theorem paid1974 : PrimeHeightJob row job step1974 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1974g0OK c1974g1OK) (PhysicalCap.append c1974g2OK c1974g3OK)) (PhysicalCap.append (PhysicalCap.append c1974g4OK c1974g5OK) (PhysicalCap.append c1974g6OK c1974g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1974g8OK c1974g9OK) (PhysicalCap.append c1974g10OK c1974g11OK)) (PhysicalCap.append (PhysicalCap.append c1974g12OK c1974g13OK) (PhysicalCap.append c1974g14OK (PhysicalCap.append c1974g15OK c1974g16OK))))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1974g17OK c1974g18OK) (PhysicalCap.append c1974g19OK c1974g20OK)) (PhysicalCap.append (PhysicalCap.append c1974g21OK c1974g22OK) (PhysicalCap.append c1974g23OK (PhysicalCap.append c1974g24OK c1974g25OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1974g26OK c1974g27OK) (PhysicalCap.append c1974g28OK c1974g29OK)) (PhysicalCap.append (PhysicalCap.append c1974g30OK c1974g31OK) (PhysicalCap.append c1974g32OK (PhysicalCap.append c1974g33OK c1974g34OK)))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1974 rfl (by decide +kernel) (by decide +kernel)
def step1976 := priorityStep (4851486666666666666666673/5760000000000000000000000) (252471713333333333333333663/299520000000000000000000000) 1361619352797000000 248023000000 770310268000000
private def c1976g0Quotes : List (ℕ×ℕ) := [(50,94631),(65,94732),(65,94824),(14,94943),(51,94969),(59,95063),(20,95158),(0,95186)]
private def c1976g0 := absTableU 16 52004 c1976g0Quotes
private theorem c1976g0OK : p271.wheel.CapTable c1976g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52004 c1976g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g1 := [(838560,95227),(839184,95330),(839840,95442),(840016,95472)]
private theorem c1976g1OK : p271.wheel.CapTable c1976g1 :=
  recover97 c1976g1 [(838560,93252),(839184,93354),(839840,93464),(840016,93494)] [(481,624),(59,481),(99,481),(107,481)] (by decide +kernel) (by decide +kernel)
private def c1976g2Quotes : List (ℕ×ℕ) := [(28,95560),(23,95609),(36,95648),(17,95715),(7,95744),(19,95752),(37,95783),(17,95844),(26,95866),(29,95915),(2,95965),(7,95968),(1,95988),(36,95996),(6,96064),(0,96076)]
private def c1976g2 := absTableU 16 52537 c1976g2Quotes
private theorem c1976g2OK : p271.wheel.CapTable c1976g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52537 c1976g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g3Quotes : List (ℕ×ℕ) := [(18,96100),(12,96135),(12,96153),(21,96176),(11,96213),(30,96235),(6,96288),(3,96292),(9,96298),(3,96322),(27,96332),(8,96378),(0,96397),(1,96400),(39,96406),(0,96465)]
private def c1976g3 := absTableU 16 52860 c1976g3Quotes
private theorem c1976g3OK : p271.wheel.CapTable c1976g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52860 c1976g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g4Quotes : List (ℕ×ℕ) := [(3,96494),(0,96501),(19,96504),(1,96526),(4,96532),(29,96544),(21,96595),(24,96625),(0,96669),(4,96675),(3,96685),(3,96698),(4,96705),(0,96716),(0,96720)]
private def c1976g4 := absTableU 16 53088 c1976g4Quotes
private theorem c1976g4OK : p271.wheel.CapTable c1976g4 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 53088 c1976g4Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g5 := [(852512,96734),(852960,96756),(853232,96806),(853328,96823),(853680,96887),(853712,96892),(853984,96936)]
private theorem c1976g5OK : p271.wheel.CapTable c1976g5 :=
  recover97 c1976g5 [(852512,94727),(852960,94749),(853232,94798),(853328,94815),(853680,94878),(853712,94883),(853984,94927)] [(482,624),(17,482),(50,482),(52,482),(80,482),(82,482),(96,482)] (by decide +kernel) (by decide +kernel)
private def c1976g6Quotes : List (ℕ×ℕ) := [(3,97020),(12,97026),(18,97054),(1,97087),(26,97090),(19,97127),(13,97159),(23,97192),(11,97237),(9,97246),(39,97275),(2,97335),(12,97341),(20,97368),(11,97405),(0,97428)]
private def c1976g6 := absTableU 16 53407 c1976g6Quotes
private theorem c1976g6OK : p271.wheel.CapTable c1976g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 53407 c1976g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g7Quotes : List (ℕ×ℕ) := [(3,97460),(10,97468),(19,97487),(8,97514),(6,97544),(15,97551),(14,97574),(8,97596),(9,97608),(20,97620),(19,97665),(3,97692),(7,97696),(0,97709),(0,97712),(0,97715)]
private def c1976g7 := absTableU 16 53657 c1976g7Quotes
private theorem c1976g7OK : p271.wheel.CapTable c1976g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 53657 c1976g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g8Quotes : List (ℕ×ℕ) := [(7,97739),(12,97751),(31,97773),(2,97824),(6,97829),(6,97840),(20,97861),(11,97899),(11,97916),(9,97929),(5,97955),(6,97969),(9,97988),(14,98002),(1,98037),(0,98043)]
private def c1976g8 := absTableU 16 53829 c1976g8Quotes
private theorem c1976g8OK : p271.wheel.CapTable c1976g8 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 53829 c1976g8Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g9Quotes : List (ℕ×ℕ) := [(10,98052),(1,98064),(8,98070),(10,98085),(5,98105),(6,98111),(15,98126),(5,98143),(0,98155)]
private def c1976g9 := absTableU 16 54000 c1976g9Quotes
private theorem c1976g9OK : p271.wheel.CapTable c1976g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54000 c1976g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g10 := [(866400,98182),(866544,98207),(866656,98229),(867152,98318),(867280,98342),(867504,98378),(867696,98411)]
private theorem c1976g10OK : p271.wheel.CapTable c1976g10 :=
  recover97 c1976g10 [(866400,96148),(866544,96172),(866656,96193),(867152,96279),(867280,96301),(867504,96337),(867696,96369)] [(483,624),(18,483),(29,483),(72,483),(81,483),(93,483),(102,483)] (by decide +kernel) (by decide +kernel)
private def c1976g11Quotes : List (ℕ×ℕ) := [(3,98452),(14,98462),(23,98495),(7,98512),(14,98533),(13,98557),(11,98590),(2,98612),(23,98618),(12,98655),(24,98680),(12,98726),(4,98747),(2,98760),(14,98767),(0,98795)]
private def c1976g11 := absTableU 16 54251 c1976g11Quotes
private theorem c1976g11OK : p271.wheel.CapTable c1976g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54251 c1976g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g12Quotes : List (ℕ×ℕ) := [(19,98806),(11,98832),(9,98846),(18,98860),(3,98903),(25,98918),(0,98951),(10,98955),(17,98978),(11,99013),(7,99039),(9,99049),(13,99066),(13,99088),(0,99115),(0,99120)]
private def c1976g12 := absTableU 16 54451 c1976g12Quotes
private theorem c1976g12OK : p271.wheel.CapTable c1976g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54451 c1976g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g13Quotes : List (ℕ×ℕ) := [(26,99143),(0,99170),(4,99174),(7,99188),(1,99200),(9,99204),(2,99219),(18,99227),(6,99252),(19,99267),(11,99302),(3,99321),(4,99335),(0,99344),(17,99347),(0,99377)]
private def c1976g13 := absTableU 16 54646 c1976g13Quotes
private theorem c1976g13OK : p271.wheel.CapTable c1976g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54646 c1976g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g14Quotes : List (ℕ×ℕ) := [(14,99413),(23,99428),(1,99470),(5,99475),(12,99489),(0,99508),(2,99512),(10,99517),(2,99541),(9,99547),(8,99569),(10,99575),(0,99589),(2,99591),(9,99602),(0,99619)]
private def c1976g14 := absTableU 16 54806 c1976g14Quotes
private theorem c1976g14OK : p271.wheel.CapTable c1976g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54806 c1976g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g15Quotes : List (ℕ×ℕ) := [(3,99630),(28,99634),(0,99664),(0,99667)]
private def c1976g15 := absTableU 16 54934 c1976g15Quotes
private theorem c1976g15OK : p271.wheel.CapTable c1976g15 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54934 c1976g15Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g16 := [(880512,99687),(880560,99697),(880768,99735),(880912,99765),(881040,99784),(881216,99815),(881408,99846),(881472,99859),(881632,99887),(881840,99919),(881968,99944),(882000,99948)]
private theorem c1976g16OK : p271.wheel.CapTable c1976g16 :=
  recover97 c1976g16 [(880512,97613),(880560,97623),(880768,97661),(880912,97690),(881040,97709),(881216,97739),(881408,97770),(881472,97782),(881632,97810),(881840,97841),(881968,97865),(882000,97869)] [(4,484),(14,484),(39,484),(51,484),(60,484),(74,484),(86,484),(89,484),(98,484),(106,484),(111,484),(112,484)] (by decide +kernel) (by decide +kernel)
private def c1976g17Quotes : List (ℕ×ℕ) := [(6,99957),(1,99965),(5,99971),(11,99986),(7,100003),(26,100015),(6,100051),(21,100065),(8,100088),(0,100100),(13,100102),(14,100132),(22,100167),(13,100199),(10,100223),(0,100245)]
private def c1976g17 := absTableU 16 55127 c1976g17Quotes
private theorem c1976g17OK : p271.wheel.CapTable c1976g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 55127 c1976g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g18Quotes : List (ℕ×ℕ) := [(1,100290),(11,100297),(14,100334),(3,100367),(15,100379),(1,100408),(14,100415),(19,100439),(9,100474),(1,100492),(0,100497),(7,100500),(33,100513),(5,100549),(9,100560),(0,100578)]
private def c1976g18 := absTableU 16 55344 c1976g18Quotes
private theorem c1976g18OK : p271.wheel.CapTable c1976g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 55344 c1976g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g19Quotes : List (ℕ×ℕ) := [(16,100588),(3,100612),(18,100620),(12,100647),(23,100662),(19,100705),(11,100749),(11,100764),(5,100786),(27,100800),(1,100845),(8,100853),(21,100873),(4,100894),(12,100908),(0,100933)]
private def c1976g19 := absTableU 16 55507 c1976g19Quotes
private theorem c1976g19OK : p271.wheel.CapTable c1976g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 55507 c1976g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g20Quotes : List (ℕ×ℕ) := [(15,100959),(7,100984),(3,100992),(25,101006),(12,101035),(26,101070),(10,101107),(27,101127),(12,101172),(14,101190),(12,101200),(21,101236),(6,101273),(5,101289),(0,101298)]
private def c1976g20 := absTableU 16 55724 c1976g20Quotes
private theorem c1976g20OK : p271.wheel.CapTable c1976g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 55724 c1976g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g21 := [(895328,101301),(896144,101393),(896352,101429)]
private theorem c1976g21OK : p271.wheel.CapTable c1976g21 :=
  recover97 c1976g21 [(895328,99191),(896144,99282),(896352,99318)] [(485,624),(54,485),(70,485)] (by decide +kernel) (by decide +kernel)
private def c1976g22Quotes : List (ℕ×ℕ) := [(0,101464),(7,101467),(5,101490),(0,101495),(0,101502),(5,101505),(51,101515),(27,101606),(9,101651),(12,101666),(24,101697),(32,101724),(8,101781),(11,101805),(25,101823),(0,101870)]
private def c1976g22 := absTableU 16 56036 c1976g22Quotes
private theorem c1976g22OK : p271.wheel.CapTable c1976g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56036 c1976g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g23Quotes : List (ℕ×ℕ) := [(15,101918),(6,101952),(20,101965),(51,102006),(0,102084),(16,102087),(42,102123),(13,102189),(12,102209),(17,102227),(5,102259),(26,102270),(1,102315),(41,102322),(5,102396),(0,102404)]
private def c1976g23 := absTableU 16 56298 c1976g23Quotes
private theorem c1976g23OK : p271.wheel.CapTable c1976g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56298 c1976g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g24Quotes : List (ℕ×ℕ) := [(19,102444),(11,102479),(22,102495),(18,102534),(22,102567),(4,102615),(76,102626),(12,102744),(0,102775)]
private def c1976g24 := absTableU 16 56613 c1976g24Quotes
private theorem c1976g24OK : p271.wheel.CapTable c1976g24 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56613 c1976g24Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g25 := [(909632,102797),(910016,102860),(910288,102909)]
private theorem c1976g25OK : p271.wheel.CapTable c1976g25 :=
  recover97 c1976g25 [(909632,100657),(910016,100720),(910288,100768)] [(486,624),(44,486),(63,486)] (by decide +kernel) (by decide +kernel)
private def c1976g26Quotes : List (ℕ×ℕ) := [(50,103016),(9,103090),(11,103099),(49,103126),(65,103204),(18,103337),(30,103378),(0,103418),(0,103421),(19,103425),(38,103459),(30,103520),(33,103581),(50,103645),(22,103735),(0,103763)]
private def c1976g26 := absTableU 16 56936 c1976g26Quotes
private theorem c1976g26OK : p271.wheel.CapTable c1976g26 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 56936 c1976g26Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g27Quotes : List (ℕ×ℕ) := [(32,103790),(48,103850),(0,103928),(19,103932),(66,103956),(40,104051),(76,104123),(14,104239),(13,104269),(0,104299)]
private def c1976g27 := absTableU 16 57389 c1976g27Quotes
private theorem c1976g27OK : p271.wheel.CapTable c1976g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57389 c1976g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g28 := [(923840,104328),(924496,104424)]
private theorem c1976g28OK : p271.wheel.CapTable c1976g28 :=
  recover97 c1976g28 [(923840,102159),(924496,102252)] [(487,624),(55,487)] (by decide +kernel) (by decide +kernel)
private def c1976g29Quotes : List (ℕ×ℕ) := [(43,104530),(119,104613),(0,104816),(9,104819),(3,104831),(78,104841),(7,104981),(159,105001),(34,105268),(27,105307),(20,105366),(27,105402),(150,105449),(64,105724),(3,105844),(0,105849)]
private def c1976g29 := absTableU 16 57847 c1976g29Quotes
private theorem c1976g29OK : p271.wheel.CapTable c1976g29 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 57847 c1976g29Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1976g30 := [(938608,105883)]
private theorem c1976g30OK : p271.wheel.CapTable c1976g30 :=
  recover97 c1976g30 [(938608,103682)] [(0,488)] (by decide +kernel) (by decide +kernel)
private def c1976g31Quotes : List (ℕ×ℕ) := [(63,106201),(106,106286),(159,106462),(45,106716),(25,106802),(228,106851),(0,107244)]
private def c1976g31 := absTableU 16 58820 c1976g31Quotes
private theorem c1976g31OK : p271.wheel.CapTable c1976g31 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 58820 c1976g31Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1976 := (((((c1976g0 ++ c1976g1) ++ (c1976g2 ++ c1976g3)) ++ ((c1976g4 ++ c1976g5) ++ (c1976g6 ++ c1976g7))) ++ (((c1976g8 ++ c1976g9) ++ (c1976g10 ++ c1976g11)) ++ ((c1976g12 ++ c1976g13) ++ (c1976g14 ++ c1976g15)))) ++ ((((c1976g16 ++ c1976g17) ++ (c1976g18 ++ c1976g19)) ++ ((c1976g20 ++ c1976g21) ++ (c1976g22 ++ c1976g23))) ++ (((c1976g24 ++ c1976g25) ++ (c1976g26 ++ c1976g27)) ++ ((c1976g28 ++ c1976g29) ++ (c1976g30 ++ c1976g31)))))
theorem paid1976 : PrimeHeightJob row job step1976 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g0OK c1976g1OK) (PhysicalCap.append c1976g2OK c1976g3OK)) (PhysicalCap.append (PhysicalCap.append c1976g4OK c1976g5OK) (PhysicalCap.append c1976g6OK c1976g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g8OK c1976g9OK) (PhysicalCap.append c1976g10OK c1976g11OK)) (PhysicalCap.append (PhysicalCap.append c1976g12OK c1976g13OK) (PhysicalCap.append c1976g14OK c1976g15OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g16OK c1976g17OK) (PhysicalCap.append c1976g18OK c1976g19OK)) (PhysicalCap.append (PhysicalCap.append c1976g20OK c1976g21OK) (PhysicalCap.append c1976g22OK c1976g23OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g24OK c1976g25OK) (PhysicalCap.append c1976g26OK c1976g27OK)) (PhysicalCap.append (PhysicalCap.append c1976g28OK c1976g29OK) (PhysicalCap.append c1976g30OK c1976g31OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1976 rfl (by decide +kernel) (by decide +kernel)
def step1978 := priorityStep (252471713333333333333333663/299520000000000000000000000) (2807401333333333333333337/3328000000000000000000000) 1360018116091000000 247450000000 769717347000000
private def c1978g0 := [(774304,88381)]
private theorem c1978g0OK : p271.wheel.CapTable c1978g0 :=
  recover97 c1978g0 [(774304,86537)] [(68,476)] (by decide +kernel) (by decide +kernel)
private def c1978g1Quotes : List (ℕ×ℕ) := [(67,88593),(9,88701),(54,88725),(2,88819),(60,88827),(15,88921),(43,88953),(34,89039),(16,89093),(16,89123),(38,89148),(14,89216),(19,89238),(26,89270),(19,89321),(0,89355)]
private def c1978g1 := absTableU 16 48455 c1978g1Quotes
private theorem c1978g1OK : p271.wheel.CapTable c1978g1 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 48455 c1978g1Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g2Quotes : List (ℕ×ℕ) := [(4,89400),(12,89411),(8,89433),(57,89444),(1,89548),(6,89554),(7,89559),(44,89574),(11,89653),(1,89676),(0,89683)]
private def c1978g2 := absTableU 16 48931 c1978g2Quotes
private theorem c1978g2OK : p271.wheel.CapTable c1978g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 48931 c1978g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g3 := [(786784,89703),(787104,89751),(788160,89929),(788400,89971)]
private theorem c1978g3OK : p271.wheel.CapTable c1978g3 :=
  recover97 c1978g3 [(786784,87830),(787104,87877),(788160,88055),(788400,88095)] [(477,624),(31,477),(103,477),(112,477)] (by decide +kernel) (by decide +kernel)
private def c1978g4Quotes : List (ℕ×ℕ) := [(13,90054),(26,90073),(30,90126),(47,90177),(24,90281),(0,90304),(1,90307),(15,90312),(17,90334),(11,90371),(16,90395),(29,90443),(2,90481),(4,90484),(7,90496),(0,90504)]
private def c1978g4 := absTableU 16 49317 c1978g4Quotes
private theorem c1978g4OK : p271.wheel.CapTable c1978g4 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 49317 c1978g4Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g5Quotes : List (ℕ×ℕ) := [(20,90563),(20,90597),(11,90632),(11,90647),(5,90672),(5,90685),(0,90697),(5,90700),(22,90713),(4,90747),(32,90762),(7,90828),(29,90846),(2,90883),(19,90889),(0,90929)]
private def c1978g5 := absTableU 16 49603 c1978g5Quotes
private theorem c1978g5OK : p271.wheel.CapTable c1978g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 49603 c1978g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g6Quotes : List (ℕ×ℕ) := [(11,90940),(4,90954),(8,90963),(12,90978),(5,91001),(0,91008)]
private def c1978g6 := absTableU 16 49813 c1978g6Quotes
private theorem c1978g6OK : p271.wheel.CapTable c1978g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 49813 c1978g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g7 := [(799344,91016),(799472,91037),(799584,91058),(799728,91084),(799872,91112),(800304,91185),(800704,91250),(800912,91286),(800928,91298),(800976,91346),(801296,91374),(801520,91390),(801664,91410),(801760,91429),(801888,91451),(802048,91473)]
private theorem c1978g7OK : p271.wheel.CapTable c1978g7 :=
  recover97 c1978g7 [(799344,89120),(799472,89140),(799584,89161),(799728,89186),(799872,89213),(800304,89286),(800704,89349),(800912,89385),(800928,89397),(800976,89445),(801296,89472),(801520,89488),(801664,89507),(801760,89526),(801888,89548),(802048,89571)] [(478,624),(15,478),(28,478),(47,478),(54,478),(86,478),(104,478),(112,478),(112,478),(112,478),(113,478),(116,478),(119,478),(122,478),(125,478),(128,478)] (by decide +kernel) (by decide +kernel)
private def c1978g8 := [(802304,91508),(802336,91517)]
private theorem c1978g8OK : p271.wheel.CapTable c1978g8 :=
  recover97 c1978g8 [(802304,89607),(802336,89616)] [(133,478),(134,478)] (by decide +kernel) (by decide +kernel)
private def c1978g9Quotes : List (ℕ×ℕ) := [(24,91552),(18,91602),(6,91623),(9,91629),(6,91649),(21,91657),(9,91698),(4,91715),(5,91723),(27,91740),(4,91779),(20,91783),(10,91819),(19,91830),(5,91865),(0,91873)]
private def c1978g9 := absTableU 16 50169 c1978g9Quotes
private theorem c1978g9OK : p271.wheel.CapTable c1978g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50169 c1978g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g10Quotes : List (ℕ×ℕ) := [(8,91899),(10,91910),(0,91927),(9,91930),(4,91961),(4,91968),(2,91978),(30,91981),(16,92016),(6,92033),(0,92051),(1,92052),(1,92057),(6,92063),(38,92077),(0,92136)]
private def c1978g10 := absTableU 16 50383 c1978g10Quotes
private theorem c1978g10OK : p271.wheel.CapTable c1978g10 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50383 c1978g10Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g11Quotes : List (ℕ×ℕ) := [(12,92143),(1,92172),(20,92179),(11,92205),(6,92217),(6,92237),(5,92242),(37,92255),(4,92296),(2,92306),(13,92313),(7,92339),(4,92356),(1,92359),(0,92364)]
private def c1978g11 := absTableU 16 50535 c1978g11Quotes
private theorem c1978g11OK : p271.wheel.CapTable c1978g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50535 c1978g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g12 := [(812048,92397),(812240,92409),(812416,92443),(812608,92485),(812672,92489),(812944,92539),(813168,92575),(813504,92632),(813664,92659)]
private theorem c1978g12OK : p271.wheel.CapTable c1978g12 :=
  recover97 c1978g12 [(812048,90478),(812240,90488),(812416,90522),(812608,90564),(812672,90567),(812944,90615),(813168,90651),(813504,90707),(813664,90734)] [(479,624),(5,479),(29,479),(51,479),(53,479),(74,479),(88,479),(104,479),(110,479)] (by decide +kernel) (by decide +kernel)
private def c1978g13Quotes : List (ℕ×ℕ) := [(14,92716),(1,92741),(11,92747),(15,92771),(10,92792),(12,92811),(8,92833),(18,92850),(14,92880),(23,92912),(9,92957),(9,92966),(0,92983),(9,92987),(22,93001),(0,93026)]
private def c1978g13 := absTableU 16 50872 c1978g13Quotes
private theorem c1978g13OK : p271.wheel.CapTable c1978g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50872 c1978g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g14Quotes : List (ℕ×ℕ) := [(19,93058),(19,93083),(7,93123),(12,93133),(24,93143),(4,93200),(8,93211),(11,93227),(4,93234),(19,93241),(1,93275),(1,93283),(9,93290),(7,93313),(4,93333),(0,93339)]
private def c1978g14 := absTableU 16 51077 c1978g14Quotes
private theorem c1978g14OK : p271.wheel.CapTable c1978g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 51077 c1978g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g15Quotes : List (ℕ×ℕ) := [(18,93348),(4,93376),(2,93380),(29,93387),(3,93441),(13,93457),(21,93484),(29,93519),(1,93571),(6,93578),(4,93593),(18,93598),(12,93633),(9,93653),(4,93664),(0,93675)]
private def c1978g15 := absTableU 16 51250 c1978g15Quotes
private theorem c1978g15OK : p271.wheel.CapTable c1978g15 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 51250 c1978g15Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g16Quotes : List (ℕ×ℕ) := [(6,93698),(22,93721),(0,93749),(19,93751),(23,93784),(0,93814)]
private def c1978g16 := absTableU 16 51450 c1978g16Quotes
private theorem c1978g16OK : p271.wheel.CapTable c1978g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 51450 c1978g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g17 := [(825616,93832),(826096,93905),(826352,93952),(826608,93997),(827120,94082),(827184,94093)]
private theorem c1978g17OK : p271.wheel.CapTable c1978g17 :=
  recover97 c1978g17 [(825616,91886),(826096,91957),(826352,92002),(826608,92047),(827120,92132),(827184,92142)] [(480,624),(50,480),(66,480),(84,480),(108,480),(110,480)] (by decide +kernel) (by decide +kernel)
private def c1978g18Quotes : List (ℕ×ℕ) := [(23,94123),(41,94168),(10,94237),(14,94256),(22,94287),(18,94323),(4,94346),(32,94361),(26,94411),(10,94457),(24,94471),(22,94518),(13,94557),(31,94591),(17,94641),(0,94680)]
private def c1978g18 := absTableU 16 51705 c1978g18Quotes
private theorem c1978g18OK : p271.wheel.CapTable c1978g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 51705 c1978g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g19Quotes : List (ℕ×ℕ) := [(6,94714),(1,94726),(29,94736),(21,94788),(19,94819),(6,94837),(10,94855),(53,94868),(15,94967),(2,94987),(5,94993),(21,95006),(0,95043),(69,95046),(0,95166)]
private def c1978g19 := absTableU 16 52047 c1978g19Quotes
private theorem c1978g19OK : p271.wheel.CapTable c1978g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52047 c1978g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g20 := [(838192,95228),(838944,95287),(839392,95366),(839552,95393)]
private theorem c1978g20OK : p271.wheel.CapTable c1978g20 :=
  recover97 c1978g20 [(838192,93252),(838944,93312),(839392,93389),(839552,93416)] [(481,624),(41,481),(75,481),(85,481)] (by decide +kernel) (by decide +kernel)
private def c1978g21Quotes : List (ℕ×ℕ) := [(17,95560),(13,95585),(15,95616),(19,95635),(3,95671),(47,95675),(25,95764),(29,95806),(17,95849),(23,95871),(21,95911),(67,95948),(9,96080),(12,96091),(15,96111),(0,96147)]
private def c1978g21 := absTableU 16 52537 c1978g21Quotes
private theorem c1978g21OK : p271.wheel.CapTable c1978g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52537 c1978g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g22Quotes : List (ℕ×ℕ) := [(32,96187),(15,96252),(31,96276),(1,96323),(17,96328),(45,96360),(18,96448),(70,96471),(15,96589),(16,96615),(0,96640)]
private def c1978g22 := absTableU 16 52911 c1978g22Quotes
private theorem c1978g22OK : p271.wheel.CapTable c1978g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 52911 c1978g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g23 := [(852256,96734),(853168,96795),(853392,96835),(854208,96972)]
private theorem c1978g23OK : p271.wheel.CapTable c1978g23 :=
  recover97 c1978g23 [(852256,94727),(853168,94787),(853392,94827),(854208,94962)] [(482,624),(41,482),(58,482),(105,482)] (by decide +kernel) (by decide +kernel)
private def c1978g24Quotes : List (ℕ×ℕ) := [(20,97045),(63,97086),(18,97192),(19,97223),(98,97257),(22,97438),(3,97481),(25,97483),(41,97528),(43,97596),(85,97675),(35,97805),(42,97875),(19,97941),(48,97991),(0,98077)]
private def c1978g24 := absTableU 16 53421 c1978g24Quotes
private theorem c1978g24OK : p271.wheel.CapTable c1978g24 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 53421 c1978g24Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g25Quotes : List (ℕ×ℕ) := [(0,98151)]
private def c1978g25 := absTableU 16 54067 c1978g25Quotes
private theorem c1978g25OK : p271.wheel.CapTable c1978g25 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54067 c1978g25Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1978g26 := [(865984,98183)]
private theorem c1978g26OK : p271.wheel.CapTable c1978g26 :=
  recover97 c1978g26 [(865984,96148)] [(483,624)] (by decide +kernel) (by decide +kernel)
private def c1978g27Quotes : List (ℕ×ℕ) := [(47,98446),(73,98516),(38,98650),(168,98726),(44,99020),(7,99101),(258,99115),(28,99562),(264,99602),(70,100048),(0,100160)]
private def c1978g27 := absTableU 16 54247 c1978g27Quotes
private theorem c1978g27OK : p271.wheel.CapTable c1978g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 54247 c1978g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1978 := ((((c1978g0 ++ (c1978g1 ++ c1978g2)) ++ ((c1978g3 ++ c1978g4) ++ (c1978g5 ++ c1978g6))) ++ ((c1978g7 ++ (c1978g8 ++ c1978g9)) ++ ((c1978g10 ++ c1978g11) ++ (c1978g12 ++ c1978g13)))) ++ (((c1978g14 ++ (c1978g15 ++ c1978g16)) ++ ((c1978g17 ++ c1978g18) ++ (c1978g19 ++ c1978g20))) ++ ((c1978g21 ++ (c1978g22 ++ c1978g23)) ++ ((c1978g24 ++ c1978g25) ++ (c1978g26 ++ c1978g27)))))
theorem paid1978 : PrimeHeightJob row job step1978 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1978g0OK (PhysicalCap.append c1978g1OK c1978g2OK)) (PhysicalCap.append (PhysicalCap.append c1978g3OK c1978g4OK) (PhysicalCap.append c1978g5OK c1978g6OK))) (PhysicalCap.append (PhysicalCap.append c1978g7OK (PhysicalCap.append c1978g8OK c1978g9OK)) (PhysicalCap.append (PhysicalCap.append c1978g10OK c1978g11OK) (PhysicalCap.append c1978g12OK c1978g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1978g14OK (PhysicalCap.append c1978g15OK c1978g16OK)) (PhysicalCap.append (PhysicalCap.append c1978g17OK c1978g18OK) (PhysicalCap.append c1978g19OK c1978g20OK))) (PhysicalCap.append (PhysicalCap.append c1978g21OK (PhysicalCap.append c1978g22OK c1978g23OK)) (PhysicalCap.append (PhysicalCap.append c1978g24OK c1978g25OK) (PhysicalCap.append c1978g26OK c1978g27OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1978 rfl (by decide +kernel) (by decide +kernel)
def step1980 := priorityStep (2807401333333333333333337/3328000000000000000000000) (252860526666666666666666997/299520000000000000000000000) 1358225054475000000 246880000000 769125338000000
private def c1980g0Quotes : List (ℕ×ℕ) := [(37,82595),(51,82654),(57,82725),(39,82820),(22,82886),(33,82928),(36,82974),(15,83044),(43,83082),(1,83173),(2,83176),(0,83180)]
private def c1980g0 := absTableU 16 44933 c1980g0Quotes
private theorem c1980g0OK : p271.wheel.CapTable c1980g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44933 c1980g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g1 := [(726480,83211),(727824,83451),(728528,83576)]
private theorem c1980g1OK : p271.wheel.CapTable c1980g1 :=
  recover97 c1980g1 [(726480,81475),(727824,81708),(728528,81833)] [(472,624),(105,472),(114,472)] (by decide +kernel) (by decide +kernel)
private def c1980g2Quotes : List (ℕ×ℕ) := [(6,83678),(25,83689),(19,83734),(26,83767),(20,83826),(13,83864),(9,83880),(27,83898),(6,83951),(21,83961),(31,84003),(7,84048),(2,84063),(38,84070),(4,84110),(0,84125)]
private def c1980g2 := absTableU 16 45590 c1980g2Quotes
private theorem c1980g2OK : p271.wheel.CapTable c1980g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 45590 c1980g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g3Quotes : List (ℕ×ℕ) := [(2,84149),(51,84158),(0,84253),(0,84255),(12,84258),(6,84285),(34,84300),(31,84359),(9,84409),(0,84433),(0,84436)]
private def c1980g3 := absTableU 16 45870 c1980g3Quotes
private theorem c1980g3OK : p271.wheel.CapTable c1980g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 45870 c1980g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g4 := [(737952,84447),(738768,84586),(738992,84624),(739376,84691),(740048,84809),(740160,84825),(740336,84851)]
private theorem c1980g4OK : p271.wheel.CapTable c1980g4 :=
  recover97 c1980g4 [(737952,82683),(738768,82822),(738992,82859),(739376,82925),(740048,83041),(740160,83056),(740336,83082)] [(473,624),(76,473),(89,473),(107,473),(114,473),(117,473),(121,473)] (by decide +kernel) (by decide +kernel)
private def c1980g5Quotes : List (ℕ×ℕ) := [(35,84904),(1,84955),(26,84962),(20,84997),(8,85039),(23,85066),(4,85116),(25,85130),(15,85167),(3,85191),(8,85199),(11,85215),(10,85240),(6,85253),(12,85263),(0,85283)]
private def c1980g5 := absTableU 16 46300 c1980g5Quotes
private theorem c1980g5OK : p271.wheel.CapTable c1980g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 46300 c1980g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g6Quotes : List (ℕ×ℕ) := [(11,85298),(6,85318),(36,85325),(4,85379),(21,85389),(14,85430),(17,85450),(3,85481),(36,85497),(9,85557),(7,85580),(2,85596),(5,85604),(6,85612),(5,85620),(0,85631)]
private def c1980g6 := absTableU 16 46529 c1980g6Quotes
private theorem c1980g6OK : p271.wheel.CapTable c1980g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 46529 c1980g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g7Quotes : List (ℕ×ℕ) := [(17,85674),(0,85704)]
private def c1980g7 := absTableU 16 46752 c1980g7Quotes
private theorem c1980g7OK : p271.wheel.CapTable c1980g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 46752 c1980g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g8 := [(749680,85718),(749808,85736),(749888,85753),(750160,85803),(750752,85903),(750848,85917),(750992,85940)]
private theorem c1980g8OK : p271.wheel.CapTable c1980g8 :=
  recover97 c1980g8 [(749680,83927),(749808,83945),(749888,83962),(750160,84013),(750752,84111),(750848,84125),(750992,84148)] [(474,624),(13,474),(23,474),(51,474),(91,474),(95,474),(102,474)] (by decide +kernel) (by decide +kernel)
private def c1980g9Quotes : List (ℕ×ℕ) := [(5,86032),(0,86050)]
private def c1980g9 := absTableU 16 46959 c1980g9Quotes
private theorem c1980g9OK : p271.wheel.CapTable c1980g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 46959 c1980g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g10 := [(752032,86113)]
private theorem c1980g10OK : p271.wheel.CapTable c1980g10 :=
  recover97 c1980g10 [(752032,84318)] [(120,474)] (by decide +kernel) (by decide +kernel)
private def c1980g11Quotes : List (ℕ×ℕ) := [(0,86143),(19,86147),(10,86163),(16,86184),(8,86205),(1,86229),(11,86236),(8,86241),(10,86256),(5,86275),(1,86289),(13,86298),(13,86316),(17,86342),(0,86373),(0,86376)]
private def c1980g11 := absTableU 16 47018 c1980g11Quotes
private theorem c1980g11OK : p271.wheel.CapTable c1980g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47018 c1980g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g12Quotes : List (ℕ×ℕ) := [(12,86380),(22,86406),(2,86456),(14,86465),(8,86489),(1,86509),(17,86510),(0,86531),(9,86535),(7,86544),(12,86559),(5,86575),(13,86589),(1,86613),(3,86617),(0,86623)]
private def c1980g12 := absTableU 16 47167 c1980g12Quotes
private theorem c1980g12OK : p271.wheel.CapTable c1980g12 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47167 c1980g12Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g13Quotes : List (ℕ×ℕ) := [(2,86628),(4,86633),(25,86644),(0,86694),(4,86697),(0,86712),(28,86715),(0,86770),(4,86773),(12,86779),(1,86806),(5,86811),(5,86826),(0,86834),(2,86837),(0,86847)]
private def c1980g13 := absTableU 16 47312 c1980g13Quotes
private theorem c1980g13OK : p271.wheel.CapTable c1980g13 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47312 c1980g13Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g14Quotes : List (ℕ×ℕ) := [(2,86867),(4,86877),(8,86891),(0,86917),(9,86920),(0,86932),(17,86936),(3,86943),(15,86951),(0,86977)]
private def c1980g14 := absTableU 16 47439 c1980g14Quotes
private theorem c1980g14OK : p271.wheel.CapTable c1980g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47439 c1980g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g15 := [(761664,86987),(761776,87000),(761968,87036),(762000,87043),(762080,87057),(762240,87086),(762288,87094),(762480,87126),(762624,87153),(762864,87192),(763120,87235),(763200,87246),(763472,87343),(763824,87354),(763888,87364),(764192,87408)]
private theorem c1980g15OK : p271.wheel.CapTable c1980g15 :=
  recover97 c1980g15 [(761664,85168),(761776,85180),(761968,85216),(762000,85223),(762080,85236),(762240,85265),(762288,85273),(762480,85305),(762624,85332),(762864,85371),(763120,85414),(763200,85424),(763472,85520),(763824,85531),(763888,85541),(764192,85586)] [(475,624),(7,475),(32,475),(37,475),(48,475),(57,475),(60,475),(75,475),(85,475),(97,475),(107,475),(110,475),(113,475),(115,475),(117,475),(124,475)] (by decide +kernel) (by decide +kernel)
private def c1980g16 := [(764480,87455)]
private theorem c1980g16OK : p271.wheel.CapTable c1980g16 :=
  recover97 c1980g16 [(764480,85633)] [(130,475)] (by decide +kernel) (by decide +kernel)
private def c1980g17Quotes : List (ℕ×ℕ) := [(3,87504),(12,87512),(6,87527),(10,87540),(8,87568),(12,87586),(3,87612),(7,87623),(10,87639),(15,87652),(3,87669),(5,87677),(10,87689),(10,87709),(2,87728),(0,87735)]
private def c1980g17 := absTableU 16 47806 c1980g17Quotes
private theorem c1980g17OK : p271.wheel.CapTable c1980g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47806 c1980g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g18Quotes : List (ℕ×ℕ) := [(14,87763),(1,87786),(1,87792),(5,87799),(15,87817),(10,87849),(26,87878),(14,87914),(23,87939),(5,87965),(31,87970),(2,88017),(14,88027),(20,88052),(25,88084),(0,88118)]
private def c1980g18 := absTableU 16 47961 c1980g18Quotes
private theorem c1980g18OK : p271.wheel.CapTable c1980g18 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47961 c1980g18Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g19Quotes : List (ℕ×ℕ) := [(2,88122),(1,88130),(44,88137),(9,88212),(0,88227)]
private def c1980g19 := absTableU 16 48183 c1980g19Quotes
private theorem c1980g19OK : p271.wheel.CapTable c1980g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 48183 c1980g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g20 := [(773568,88257),(774240,88368),(774480,88412),(775104,88515),(775120,88519),(775552,88613),(775712,88622)]
private theorem c1980g20OK : p271.wheel.CapTable c1980g20 :=
  recover97 c1980g20 [(773568,86414),(774240,86525),(774480,86567),(775104,86670),(775120,86674),(775552,86766),(775712,86774)] [(476,624),(63,476),(81,476),(110,476),(110,476),(113,476),(114,476)] (by decide +kernel) (by decide +kernel)
private def c1980g21Quotes : List (ℕ×ℕ) := [(2,88681),(16,88685),(14,88730),(16,88759),(45,88791),(14,88859),(21,88881),(17,88914),(12,88953),(29,88981),(27,89036),(28,89075),(15,89130),(10,89152),(4,89166),(0,89183)]
private def c1980g21 := absTableU 16 48515 c1980g21Quotes
private theorem c1980g21OK : p271.wheel.CapTable c1980g21 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 48515 c1980g21Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g22Quotes : List (ℕ×ℕ) := [(1,89213),(33,89220),(12,89270),(4,89296),(25,89306),(37,89346),(23,89413),(7,89449),(32,89473),(39,89521),(0,89587),(24,89590),(20,89632),(0,89672)]
private def c1980g22 := absTableU 16 48819 c1980g22Quotes
private theorem c1980g22OK : p271.wheel.CapTable c1980g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 48819 c1980g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g23 := [(786864,89703),(787312,89789),(787568,89833),(787696,89855),(788064,89914)]
private theorem c1980g23OK : p271.wheel.CapTable c1980g23 :=
  recover97 c1980g23 [(786864,87830),(787312,87916),(787568,87959),(787696,87981),(788064,88040)] [(477,624),(51,477),(71,477),(80,477),(99,477)] (by decide +kernel) (by decide +kernel)
private def c1980g24Quotes : List (ℕ×ℕ) := [(25,90151),(33,90197),(11,90264),(22,90287),(33,90311),(15,90368),(8,90402),(49,90427),(40,90501),(62,90584),(4,90689),(21,90700),(3,90731),(35,90738),(37,90816),(0,90873)]
private def c1980g24 := absTableU 16 49369 c1980g24Quotes
private theorem c1980g24OK : p271.wheel.CapTable c1980g24 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 49369 c1980g24Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g25Quotes : List (ℕ×ℕ) := [(34,90923),(0,90987)]
private def c1980g25 := absTableU 16 49807 c1980g25Quotes
private theorem c1980g25OK : p271.wheel.CapTable c1980g25 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 49807 c1980g25Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g26 := [(798464,91018),(799872,91112),(800304,91185),(801248,91374)]
private theorem c1980g26OK : p271.wheel.CapTable c1980g26 :=
  recover97 c1980g26 [(798464,89120),(799872,89213),(800304,89286),(801248,89472)] [(478,624),(54,478),(86,478),(113,478)] (by decide +kernel) (by decide +kernel)
private def c1980g27Quotes : List (ℕ×ℕ) := [(32,91613),(47,91666),(123,91747),(77,91957),(18,92067),(19,92098),(128,92132),(0,92333)]
private def c1980g27 := absTableU 16 50207 c1980g27Quotes
private theorem c1980g27OK : p271.wheel.CapTable c1980g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50207 c1980g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1980g28 := [(812624,92485)]
private theorem c1980g28OK : p271.wheel.CapTable c1980g28 :=
  recover97 c1980g28 [(812624,90564)] [(51,479)] (by decide +kernel) (by decide +kernel)
private def c1980g29Quotes : List (ℕ×ℕ) := [(160,92782),(122,93051),(155,93248),(0,93535)]
private def c1980g29 := absTableU 16 50912 c1980g29Quotes
private theorem c1980g29OK : p271.wheel.CapTable c1980g29 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 50912 c1980g29Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
def box1980 := ((((c1980g0 ++ (c1980g1 ++ c1980g2)) ++ ((c1980g3 ++ c1980g4) ++ (c1980g5 ++ c1980g6))) ++ (((c1980g7 ++ c1980g8) ++ (c1980g9 ++ c1980g10)) ++ ((c1980g11 ++ c1980g12) ++ (c1980g13 ++ c1980g14)))) ++ (((c1980g15 ++ (c1980g16 ++ c1980g17)) ++ ((c1980g18 ++ c1980g19) ++ (c1980g20 ++ c1980g21))) ++ (((c1980g22 ++ c1980g23) ++ (c1980g24 ++ c1980g25)) ++ ((c1980g26 ++ c1980g27) ++ (c1980g28 ++ c1980g29)))))
theorem paid1980 : PrimeHeightJob row job step1980 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1980g0OK (PhysicalCap.append c1980g1OK c1980g2OK)) (PhysicalCap.append (PhysicalCap.append c1980g3OK c1980g4OK) (PhysicalCap.append c1980g5OK c1980g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1980g7OK c1980g8OK) (PhysicalCap.append c1980g9OK c1980g10OK)) (PhysicalCap.append (PhysicalCap.append c1980g11OK c1980g12OK) (PhysicalCap.append c1980g13OK c1980g14OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1980g15OK (PhysicalCap.append c1980g16OK c1980g17OK)) (PhysicalCap.append (PhysicalCap.append c1980g18OK c1980g19OK) (PhysicalCap.append c1980g20OK c1980g21OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1980g22OK c1980g23OK) (PhysicalCap.append c1980g24OK c1980g25OK)) (PhysicalCap.append (PhysicalCap.append c1980g26OK c1980g27OK) (PhysicalCap.append c1980g28OK c1980g29OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1980 rfl (by decide +kernel) (by decide +kernel)
def step1982 := priorityStep (252860526666666666666666997/299520000000000000000000000) (7907966666666666666666677/9360000000000000000000000) 1356556418024000000 246311000000 768534238000000
private def c1982g0Quotes : List (ℕ×ℕ) := [(0,77169)]
private def c1982g0 := absTableU 16 41783 c1982g0Quotes
private theorem c1982g0OK : p271.wheel.CapTable c1982g0 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 41783 c1982g0Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g1 := [(670048,77205),(671136,77301),(671936,77437),(672016,77450),(672928,77601)]
private theorem c1982g1OK : p271.wheel.CapTable c1982g1 :=
  recover97 c1982g1 [(670048,75601),(671136,75694),(671936,75830),(672016,75843),(672928,75992)] [(467,624),(55,467),(104,467),(107,467),(120,467)] (by decide +kernel) (by decide +kernel)
private def c1982g2Quotes : List (ℕ×ℕ) := [(33,77644),(6,77713),(33,77727),(11,77787),(16,77804),(34,77836),(14,77900),(16,77923),(17,77956),(4,77985),(36,77996),(0,78068),(11,78070),(9,78078),(26,78100),(0,78144)]
private def c1982g2 := absTableU 16 42077 c1982g2Quotes
private theorem c1982g2OK : p271.wheel.CapTable c1982g2 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42077 c1982g2Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g3Quotes : List (ℕ×ℕ) := [(0,78210),(10,78213),(10,78236),(37,78257),(0,78336),(10,78339),(0,78362)]
private def c1982g3 := absTableU 16 42400 c1982g3Quotes
private theorem c1982g3OK : p271.wheel.CapTable c1982g3 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42400 c1982g3Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g4 := [(681088,78386),(681536,78388),(681744,78424),(681824,78438),(682112,78490),(682784,78604),(683840,78777),(684016,78800),(684176,78833),(684496,78880)]
private theorem c1982g4OK : p271.wheel.CapTable c1982g4 :=
  recover97 c1982g4 [(681088,76759),(681536,76759),(681744,76795),(681824,76809),(682112,76859),(682784,76973),(683840,77146),(684016,77169),(684176,77202),(684496,77246)] [(468,624),(468,624),(24,468),(33,468),(58,468),(100,468),(119,468),(123,468),(127,468),(133,468)] (by decide +kernel) (by decide +kernel)
private def c1982g5Quotes : List (ℕ×ℕ) := [(12,78919),(8,78938),(11,78960),(16,78971),(32,79004),(3,79066),(5,79070),(12,79086),(5,79118),(22,79131),(12,79163),(21,79188),(0,79209),(10,79212),(16,79235),(0,79272)]
private def c1982g5 := absTableU 16 42797 c1982g5Quotes
private theorem c1982g5OK : p271.wheel.CapTable c1982g5 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 42797 c1982g5Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g6Quotes : List (ℕ×ℕ) := [(0,79291),(13,79295),(2,79318),(23,79327),(3,79360),(10,79367),(8,79375),(1,79394),(8,79398),(18,79414),(0,79445),(11,79448),(1,79479),(5,79486),(3,79496),(0,79502)]
private def c1982g6 := absTableU 16 43006 c1982g6Quotes
private theorem c1982g6OK : p271.wheel.CapTable c1982g6 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43006 c1982g6Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g7Quotes : List (ℕ×ℕ) := [(7,79518),(0,79521)]
private def c1982g7 := absTableU 16 43144 c1982g7Quotes
private theorem c1982g7OK : p271.wheel.CapTable c1982g7 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43144 c1982g7Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g8 := [(691360,79536),(692304,79541),(692608,79601),(692704,79626),(692992,79670),(693088,79686),(693760,79799),(694144,79896),(694464,79918),(694576,79933),(694832,79977),(694992,80004),(695104,80019),(695232,80039),(695424,80069)]
private theorem c1982g8OK : p271.wheel.CapTable c1982g8 :=
  recover97 c1982g8 [(691360,77883),(692304,77884),(692608,77944),(692704,77969),(692992,78012),(693088,78027),(693760,78139),(694144,78235),(694464,78256),(694576,78270),(694832,78314),(694992,78341),(695104,78355),(695232,78375),(695424,78405)] [(469,624),(469,624),(41,469),(51,469),(71,469),(78,469),(110,469),(113,469),(117,469),(119,469),(125,469),(129,469),(131,469),(133,469),(137,469)] (by decide +kernel) (by decide +kernel)
private def c1982g9Quotes : List (ℕ×ℕ) := [(8,80095),(19,80114),(25,80145),(8,80187),(0,80199),(1,80201),(9,80208),(6,80227),(14,80243),(2,80264),(10,80270),(5,80279),(12,80291),(10,80316),(0,80329),(0,80332)]
private def c1982g9 := absTableU 16 43479 c1982g9Quotes
private theorem c1982g9OK : p271.wheel.CapTable c1982g9 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43479 c1982g9Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g10Quotes : List (ℕ×ℕ) := [(18,80357),(15,80389),(14,80410),(1,80433),(4,80441),(2,80451),(13,80458),(6,80482),(1,80494),(9,80501),(21,80521),(0,80555),(3,80558),(2,80568),(6,80580),(0,80595)]
private def c1982g10 := absTableU 16 43633 c1982g10Quotes
private theorem c1982g10OK : p271.wheel.CapTable c1982g10 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43633 c1982g10Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g11Quotes : List (ℕ×ℕ) := [(0,80616),(2,80623),(11,80633),(4,80651),(7,80657),(5,80668),(2,80671),(8,80678),(0,80694)]
private def c1982g11 := absTableU 16 43777 c1982g11Quotes
private theorem c1982g11OK : p271.wheel.CapTable c1982g11 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 43777 c1982g11Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g12 := [(703088,80716),(703344,80728),(703536,80764),(703568,80770),(703760,80805),(704016,80849),(704096,80862),(704544,80936),(704640,80951),(704752,80974),(704848,81000),(704896,81048),(705232,81072),(705616,81112),(705664,81126),(706000,81179)]
private theorem c1982g12OK : p271.wheel.CapTable c1982g12 :=
  recover97 c1982g12 [(703088,79029),(703344,79040),(703536,79076),(703568,79082),(703760,79117),(704016,79160),(704096,79173),(704544,79247),(704640,79262),(704752,79284),(704848,79310),(704896,79358),(705232,79381),(705616,79420),(705664,79434),(706000,79487)] [(470,624),(6,470),(31,470),(36,470),(52,470),(72,470),(78,470),(101,470),(105,470),(109,470),(112,470),(112,470),(113,470),(120,470),(121,470),(129,470)] (by decide +kernel) (by decide +kernel)
private def c1982g13 := [(706080,81193),(706272,81218)]
private theorem c1982g13OK : p271.wheel.CapTable c1982g13 :=
  recover97 c1982g13 [(706080,79501),(706272,79525)] [(131,470),(134,470)] (by decide +kernel) (by decide +kernel)
private def c1982g14Quotes : List (ℕ×ℕ) := [(17,81240),(10,81272),(18,81294),(4,81323),(2,81332),(0,81343),(8,81347),(1,81365),(14,81369),(3,81392),(4,81399),(2,81414),(17,81421),(0,81440),(5,81443),(0,81454)]
private def c1982g14 := absTableU 16 44152 c1982g14Quotes
private theorem c1982g14OK : p271.wheel.CapTable c1982g14 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44152 c1982g14Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g15Quotes : List (ℕ×ℕ) := [(1,81478),(2,81485),(6,81490),(1,81513),(4,81519),(6,81525),(1,81530),(5,81537),(9,81544),(9,81561),(9,81581),(2,81600),(4,81604),(1,81618),(12,81623),(0,81640)]
private def c1982g15 := absTableU 16 44287 c1982g15Quotes
private theorem c1982g15OK : p271.wheel.CapTable c1982g15 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44287 c1982g15Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g16Quotes : List (ℕ×ℕ) := [(11,81650),(3,81675),(0,81684),(18,81687),(1,81711),(12,81717),(0,81733),(9,81735),(2,81756),(23,81765),(0,81796),(0,81801),(7,81805),(15,81818),(1,81852),(0,81855)]
private def c1982g16 := absTableU 16 44379 c1982g16Quotes
private theorem c1982g16OK : p271.wheel.CapTable c1982g16 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44379 c1982g16Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g17Quotes : List (ℕ×ℕ) := [(4,81878),(16,81888),(0,81899)]
private def c1982g17 := absTableU 16 44509 c1982g17Quotes
private theorem c1982g17OK : p271.wheel.CapTable c1982g17 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44509 c1982g17Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g18 := [(714560,81929),(714896,81995),(715152,82041),(715264,82062),(715840,82159),(716016,82189),(716144,82251),(716816,82324),(717024,82355),(717360,82410)]
private theorem c1982g18OK : p271.wheel.CapTable c1982g18 :=
  recover97 c1982g18 [(714560,80223),(714896,80287),(715152,80332),(715264,80352),(715840,80448),(716016,80479),(716144,80540),(716816,80610),(717024,80641),(717360,80695)] [(471,624),(45,471),(62,471),(71,471),(103,471),(110,471),(112,471),(119,471),(124,471),(131,471)] (by decide +kernel) (by decide +kernel)
private def c1982g19Quotes : List (ℕ×ℕ) := [(4,82455),(3,82461),(4,82475),(18,82486),(22,82528),(8,82564),(25,82581),(10,82620),(32,82638),(4,82691),(20,82696),(25,82720),(5,82765),(18,82776),(8,82802),(0,82820)]
private def c1982g19 := absTableU 16 44860 c1982g19Quotes
private theorem c1982g19OK : p271.wheel.CapTable c1982g19 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 44860 c1982g19Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g20Quotes : List (ℕ×ℕ) := [(10,82882),(10,82907),(16,82924),(20,82941),(18,82980),(16,83012),(8,83046),(18,83069),(21,83108),(4,83146),(0,83160)]
private def c1982g20 := absTableU 16 45120 c1982g20Quotes
private theorem c1982g20OK : p271.wheel.CapTable c1982g20 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 45120 c1982g20Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g21 := [(726352,83211),(726688,83257),(726976,83307),(727264,83360),(727520,83402),(727952,83473)]
private theorem c1982g21OK : p271.wheel.CapTable c1982g21 :=
  recover97 c1982g21 [(726352,81475),(726688,81519),(726976,81568),(727264,81619),(727520,81661),(727952,81731)] [(472,624),(29,472),(55,472),(78,472),(92,472),(110,472)] (by decide +kernel) (by decide +kernel)
private def c1982g22Quotes : List (ℕ×ℕ) := [(49,83563),(3,83653),(20,83665),(5,83682),(22,83695),(20,83738),(36,83770),(55,83841),(22,83937),(7,83975),(66,83999),(19,84104),(13,84115),(16,84149),(50,84190),(0,84279)]
private def c1982g22 := absTableU 16 45520 c1982g22Quotes
private theorem c1982g22OK : p271.wheel.CapTable c1982g22 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 45520 c1982g22Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g23Quotes : List (ℕ×ℕ) := [(20,84330),(7,84365),(0,84388)]
private def c1982g23 := absTableU 16 45963 c1982g23Quotes
private theorem c1982g23OK : p271.wheel.CapTable c1982g23 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 45963 c1982g23Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g24 := [(738000,84447),(738304,84504),(739168,84655),(739408,84695)]
private theorem c1982g24OK : p271.wheel.CapTable c1982g24 :=
  recover97 c1982g24 [(738000,82683),(738304,82741),(739168,82889),(739408,82929)] [(473,624),(40,473),(98,473),(108,473)] (by decide +kernel) (by decide +kernel)
private def c1982g25Quotes : List (ℕ×ℕ) := [(45,84887),(53,84959),(25,85055),(50,85110),(87,85196),(36,85337),(61,85392),(0,85513)]
private def c1982g25 := absTableU 16 46291 c1982g25Quotes
private theorem c1982g25OK : p271.wheel.CapTable c1982g25 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 46291 c1982g25Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g26 := [(749184,85717),(750576,85871)]
private theorem c1982g26OK : p271.wheel.CapTable c1982g26 :=
  recover97 c1982g26 [(749184,83927),(750576,84080)] [(474,624),(81,474)] (by decide +kernel) (by decide +kernel)
private def c1982g27Quotes : List (ℕ×ℕ) := [(133,86177),(79,86412),(58,86547),(0,86651)]
private def c1982g27 := absTableU 16 47048 c1982g27Quotes
private theorem c1982g27OK : p271.wheel.CapTable c1982g27 :=
  QuotientTable.certify_fast p271 16 QuotientTable.ShelfU16.book19 QuotientTable.ShelfU16.book271 47048 c1982g27Quotes QuotientTable.ShelfU16.registered19 QuotientTable.ShelfU16.registered271 (by decide +kernel)
private def c1982g28 := [(760704,86985),(763600,87343)]
private theorem c1982g28OK : p271.wheel.CapTable c1982g28 :=
  recover97 c1982g28 [(760704,85168),(763600,85520)] [(475,624),(113,475)] (by decide +kernel) (by decide +kernel)
def box1982 := ((((c1982g0 ++ (c1982g1 ++ c1982g2)) ++ ((c1982g3 ++ c1982g4) ++ (c1982g5 ++ c1982g6))) ++ ((c1982g7 ++ (c1982g8 ++ c1982g9)) ++ ((c1982g10 ++ c1982g11) ++ (c1982g12 ++ c1982g13)))) ++ (((c1982g14 ++ (c1982g15 ++ c1982g16)) ++ ((c1982g17 ++ c1982g18) ++ (c1982g19 ++ c1982g20))) ++ (((c1982g21 ++ c1982g22) ++ (c1982g23 ++ c1982g24)) ++ ((c1982g25 ++ c1982g26) ++ (c1982g27 ++ c1982g28)))))
theorem paid1982 : PrimeHeightJob row job step1982 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1982g0OK (PhysicalCap.append c1982g1OK c1982g2OK)) (PhysicalCap.append (PhysicalCap.append c1982g3OK c1982g4OK) (PhysicalCap.append c1982g5OK c1982g6OK))) (PhysicalCap.append (PhysicalCap.append c1982g7OK (PhysicalCap.append c1982g8OK c1982g9OK)) (PhysicalCap.append (PhysicalCap.append c1982g10OK c1982g11OK) (PhysicalCap.append c1982g12OK c1982g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1982g14OK (PhysicalCap.append c1982g15OK c1982g16OK)) (PhysicalCap.append (PhysicalCap.append c1982g17OK c1982g18OK) (PhysicalCap.append c1982g19OK c1982g20OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1982g21OK c1982g22OK) (PhysicalCap.append c1982g23OK c1982g24OK)) (PhysicalCap.append (PhysicalCap.append c1982g25OK c1982g26OK) (PhysicalCap.append c1982g27OK c1982g28OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1982 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid1982
end ClosedCusp.SmallWheel216
