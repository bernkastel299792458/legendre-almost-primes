import S8.MiddleRows.Wheel1499
import S8.MiddleRows.R207.B00
import S8.MiddleRows.R207.B15
import S8.MiddleRows.R207.B16
import S8.MiddleRows.R207.B17
import S8.MiddleRows.R207.B18
import S8.MiddleRows.R207.B19
import S8.SumWheel293
import SmoothPrices.S8CapAppend
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import Wheel.ShortShelves.U4
import WindowUnion

-- SmoothPrices.MiddleAux.R207.Wheel02
section
section
namespace ClosedCusp.Aux207LightWAt1900t2302Part7
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At207To208Span6 Aux207WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2012
private def C2012p0q : List (ℕ×ℕ) := [(45,17074),(42,17095),(19,17117),(29,17129),(13,17140),(31,17145),(1,17164),(41,17167),(2,17183),(9,17184),(31,17188),(14,17200),(14,17207),(13,17217),(37,17223),(0,17236)]
private def C2012p0 := absTableU 4 33956 C2012p0q
private theorem C2012p0Bound : p1499.wheel.CapTable C2012p0 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33956 C2012p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p1q : List (ℕ×ℕ) := [(12,17238),(5,17245),(25,17248),(17,17261),(7,17269),(27,17273),(3,17284),(11,17287),(15,17293),(13,17302),(9,17303),(6,17311),(28,17314),(7,17329),(14,17332),(0,17337)]
private def C2012p1 := absTableU 4 34317 C2012p1q
private theorem C2012p1Bound : p1499.wheel.CapTable C2012p1 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34317 C2012p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p2q : List (ℕ×ℕ) := [(16,17339),(1,17345),(29,17347),(3,17364),(11,17367),(0,17370),(0,17371),(35,17373),(2,17390),(17,17393),(5,17403),(12,17404),(10,17414),(5,17418),(25,17420),(0,17432)]
private def C2012p2 := absTableU 4 34535 C2012p2q
private theorem C2012p2Bound : p1499.wheel.CapTable C2012p2 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34535 C2012p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p3q : List (ℕ×ℕ) := [(3,17433),(8,17436),(4,17439),(14,17443),(5,17450),(10,17454),(28,17458),(1,17466),(1,17467),(2,17468),(8,17469),(0,17475),(0,17476),(16,17477),(4,17488),(0,17489)]
private def C2012p3 := absTableU 4 34723 C2012p3q
private theorem C2012p3Bound : p1499.wheel.CapTable C2012p3 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34723 C2012p3q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p4q : List (ℕ×ℕ) := [(1,17502),(2,17503),(5,17504),(5,17507),(3,17509),(10,17513),(0,17520),(1,17521),(2,17522),(17,17524),(14,17527),(2,17533),(3,17535),(2,17538),(17,17540),(0,17544)]
private def C2012p4 := absTableU 4 34876 C2012p4q
private theorem C2012p4Bound : p1499.wheel.CapTable C2012p4 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34876 C2012p4q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p5q : List (ℕ×ℕ) := [(22,17548),(9,17561),(10,17564),(1,17566),(4,17568),(5,17569),(7,17572),(12,17576),(16,17578),(2,17589),(5,17591),(3,17593),(19,17598),(8,17610),(5,17616),(0,17619)]
private def C2012p5 := absTableU 4 34987 C2012p5q
private theorem C2012p5Bound : p1499.wheel.CapTable C2012p5 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34987 C2012p5q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p6q : List (ℕ×ℕ) := [(4,17624),(8,17625),(4,17632),(1,17635),(0,17637),(0,17638),(15,17639),(2,17647),(2,17648),(0,17651),(10,17653),(3,17655),(15,17658),(14,17664),(0,17666),(0,17668)]
private def C2012p6 := absTableU 4 35137 C2012p6q
private theorem C2012p6Bound : p1499.wheel.CapTable C2012p6 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35137 C2012p6q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p7q : List (ℕ×ℕ) := [(4,17676),(11,17681),(2,17683),(4,17686),(2,17689),(4,17693),(0,17695),(2,17697),(1,17699),(9,17700),(6,17705),(8,17709),(1,17710),(8,17711),(6,17717),(0,17720)]
private def C2012p7 := absTableU 4 35247 C2012p7q
private theorem C2012p7Bound : p1499.wheel.CapTable C2012p7 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35247 C2012p7q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p8q : List (ℕ×ℕ) := [(12,17723),(2,17725),(4,17728),(5,17729),(0,17734),(5,17735),(0,17737),(0,17738),(6,17740),(2,17745),(8,17746),(7,17749),(8,17751),(0,17755),(1,17756),(0,17758)]
private def C2012p8 := absTableU 4 35340 C2012p8q
private theorem C2012p8Bound : p1499.wheel.CapTable C2012p8 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35340 C2012p8q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p9q : List (ℕ×ℕ) := [(10,17760),(0,17764),(15,17765),(8,17767),(3,17771),(0,17772),(5,17773),(0,17776),(1,17777),(10,17778),(17,17781),(9,17788),(5,17794),(6,17795),(0,17798),(0,17799)]
private def C2012p9 := absTableU 4 35418 C2012p9q
private theorem C2012p9Bound : p1499.wheel.CapTable C2012p9 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35418 C2012p9q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p10q : List (ℕ×ℕ) := [(5,17802),(5,17803),(14,17807),(0,17814),(18,17815),(0,17822),(0,17823),(2,17824),(4,17828),(13,17829),(6,17835),(4,17840),(8,17842),(2,17846),(12,17850),(0,17851)]
private def C2012p10 := absTableU 4 35527 C2012p10q
private theorem C2012p10Bound : p1499.wheel.CapTable C2012p10 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35527 C2012p10q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p11q : List (ℕ×ℕ) := [(10,17855),(6,17859),(4,17863),(2,17867),(0,17868),(11,17869),(13,17873),(9,17878),(11,17881),(6,17885),(1,17887),(3,17888),(1,17891),(14,17892),(9,17899),(0,17905)]
private def C2012p11 := absTableU 4 35640 C2012p11q
private theorem C2012p11Bound : p1499.wheel.CapTable C2012p11 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35640 C2012p11q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p12q : List (ℕ×ℕ) := [(2,17906),(6,17909),(1,17914),(8,17915),(9,17918),(19,17922),(14,17929),(1,17937),(1,17938),(1,17940),(2,17941),(1,17942),(2,17944),(7,17946),(2,17950),(0,17953)]
private def C2012p12 := absTableU 4 35760 C2012p12q
private theorem C2012p12Bound : p1499.wheel.CapTable C2012p12 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35760 C2012p12q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p13q : List (ℕ×ℕ) := [(0,17954),(5,17955),(11,17958),(12,17966),(0,17971),(1,17972),(27,17973),(0,17987),(8,17988),(7,17990),(1,17994),(4,17996),(14,17998),(20,18004),(6,18017),(0,18020)]
private def C2012p13 := absTableU 4 35858 C2012p13q
private theorem C2012p13Bound : p1499.wheel.CapTable C2012p13 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35858 C2012p13q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p14q : List (ℕ×ℕ) := [(0,18023),(1,18025),(6,18026),(4,18029),(8,18033),(0,18038),(1,18040),(14,18041),(19,18049),(6,18053),(5,18056),(2,18059),(18,18060),(2,18070),(5,18072),(0,18076)]
private def C2012p14 := absTableU 4 35991 C2012p14q
private theorem C2012p14Bound : p1499.wheel.CapTable C2012p14 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35991 C2012p14q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p15q : List (ℕ×ℕ) := [(23,18078),(0,18084),(3,18085),(2,18087),(2,18089),(13,18090),(1,18097),(5,18098),(8,18099),(13,18102),(5,18110),(0,18112),(2,18113),(9,18116),(4,18122),(0,18124)]
private def C2012p15 := absTableU 4 36100 C2012p15q
private theorem C2012p15Bound : p1499.wheel.CapTable C2012p15 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36100 C2012p15q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p16q : List (ℕ×ℕ) := [(6,18129),(0,18132),(11,18133),(14,18137),(29,18143),(4,18151),(1,18155),(7,18157),(4,18158),(17,18164),(24,18173),(4,18185),(0,18189),(0,18191),(20,18192),(0,18196)]
private def C2012p16 := absTableU 4 36220 C2012p16q
private theorem C2012p16Bound : p1499.wheel.CapTable C2012p16 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36220 C2012p16q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p17q : List (ℕ×ℕ) := [(5,18206),(1,18209),(23,18210),(5,18220),(1,18223),(7,18226),(30,18229),(7,18239),(16,18242),(6,18253),(0,18258),(2,18259),(9,18261),(2,18264),(38,18266),(0,18286)]
private def C2012p17 := absTableU 4 36397 C2012p17q
private theorem C2012p17Bound : p1499.wheel.CapTable C2012p17 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36397 C2012p17q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p18q : List (ℕ×ℕ) := [(7,18288),(1,18292),(0,18294),(2,18295),(3,18297),(9,18300),(3,18305),(2,18307),(10,18310),(54,18315),(2,18337),(25,18338),(2,18352),(4,18356),(31,18359),(0,18369)]
private def C2012p18 := absTableU 4 36576 C2012p18q
private theorem C2012p18Bound : p1499.wheel.CapTable C2012p18 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36576 C2012p18q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p19q : List (ℕ×ℕ) := [(23,18371),(8,18378),(4,18383),(6,18387),(2,18391),(1,18393),(10,18395),(8,18402),(10,18409),(16,18415),(21,18427),(4,18435),(33,18439),(2,18452),(17,18455),(0,18465)]
private def C2012p19 := absTableU 4 36750 C2012p19q
private theorem C2012p19Bound : p1499.wheel.CapTable C2012p19 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36750 C2012p19q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p20q : List (ℕ×ℕ) := [(33,18469),(18,18479),(0,18487),(2,18488),(2,18491),(9,18495),(4,18503),(36,18505),(24,18520),(41,18534),(9,18554),(2,18556),(4,18560),(23,18564),(2,18573),(0,18575)]
private def C2012p20 := absTableU 4 36946 C2012p20q
private theorem C2012p20Bound : p1499.wheel.CapTable C2012p20 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 36946 C2012p20q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p21q : List (ℕ×ℕ) := [(31,18579),(0,18584),(1,18585),(5,18588),(58,18594),(27,18619),(31,18632),(5,18647),(0,18650),(13,18651),(2,18657),(13,18659),(56,18665),(50,18687),(0,18712),(0,18713)]
private def C2012p21 := absTableU 4 37175 C2012p21q
private theorem C2012p21Bound : p1499.wheel.CapTable C2012p21 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 37175 C2012p21q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p22q : List (ℕ×ℕ) := [(3,18735),(23,18737),(17,18750),(36,18765),(31,18785),(55,18802),(26,18827),(3,18840),(27,18844),(3,18857),(18,18858),(53,18868),(40,18890),(21,18913),(16,18922),(0,18930)]
private def C2012p22 := absTableU 4 37542 C2012p22q
private theorem C2012p22Bound : p1499.wheel.CapTable C2012p22 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 37542 C2012p22q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2012p23q : List (ℕ×ℕ) := [(21,18985),(13,19001),(5,19006),(117,19009),(65,19056),(3,19083),(197,19086),(0,19175)]
private def C2012p23 := absTableU 4 38034 C2012p23q
private theorem C2012p23Bound : p1499.wheel.CapTable C2012p23 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 38034 C2012p23q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
def C2012 : List (ℕ×ℕ) := ((((C2012p0++(C2012p1++C2012p2))++(C2012p3++(C2012p4++C2012p5)))++((C2012p6++(C2012p7++C2012p8))++(C2012p9++(C2012p10++C2012p11))))++(((C2012p12++(C2012p13++C2012p14))++(C2012p15++(C2012p16++C2012p17)))++((C2012p18++(C2012p19++C2012p20))++(C2012p21++(C2012p22++C2012p23)))))
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1284263171090000000 270392000000 759775535000000
theorem paid2012 : PrimeHeightJob row job step2012 := by
  have caps : p1499.wheel.CapTable C2012 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2012p0Bound (PhysicalCap.append C2012p1Bound C2012p2Bound)) (PhysicalCap.append C2012p3Bound (PhysicalCap.append C2012p4Bound C2012p5Bound))) (PhysicalCap.append (PhysicalCap.append C2012p6Bound (PhysicalCap.append C2012p7Bound C2012p8Bound)) (PhysicalCap.append C2012p9Bound (PhysicalCap.append C2012p10Bound C2012p11Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2012p12Bound (PhysicalCap.append C2012p13Bound C2012p14Bound)) (PhysicalCap.append C2012p15Bound (PhysicalCap.append C2012p16Bound C2012p17Bound))) (PhysicalCap.append (PhysicalCap.append C2012p18Bound (PhysicalCap.append C2012p19Bound C2012p20Bound)) (PhysicalCap.append C2012p21Bound (PhysicalCap.append C2012p22Bound C2012p23Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2012 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2014
private def C2014p0q : List (ℕ×ℕ) := [(26,16004),(29,16021),(36,16035),(15,16050),(27,16055),(4,16069),(33,16072),(1,16088),(26,16091),(17,16106),(6,16112),(4,16116),(20,16120),(7,16128),(8,16134),(0,16136)]
private def C2014p0 := absTableU 4 31659 C2014p0q
private theorem C2014p0Bound : p1499.wheel.CapTable C2014p0 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31659 C2014p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p1q : List (ℕ×ℕ) := [(34,16141),(0,16152),(0,16154),(24,16156),(6,16166),(12,16170),(7,16175),(1,16179),(19,16181),(17,16187),(12,16193),(23,16199),(7,16209),(38,16213),(15,16230),(0,16236)]
private def C2014p1 := absTableU 4 31938 C2014p1q
private theorem C2014p1Bound : p1499.wheel.CapTable C2014p1 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31938 C2014p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p2q : List (ℕ×ℕ) := [(16,16237),(24,16247),(5,16259),(0,16263),(1,16265),(0,16267),(31,16269),(17,16276),(1,16285),(0,16288),(15,16289),(4,16296),(28,16298),(17,16311),(22,16318),(0,16331)]
private def C2014p2 := absTableU 4 32169 C2014p2q
private theorem C2014p2Bound : p1499.wheel.CapTable C2014p2 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32169 C2014p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p3q : List (ℕ×ℕ) := [(7,16332),(2,16336),(14,16338),(9,16344),(19,16352),(3,16359),(11,16363),(4,16366),(14,16369),(6,16375),(1,16380),(6,16381),(16,16383),(9,16392),(7,16397),(0,16401)]
private def C2014p3 := absTableU 4 32368 C2014p3q
private theorem C2014p3Bound : p1499.wheel.CapTable C2014p3 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32368 C2014p3q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p4q : List (ℕ×ℕ) := [(0,16409),(5,16410),(11,16413),(6,16419),(7,16423),(3,16426),(3,16428),(30,16430),(11,16440),(2,16447),(9,16449),(11,16454),(3,16459),(1,16463),(14,16465),(0,16474)]
private def C2014p4 := absTableU 4 32534 C2014p4q
private theorem C2014p4Bound : p1499.wheel.CapTable C2014p4 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32534 C2014p4q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p5q : List (ℕ×ℕ) := [(4,16475),(1,16477),(12,16478),(3,16482),(13,16485),(9,16490),(10,16494),(3,16502),(18,16504),(14,16518),(5,16521),(12,16522),(6,16526),(12,16528),(1,16533),(0,16536)]
private def C2014p5 := absTableU 4 32667 C2014p5q
private theorem C2014p5Bound : p1499.wheel.CapTable C2014p5 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32667 C2014p5q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p6q : List (ℕ×ℕ) := [(0,16541),(6,16543),(7,16545),(1,16548),(2,16549),(1,16550),(32,16553),(3,16566),(31,16570),(1,16575),(10,16576),(0,16583),(3,16585),(9,16586),(2,16591),(0,16593)]
private def C2014p6 := absTableU 4 32814 C2014p6q
private theorem C2014p6Bound : p1499.wheel.CapTable C2014p6 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32814 C2014p6q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p7q : List (ℕ×ℕ) := [(7,16599),(7,16603),(3,16606),(5,16607),(19,16609),(16,16617),(1,16621),(14,16622),(14,16628),(5,16635),(4,16641),(4,16645),(0,16649),(18,16650),(1,16654),(0,16657)]
private def C2014p7 := absTableU 4 32945 C2014p7q
private theorem C2014p7Bound : p1499.wheel.CapTable C2014p7 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32945 C2014p7q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p8q : List (ℕ×ℕ) := [(2,16659),(6,16660),(9,16665),(2,16670),(1,16672),(8,16674),(10,16680),(3,16685),(13,16687),(13,16695),(1,16698),(2,16699),(3,16702),(4,16703),(15,16706),(0,16712)]
private def C2014p8 := absTableU 4 33080 C2014p8q
private theorem C2014p8Bound : p1499.wheel.CapTable C2014p8 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33080 C2014p8q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p9q : List (ℕ×ℕ) := [(2,16715),(4,16718),(2,16721),(3,16724),(6,16727),(6,16730),(15,16733),(2,16740),(0,16742),(2,16743),(6,16745),(0,16748),(3,16749),(0,16751),(5,16752),(0,16754)]
private def C2014p9 := absTableU 4 33196 C2014p9q
private theorem C2014p9Bound : p1499.wheel.CapTable C2014p9 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33196 C2014p9q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p10q : List (ℕ×ℕ) := [(7,16757),(2,16759),(8,16761),(0,16763),(10,16764),(5,16770),(7,16775),(11,16780),(5,16784),(0,16787),(5,16788),(4,16789),(1,16793),(1,16794),(3,16796),(0,16799)]
private def C2014p10 := absTableU 4 33277 C2014p10q
private theorem C2014p10Bound : p1499.wheel.CapTable C2014p10 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33277 C2014p10q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p11q : List (ℕ×ℕ) := [(2,16800),(4,16801),(3,16803),(9,16804),(12,16809),(2,16813),(11,16815),(1,16821),(13,16825),(1,16828),(0,16830),(10,16831),(3,16834),(2,16838),(0,16839),(0,16840)]
private def C2014p11 := absTableU 4 33363 C2014p11q
private theorem C2014p11Bound : p1499.wheel.CapTable C2014p11 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33363 C2014p11q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p12q : List (ℕ×ℕ) := [(9,16842),(4,16843),(4,16845),(0,16847),(9,16848),(9,16852),(10,16855),(7,16861),(1,16866),(8,16867),(11,16871),(7,16880),(0,16887),(8,16888),(12,16891),(0,16897)]
private def C2014p12 := absTableU 4 33460 C2014p12q
private theorem C2014p12Bound : p1499.wheel.CapTable C2014p12 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33460 C2014p12q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p13q : List (ℕ×ℕ) := [(3,16902),(9,16907),(11,16912),(2,16918),(12,16919),(15,16928),(8,16931),(2,16935),(13,16937),(5,16944),(4,16947),(0,16949),(14,16950),(18,16958),(5,16963),(0,16967)]
private def C2014p13 := absTableU 4 33582 C2014p13q
private theorem C2014p13Bound : p1499.wheel.CapTable C2014p13 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33582 C2014p13q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p14q : List (ℕ×ℕ) := [(2,16968),(9,16970),(2,16972),(1,16974),(0,16976),(10,16977),(6,16979),(13,16983),(0,16989),(2,16990),(19,16992),(13,17002),(0,17006),(20,17007),(2,17013),(0,17016)]
private def C2014p14 := absTableU 4 33720 C2014p14q
private theorem C2014p14Bound : p1499.wheel.CapTable C2014p14 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33720 C2014p14q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p15q : List (ℕ×ℕ) := [(8,17018),(23,17021),(10,17032),(3,17038),(0,17040),(0,17042),(4,17043),(5,17045),(26,17049),(8,17060),(1,17063),(0,17064),(0,17065),(15,17067),(5,17073),(0,17077)]
private def C2014p15 := absTableU 4 33837 C2014p15q
private theorem C2014p15Bound : p1499.wheel.CapTable C2014p15 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33837 C2014p15q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p16q : List (ℕ×ℕ) := [(14,17081),(2,17084),(19,17086),(32,17095),(3,17109),(1,17112),(3,17113),(7,17117),(11,17120),(1,17129),(21,17130),(3,17135),(20,17139),(2,17148),(2,17151),(0,17154)]
private def C2014p16 := absTableU 4 33964 C2014p16q
private theorem C2014p16Bound : p1499.wheel.CapTable C2014p16 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 33964 C2014p16q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p17q : List (ℕ×ℕ) := [(2,17157),(9,17159),(2,17161),(4,17164),(2,17169),(2,17172),(40,17173),(6,17185),(5,17189),(5,17192),(0,17197),(22,17198),(11,17205),(9,17210),(4,17215),(0,17219)]
private def C2014p17 := absTableU 4 34125 C2014p17q
private theorem C2014p17Bound : p1499.wheel.CapTable C2014p17 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34125 C2014p17q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p18q : List (ℕ×ℕ) := [(26,17224),(3,17234),(2,17236),(14,17237),(32,17245),(5,17262),(34,17264),(8,17278),(2,17282),(13,17284),(0,17291),(38,17292),(19,17310),(6,17318),(12,17325),(0,17330)]
private def C2014p18 := absTableU 4 34281 C2014p18q
private theorem C2014p18Bound : p1499.wheel.CapTable C2014p18 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34281 C2014p18q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p19q : List (ℕ×ℕ) := [(3,17337),(19,17339),(1,17348),(23,17351),(2,17362),(2,17364),(31,17366),(2,17381),(12,17383),(15,17389),(26,17396),(20,17414),(46,17421),(8,17445),(4,17448),(0,17452)]
private def C2014p19 := absTableU 4 34531 C2014p19q
private theorem C2014p19Bound : p1499.wheel.CapTable C2014p19 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34531 C2014p19q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p20q : List (ℕ×ℕ) := [(10,17456),(40,17459),(79,17475),(31,17514),(9,17525),(9,17530),(7,17535),(6,17541),(20,17543),(6,17546),(76,17551),(45,17581),(11,17612),(20,17618),(2,17630),(0,17633)]
private def C2014p20 := absTableU 4 34766 C2014p20q
private theorem C2014p20Bound : p1499.wheel.CapTable C2014p20 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 34766 C2014p20q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2014p21q : List (ℕ×ℕ) := [(57,17666),(27,17701),(9,17712),(33,17718),(27,17729),(106,17747),(19,17787),(63,17795),(151,17827),(61,17892),(61,17923),(0,17954)]
private def C2014p21 := absTableU 4 35229 C2014p21q
private theorem C2014p21Bound : p1499.wheel.CapTable C2014p21 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 35229 C2014p21q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
def C2014 : List (ℕ×ℕ) := ((((C2014p0++C2014p1)++(C2014p2++(C2014p3++C2014p4)))++((C2014p5++(C2014p6++C2014p7))++(C2014p8++(C2014p9++C2014p10))))++(((C2014p11++C2014p12)++(C2014p13++(C2014p14++C2014p15)))++((C2014p16++(C2014p17++C2014p18))++(C2014p19++(C2014p20++C2014p21)))))
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1282055805383000000 269776000000 759198715000000
theorem paid2014 : PrimeHeightJob row job step2014 := by
  have caps : p1499.wheel.CapTable C2014 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2014p0Bound C2014p1Bound) (PhysicalCap.append C2014p2Bound (PhysicalCap.append C2014p3Bound C2014p4Bound))) (PhysicalCap.append (PhysicalCap.append C2014p5Bound (PhysicalCap.append C2014p6Bound C2014p7Bound)) (PhysicalCap.append C2014p8Bound (PhysicalCap.append C2014p9Bound C2014p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2014p11Bound C2014p12Bound) (PhysicalCap.append C2014p13Bound (PhysicalCap.append C2014p14Bound C2014p15Bound))) (PhysicalCap.append (PhysicalCap.append C2014p16Bound (PhysicalCap.append C2014p17Bound C2014p18Bound)) (PhysicalCap.append C2014p19Bound (PhysicalCap.append C2014p20Bound C2014p21Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2014 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2016
private def C2016p0q : List (ℕ×ℕ) := [(43,15000),(38,15018),(10,15040),(29,15047),(1,15059),(33,15061),(6,15077),(26,15081),(0,15094),(15,15095),(12,15102),(16,15107),(17,15113),(1,15123),(20,15125),(0,15136)]
private def C2016p0 := absTableU 4 29528 C2016p0q
private theorem C2016p0Bound : p1499.wheel.CapTable C2016p0 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 29528 C2016p0q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p1q : List (ℕ×ℕ) := [(3,15140),(24,15141),(10,15151),(3,15153),(4,15155),(40,15156),(10,15171),(0,15178),(16,15179),(8,15185),(13,15189),(25,15196),(8,15207),(5,15211),(9,15216),(0,15220)]
private def C2016p1 := absTableU 4 29816 C2016p1q
private theorem C2016p1Bound : p1499.wheel.CapTable C2016p1 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 29816 C2016p1q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p2q : List (ℕ×ℕ) := [(31,15223),(7,15235),(18,15241),(7,15251),(5,15257),(15,15258),(24,15262),(15,15276),(3,15279),(5,15281),(13,15284),(10,15291),(1,15297),(14,15299),(7,15308),(0,15313)]
private def C2016p2 := absTableU 4 30013 C2016p2q
private theorem C2016p2Bound : p1499.wheel.CapTable C2016p2 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30013 C2016p2q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p3q : List (ℕ×ℕ) := [(6,15318),(4,15322),(2,15329),(3,15332),(17,15333),(3,15344),(10,15346),(6,15349),(11,15352),(1,15355),(0,15356),(1,15357),(23,15359),(10,15369),(7,15377),(0,15380)]
private def C2016p3 := absTableU 4 30221 C2016p3q
private theorem C2016p3Bound : p1499.wheel.CapTable C2016p3 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30221 C2016p3q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p4q : List (ℕ×ℕ) := [(4,15385),(8,15388),(2,15391),(1,15393),(2,15394),(28,15397),(11,15409),(9,15414),(3,15418),(5,15421),(3,15426),(21,15428),(3,15432),(1,15433),(1,15435),(0,15436)]
private def C2016p4 := absTableU 4 30352 C2016p4q
private theorem C2016p4Bound : p1499.wheel.CapTable C2016p4 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30352 C2016p4q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p5q : List (ℕ×ℕ) := [(7,15439),(6,15442),(2,15446),(25,15448),(17,15457),(1,15464),(14,15465),(2,15477),(0,15478),(1,15479),(5,15480),(9,15483),(2,15486),(8,15488),(4,15492),(0,15494)]
private def C2016p5 := absTableU 4 30473 C2016p5q
private theorem C2016p5Bound : p1499.wheel.CapTable C2016p5 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30473 C2016p5q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p6q : List (ℕ×ℕ) := [(1,15497),(10,15499),(10,15502),(5,15508),(16,15512),(0,15519),(4,15521),(1,15525),(4,15526),(18,15528),(20,15536),(0,15541),(0,15542),(4,15543),(2,15547),(0,15548)]
private def C2016p6 := absTableU 4 30596 C2016p6q
private theorem C2016p6Bound : p1499.wheel.CapTable C2016p6 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30596 C2016p6q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p7q : List (ℕ×ℕ) := [(1,15549),(14,15550),(4,15559),(7,15562),(6,15565),(8,15568),(2,15571),(1,15573),(3,15574),(1,15577),(10,15579),(9,15586),(1,15587),(10,15589),(13,15594),(0,15600)]
private def C2016p7 := absTableU 4 30710 C2016p7q
private theorem C2016p7Bound : p1499.wheel.CapTable C2016p7 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30710 C2016p7q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p8q : List (ℕ×ℕ) := [(0,15602),(5,15603),(6,15606),(0,15610),(0,15611),(14,15612),(8,15617),(3,15622),(17,15623),(0,15630),(3,15631),(3,15632),(14,15635),(0,15642),(0,15643),(0,15644)]
private def C2016p8 := absTableU 4 30818 C2016p8q
private theorem C2016p8Bound : p1499.wheel.CapTable C2016p8 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30818 C2016p8q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p9q : List (ℕ×ℕ) := [(4,15649),(4,15651),(16,15654),(4,15660),(1,15663),(0,15665),(0,15666),(10,15667),(5,15671),(1,15674),(0,15675),(8,15676),(0,15678),(1,15679),(5,15680),(0,15683)]
private def C2016p9 := absTableU 4 30911 C2016p9q
private theorem C2016p9Bound : p1499.wheel.CapTable C2016p9 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30911 C2016p9q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p10q : List (ℕ×ℕ) := [(4,15687),(0,15689),(13,15690),(0,15694),(6,15695),(2,15699),(0,15701),(1,15702),(7,15703),(15,15707),(5,15711),(2,15716),(1,15718),(0,15721),(8,15722),(0,15726)]
private def C2016p10 := absTableU 4 30993 C2016p10q
private theorem C2016p10Bound : p1499.wheel.CapTable C2016p10 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 30993 C2016p10q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p11q : List (ℕ×ℕ) := [(7,15727),(5,15729),(1,15731),(7,15734),(2,15737),(3,15740),(0,15742),(14,15744),(4,15746),(14,15749),(3,15756),(6,15759),(0,15762),(0,15764),(3,15765),(0,15766)]
private def C2016p11 := absTableU 4 31073 C2016p11q
private theorem C2016p11Bound : p1499.wheel.CapTable C2016p11 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31073 C2016p11q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p12q : List (ℕ×ℕ) := [(7,15768),(1,15774),(11,15777),(1,15783),(1,15785),(6,15786),(2,15791),(0,15792),(14,15793),(1,15796),(2,15798),(3,15800),(21,15802),(0,15807),(4,15808),(0,15810)]
private def C2016p12 := absTableU 4 31169 C2016p12q
private theorem C2016p12Bound : p1499.wheel.CapTable C2016p12 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31169 C2016p12q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p13q : List (ℕ×ℕ) := [(1,15814),(0,15815),(0,15817),(14,15818),(1,15825),(6,15826),(6,15828),(11,15833),(5,15837),(6,15838),(6,15841),(9,15845),(5,15851),(2,15855),(3,15858),(0,15861)]
private def C2016p13 := absTableU 4 31267 C2016p13q
private theorem C2016p13Bound : p1499.wheel.CapTable C2016p13 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31267 C2016p13q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p14q : List (ℕ×ℕ) := [(22,15864),(1,15870),(4,15872),(6,15876),(1,15878),(4,15879),(4,15884),(0,15887),(7,15889),(5,15892),(0,15897),(0,15898),(0,15899),(0,15901),(7,15903),(0,15905)]
private def C2016p14 := absTableU 4 31361 C2016p14q
private theorem C2016p14Bound : p1499.wheel.CapTable C2016p14 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31361 C2016p14q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p15q : List (ℕ×ℕ) := [(3,15908),(14,15910),(9,15917),(20,15923),(7,15931),(8,15935),(13,15938),(8,15941),(0,15945),(7,15946),(12,15952),(4,15957),(5,15960),(1,15962),(9,15963),(0,15969)]
private def C2016p15 := absTableU 4 31450 C2016p15q
private theorem C2016p15Bound : p1499.wheel.CapTable C2016p15 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31450 C2016p15q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p16q : List (ℕ×ℕ) := [(5,15970),(7,15971),(7,15977),(0,15979),(19,15980),(13,15990),(2,15993),(3,15995),(6,15997),(0,16001),(0,16002),(12,16004),(4,16013),(5,16017),(5,16019),(0,16023)]
private def C2016p16 := absTableU 4 31586 C2016p16q
private theorem C2016p16Bound : p1499.wheel.CapTable C2016p16 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31586 C2016p16q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p17q : List (ℕ×ℕ) := [(4,16029),(8,16032),(5,16034),(18,16036),(3,16043),(3,16044),(5,16046),(2,16048),(27,16050),(0,16061),(13,16062),(4,16068),(11,16071),(2,16075),(1,16077),(0,16079)]
private def C2016p17 := absTableU 4 31697 C2016p17q
private theorem C2016p17Bound : p1499.wheel.CapTable C2016p17 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31697 C2016p17q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p18q : List (ℕ×ℕ) := [(3,16083),(2,16087),(7,16090),(12,16094),(6,16101),(2,16106),(14,16107),(0,16112),(12,16113),(11,16122),(2,16123),(8,16125),(10,16130),(3,16135),(0,16139),(0,16140)]
private def C2016p18 := absTableU 4 31830 C2016p18q
private theorem C2016p18Bound : p1499.wheel.CapTable C2016p18 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31830 C2016p18q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p19q : List (ℕ×ℕ) := [(16,16147),(15,16152),(0,16162),(9,16163),(0,16166),(18,16167),(8,16175),(7,16180),(18,16184),(8,16189),(8,16191),(14,16196),(55,16202),(2,16225),(5,16227),(0,16231)]
private def C2016p19 := absTableU 4 31956 C2016p19q
private theorem C2016p19Bound : p1499.wheel.CapTable C2016p19 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 31956 C2016p19q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p20q : List (ℕ×ℕ) := [(19,16235),(7,16241),(8,16247),(0,16250),(24,16251),(37,16269),(11,16280),(6,16285),(11,16291),(22,16296),(15,16305),(15,16315),(0,16320),(2,16321),(29,16324),(0,16338)]
private def C2016p20 := absTableU 4 32158 C2016p20q
private theorem C2016p20Bound : p1499.wheel.CapTable C2016p20 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32158 C2016p20q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p21q : List (ℕ×ℕ) := [(0,16348),(14,16350),(67,16357),(12,16389),(4,16393),(2,16395),(9,16398),(27,16404),(27,16414),(34,16427),(40,16439),(0,16461),(18,16463),(4,16475),(1,16477),(0,16478)]
private def C2016p21 := absTableU 4 32400 C2016p21q
private theorem C2016p21Bound : p1499.wheel.CapTable C2016p21 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32400 C2016p21q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
private def C2016p22q : List (ℕ×ℕ) := [(36,16487),(64,16504),(7,16530),(41,16533),(11,16559),(66,16563),(31,16586),(20,16604),(74,16613),(26,16646),(48,16658),(33,16686),(31,16702),(117,16713),(111,16773),(0,16826)]
private def C2016p22 := absTableU 4 32693 C2016p22q
private theorem C2016p22Bound : p1499.wheel.CapTable C2016p22 := QuotientTable.certify_fast p1499 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book1499 32693 C2016p22q QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered1499 (by decide +kernel)
def C2016 : List (ℕ×ℕ) := ((((C2016p0++C2016p1)++(C2016p2++(C2016p3++C2016p4)))++((C2016p5++(C2016p6++C2016p7))++(C2016p8++(C2016p9++C2016p10))))++(((C2016p11++(C2016p12++C2016p13))++(C2016p14++(C2016p15++C2016p16)))++((C2016p17++(C2016p18++C2016p19))++(C2016p20++(C2016p21++C2016p22)))))
def step2016 := priorityStep (1778926666666666666666669/2080000000000000000000000) (256359846666666666666667003/299520000000000000000000000) 1279622115079000000 269163000000 758622769000000
theorem paid2016 : PrimeHeightJob row job step2016 := by
  have caps : p1499.wheel.CapTable C2016 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2016p0Bound C2016p1Bound) (PhysicalCap.append C2016p2Bound (PhysicalCap.append C2016p3Bound C2016p4Bound))) (PhysicalCap.append (PhysicalCap.append C2016p5Bound (PhysicalCap.append C2016p6Bound C2016p7Bound)) (PhysicalCap.append C2016p8Bound (PhysicalCap.append C2016p9Bound C2016p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2016p11Bound (PhysicalCap.append C2016p12Bound C2016p13Bound)) (PhysicalCap.append C2016p14Bound (PhysicalCap.append C2016p15Bound C2016p16Bound))) (PhysicalCap.append (PhysicalCap.append C2016p17Bound (PhysicalCap.append C2016p18Bound C2016p19Bound)) (PhysicalCap.append C2016p20Bound (PhysicalCap.append C2016p21Bound C2016p22Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2016 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2018
private def C2018p0q : List (ℕ×ℕ) := [(57,13991),(70,14007),(78,14022),(20,14034),(71,14040),(28,14056),(51,14065),(4,14077),(57,14079),(27,14091),(24,14096),(86,14101),(1,14119),(7,14120),(25,14122),(0,14129)]
private def C2018p0 := absTableU 2 55068 C2018p0q
private theorem C2018p0Bound : p1499.wheel.CapTable C2018p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 55068 C2018p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p1q : List (ℕ×ℕ) := [(7,14145),(56,14147),(30,14156),(23,14160),(26,14166),(79,14172),(8,14192),(7,14195),(7,14197),(36,14199),(3,14208),(26,14210),(39,14219),(8,14228),(41,14232),(0,14238)]
private def C2018p1 := absTableU 2 55744 C2018p1q
private theorem C2018p1Bound : p1499.wheel.CapTable C2018p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 55744 C2018p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p2q : List (ℕ×ℕ) := [(0,14243),(25,14244),(13,14251),(5,14254),(71,14258),(7,14272),(0,14274),(14,14275),(3,14279),(1,14281),(17,14283),(26,14289),(11,14296),(0,14299),(14,14300),(0,14303)]
private def C2018p2 := absTableU 2 56179 C2018p2q
private theorem C2018p2Bound : p1499.wheel.CapTable C2018p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56179 C2018p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p3q : List (ℕ×ℕ) := [(15,14312),(17,14313),(1,14318),(6,14319),(10,14320),(20,14322),(2,14326),(0,14327),(15,14328),(30,14335),(5,14343),(45,14345),(2,14353),(9,14355),(21,14356),(0,14359)]
private def C2018p3 := absTableU 2 56442 C2018p3q
private theorem C2018p3Bound : p1499.wheel.CapTable C2018p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56442 C2018p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p4q : List (ℕ×ℕ) := [(12,14360),(1,14366),(1,14367),(52,14368),(12,14376),(0,14382),(27,14383),(2,14388),(12,14389),(11,14392),(15,14396),(14,14400),(4,14403),(39,14404),(14,14412),(0,14417)]
private def C2018p4 := absTableU 2 56665 C2018p4q
private theorem C2018p4Bound : p1499.wheel.CapTable C2018p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56665 C2018p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p5q : List (ℕ×ℕ) := [(26,14418),(1,14427),(15,14428),(8,14429),(0,14431),(1,14432),(33,14433),(2,14439),(20,14440),(10,14445),(0,14448),(59,14450),(1,14459),(6,14460),(10,14462),(0,14464)]
private def C2018p5 := absTableU 2 56904 C2018p5q
private theorem C2018p5Bound : p1499.wheel.CapTable C2018p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56904 C2018p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p6q : List (ℕ×ℕ) := [(27,14467),(23,14472),(10,14476),(42,14478),(2,14488),(16,14489),(5,14496),(5,14498),(27,14500),(14,14509),(2,14511),(8,14512),(15,14516),(6,14519),(0,14521),(0,14522)]
private def C2018p6 := absTableU 2 57117 C2018p6q
private theorem C2018p6Bound : p1499.wheel.CapTable C2018p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57117 C2018p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p7q : List (ℕ×ℕ) := [(16,14523),(7,14527),(9,14531),(15,14535),(5,14537),(2,14538),(16,14540),(17,14541),(9,14543),(8,14546),(0,14547),(13,14548),(2,14551),(6,14553),(14,14555),(0,14558)]
private def C2018p7 := absTableU 2 57336 C2018p7q
private theorem C2018p7Bound : p1499.wheel.CapTable C2018p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57336 C2018p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p8q : List (ℕ×ℕ) := [(14,14559),(23,14566),(11,14568),(13,14570),(18,14573),(3,14576),(1,14578),(5,14579),(16,14581),(4,14584),(22,14585),(27,14588),(17,14596),(10,14599),(1,14600),(0,14601)]
private def C2018p8 := absTableU 2 57492 C2018p8q
private theorem C2018p8Bound : p1499.wheel.CapTable C2018p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57492 C2018p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p9q : List (ℕ×ℕ) := [(9,14602),(1,14604),(21,14605),(4,14611),(1,14613),(15,14614),(0,14617),(5,14619),(5,14622),(8,14623),(7,14624),(20,14625),(12,14630),(8,14633),(14,14634),(0,14637)]
private def C2018p9 := absTableU 2 57696 C2018p9q
private theorem C2018p9Bound : p1499.wheel.CapTable C2018p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57696 C2018p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p10q : List (ℕ×ℕ) := [(26,14642),(10,14646),(2,14647),(3,14648),(8,14649),(4,14654),(1,14655),(6,14656),(33,14659),(8,14664),(2,14668),(2,14669),(25,14671),(7,14675),(4,14679),(0,14680)]
private def C2018p10 := absTableU 2 57859 C2018p10q
private theorem C2018p10Bound : p1499.wheel.CapTable C2018p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57859 C2018p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p11q : List (ℕ×ℕ) := [(2,14681),(3,14682),(20,14684),(13,14689),(6,14690),(11,14693),(14,14696),(7,14697),(11,14701),(18,14705),(2,14707),(4,14710),(2,14711),(9,14712),(1,14714),(0,14715)]
private def C2018p11 := absTableU 2 58020 C2018p11q
private theorem C2018p11Bound : p1499.wheel.CapTable C2018p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 58020 C2018p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p12q : List (ℕ×ℕ) := [(36,14720),(8,14722),(3,14727),(4,14729),(26,14731),(5,14735),(14,14737),(4,14739),(16,14740),(17,14743),(2,14747),(4,14748),(8,14751),(2,14757),(26,14758),(0,14769)]
private def C2018p12 := absTableU 2 58175 C2018p12q
private theorem C2018p12Bound : p1499.wheel.CapTable C2018p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 58175 C2018p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p13q : List (ℕ×ℕ) := [(8,14771),(4,14772),(2,14774),(22,14775),(23,14778),(2,14782),(4,14784),(8,14785),(0,14789),(39,14790),(18,14796),(8,14798),(8,14799),(0,14802),(13,14803),(0,14809)]
private def C2018p13 := absTableU 2 58371 C2018p13q
private theorem C2018p13Bound : p1499.wheel.CapTable C2018p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 58371 C2018p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p14q : List (ℕ×ℕ) := [(30,14811),(26,14816),(3,14823),(3,14825),(2,14827),(22,14828),(18,14834),(8,14838),(15,14840),(7,14843),(1,14844),(0,14845),(4,14846),(21,14847),(11,14852),(0,14856)]
private def C2018p14 := absTableU 2 58555 C2018p14q
private theorem C2018p14Bound : p1499.wheel.CapTable C2018p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 58555 C2018p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p15q : List (ℕ×ℕ) := [(8,14861),(4,14863),(15,14864),(4,14870),(15,14871),(4,14873),(29,14876),(12,14880),(20,14885),(16,14888),(27,14897),(51,14899),(2,14908),(3,14909),(0,14910),(0,14911)]
private def C2018p15 := absTableU 2 58786 C2018p15q
private theorem C2018p15Bound : p1499.wheel.CapTable C2018p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 58786 C2018p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p16q : List (ℕ×ℕ) := [(19,14916),(23,14924),(12,14929),(44,14931),(25,14943),(5,14948),(9,14950),(10,14954),(38,14959),(9,14965),(1,14968),(2,14969),(18,14970),(1,14977),(33,14978),(0,14984)]
private def C2018p16 := absTableU 2 59041 C2018p16q
private theorem C2018p16Bound : p1499.wheel.CapTable C2018p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 59041 C2018p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p17q : List (ℕ×ℕ) := [(48,14986),(4,14994),(2,14996),(6,14998),(4,15000),(64,15002),(33,15017),(4,15020),(42,15022),(23,15036),(6,15042),(22,15044),(8,15049),(15,15053),(34,15057),(0,15063)]
private def C2018p17 := absTableU 2 59313 C2018p17q
private theorem C2018p17Bound : p1499.wheel.CapTable C2018p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 59313 C2018p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p18q : List (ℕ×ℕ) := [(52,15064),(6,15077),(3,15078),(19,15079),(18,15084),(41,15089),(60,15101),(36,15118),(6,15128),(5,15130),(46,15134),(8,15140),(9,15143),(16,15144),(31,15148),(0,15152)]
private def C2018p18 := absTableU 2 59667 C2018p18q
private theorem C2018p18Bound : p1499.wheel.CapTable C2018p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 59667 C2018p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p19q : List (ℕ×ℕ) := [(22,15154),(9,15159),(36,15163),(10,15173),(101,15174),(13,15197),(18,15199),(35,15206),(16,15217),(2,15221),(5,15222),(9,15225),(90,15228),(53,15250),(39,15262),(0,15271)]
private def C2018p19 := absTableU 2 60040 C2018p19q
private theorem C2018p19Bound : p1499.wheel.CapTable C2018p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 60040 C2018p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p20q : List (ℕ×ℕ) := [(24,15276),(23,15280),(2,15285),(25,15286),(6,15295),(101,15299),(1,15322),(66,15323),(38,15342),(21,15349),(51,15357),(30,15364),(16,15374),(23,15379),(89,15388),(0,15400)]
private def C2018p20 := absTableU 2 60546 C2018p20q
private theorem C2018p20Bound : p1499.wheel.CapTable C2018p20 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 60546 C2018p20q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2018p21q : List (ℕ×ℕ) := [(15,15423),(32,15425),(67,15437),(79,15452),(102,15470),(30,15501),(91,15507),(74,15528),(79,15544),(140,15565),(109,15598),(62,15620),(252,15635),(0,15696)]
private def C2018p21 := absTableU 2 61170 C2018p21q
private theorem C2018p21Bound : p1499.wheel.CapTable C2018p21 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 61170 C2018p21q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2018 : List (ℕ×ℕ) := ((((C2018p0++C2018p1)++(C2018p2++(C2018p3++C2018p4)))++((C2018p5++(C2018p6++C2018p7))++(C2018p8++(C2018p9++C2018p10))))++(((C2018p11++C2018p12)++(C2018p13++(C2018p14++C2018p15)))++((C2018p16++(C2018p17++C2018p18))++(C2018p19++(C2018p20++C2018p21)))))
def step2018 := priorityStep (256359846666666666666667003/299520000000000000000000000) (25655425333333333333333367/29952000000000000000000000) 1271030098845000000 268551000000 758047697000000
theorem paid2018 : PrimeHeightJob row job step2018 := by
  have caps : p1499.wheel.CapTable C2018 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2018p0Bound C2018p1Bound) (PhysicalCap.append C2018p2Bound (PhysicalCap.append C2018p3Bound C2018p4Bound))) (PhysicalCap.append (PhysicalCap.append C2018p5Bound (PhysicalCap.append C2018p6Bound C2018p7Bound)) (PhysicalCap.append C2018p8Bound (PhysicalCap.append C2018p9Bound C2018p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2018p11Bound C2018p12Bound) (PhysicalCap.append C2018p13Bound (PhysicalCap.append C2018p14Bound C2018p15Bound))) (PhysicalCap.append (PhysicalCap.append C2018p16Bound (PhysicalCap.append C2018p17Bound C2018p18Bound)) (PhysicalCap.append C2018p19Bound (PhysicalCap.append C2018p20Bound C2018p21Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2018 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2020
private def C2020p0q : List (ℕ×ℕ) := [(126,13107),(39,13134),(84,13148),(19,13167),(63,13173),(52,13189),(0,13199),(41,13200),(65,13212),(11,13229),(8,13234),(65,13237),(18,13250),(12,13258),(21,13259),(0,13265)]
private def C2020p0 := absTableU 2 51396 C2020p0q
private theorem C2020p0Bound : p1499.wheel.CapTable C2020p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 51396 C2020p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p1q : List (ℕ×ℕ) := [(1,13271),(42,13272),(7,13284),(18,13285),(28,13289),(18,13294),(29,13298),(2,13308),(13,13309),(6,13312),(32,13315),(41,13319),(47,13328),(2,13335),(35,13337),(0,13346)]
private def C2020p1 := absTableU 2 52066 C2020p1q
private theorem C2020p1Bound : p1499.wheel.CapTable C2020p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52066 C2020p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p2q : List (ℕ×ℕ) := [(7,13349),(48,13353),(4,13371),(2,13373),(40,13374),(7,13379),(2,13380),(16,13381),(5,13384),(18,13387),(22,13389),(29,13394),(5,13402),(20,13404),(3,13407),(0,13409)]
private def C2020p2 := absTableU 2 52411 C2020p2q
private theorem C2020p2Bound : p1499.wheel.CapTable C2020p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52411 C2020p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p3q : List (ℕ×ℕ) := [(9,13412),(33,13414),(5,13424),(15,13425),(28,13429),(0,13436),(2,13438),(33,13440),(6,13444),(5,13446),(54,13449),(31,13462),(0,13465),(10,13466),(26,13469),(0,13474)]
private def C2020p3 := absTableU 2 52660 C2020p3q
private theorem C2020p3Bound : p1499.wheel.CapTable C2020p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52660 C2020p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p4q : List (ℕ×ℕ) := [(1,13476),(3,13477),(54,13479),(19,13488),(12,13492),(1,13495),(38,13496),(61,13501),(6,13513),(2,13516),(1,13518),(2,13519),(23,13520),(14,13524),(37,13528),(0,13541)]
private def C2020p4 := absTableU 2 52939 C2020p4q
private theorem C2020p4Bound : p1499.wheel.CapTable C2020p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52939 C2020p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p5q : List (ℕ×ℕ) := [(24,13542),(5,13547),(7,13550),(51,13552),(10,13561),(2,13566),(4,13568),(14,13569),(4,13574),(6,13575),(5,13578),(28,13581),(1,13583),(4,13584),(31,13585),(0,13592)]
private def C2020p5 := absTableU 2 53231 C2020p5q
private theorem C2020p5Bound : p1499.wheel.CapTable C2020p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 53231 C2020p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p6q : List (ℕ×ℕ) := [(14,13593),(29,13595),(12,13603),(13,13605),(3,13608),(32,13609),(10,13617),(0,13619),(31,13620),(20,13627),(17,13632),(5,13635),(2,13639),(2,13640),(13,13641),(0,13645)]
private def C2020p6 := absTableU 2 53445 C2020p6q
private theorem C2020p6Bound : p1499.wheel.CapTable C2020p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 53445 C2020p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p7q : List (ℕ×ℕ) := [(1,13647),(21,13648),(11,13652),(8,13657),(2,13659),(12,13660),(3,13664),(40,13666),(8,13674),(5,13676),(33,13677),(4,13684),(1,13686),(0,13687),(27,13689),(0,13691)]
private def C2020p7 := absTableU 2 53670 C2020p7q
private theorem C2020p7Bound : p1499.wheel.CapTable C2020p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 53670 C2020p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p8q : List (ℕ×ℕ) := [(4,13692),(1,13697),(3,13698),(17,13699),(0,13703),(36,13704),(3,13710),(3,13711),(3,13712),(2,13714),(12,13717),(4,13718),(10,13719),(2,13723),(14,13724),(0,13729)]
private def C2020p8 := absTableU 2 53866 C2020p8q
private theorem C2020p8Bound : p1499.wheel.CapTable C2020p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 53866 C2020p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p9q : List (ℕ×ℕ) := [(24,13732),(0,13736),(1,13737),(0,13738),(20,13739),(12,13745),(2,13749),(4,13750),(2,13751),(10,13752),(14,13754),(9,13758),(8,13760),(15,13762),(1,13763),(0,13764)]
private def C2020p9 := absTableU 2 54005 C2020p9q
private theorem C2020p9Bound : p1499.wheel.CapTable C2020p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54005 C2020p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p10q : List (ℕ×ℕ) := [(5,13769),(16,13771),(6,13774),(4,13777),(2,13778),(21,13779),(1,13782),(4,13783),(0,13786),(24,13787),(17,13789),(31,13794),(2,13798),(2,13799),(8,13800),(0,13804)]
private def C2020p10 := absTableU 2 54160 C2020p10q
private theorem C2020p10Bound : p1499.wheel.CapTable C2020p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54160 C2020p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p11q : List (ℕ×ℕ) := [(7,13806),(1,13808),(8,13809),(18,13812),(1,13818),(0,13819),(3,13820),(12,13821),(2,13824),(5,13827),(2,13830),(17,13831),(13,13834),(9,13837),(1,13841),(0,13842)]
private def C2020p11 := absTableU 2 54323 C2020p11q
private theorem C2020p11Bound : p1499.wheel.CapTable C2020p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54323 C2020p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p12q : List (ℕ×ℕ) := [(4,13844),(4,13846),(22,13848),(1,13851),(5,13852),(1,13854),(12,13855),(1,13857),(18,13858),(16,13862),(8,13864),(22,13865),(18,13870),(3,13873),(2,13875),(0,13876)]
private def C2020p12 := absTableU 2 54440 C2020p12q
private theorem C2020p12Bound : p1499.wheel.CapTable C2020p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54440 C2020p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p13q : List (ℕ×ℕ) := [(23,13880),(3,13885),(4,13886),(15,13888),(19,13892),(2,13895),(0,13896),(5,13897),(5,13900),(11,13902),(2,13903),(22,13905),(5,13907),(11,13909),(2,13913),(0,13915)]
private def C2020p13 := absTableU 2 54609 C2020p13q
private theorem C2020p13Bound : p1499.wheel.CapTable C2020p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54609 C2020p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p14q : List (ℕ×ℕ) := [(6,13918),(4,13922),(0,13924),(16,13925),(2,13927),(27,13928),(6,13932),(13,13935),(1,13940),(5,13941),(25,13943),(7,13946),(6,13950),(7,13951),(26,13952),(0,13957)]
private def C2020p14 := absTableU 2 54762 C2020p14q
private theorem C2020p14Bound : p1499.wheel.CapTable C2020p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54762 C2020p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p15q : List (ℕ×ℕ) := [(0,13960),(26,13961),(2,13965),(2,13967),(8,13969),(12,13970),(9,13972),(0,13975),(25,13976),(12,13980),(12,13984),(7,13989),(17,13990),(13,13995),(0,14002),(0,14003)]
private def C2020p15 := absTableU 2 54939 C2020p15q
private theorem C2020p15Bound : p1499.wheel.CapTable C2020p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 54939 C2020p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p16q : List (ℕ×ℕ) := [(8,14007),(2,14008),(4,14009),(6,14011),(20,14012),(1,14017),(59,14019),(3,14026),(22,14029),(17,14033),(8,14035),(7,14038),(1,14039),(8,14040),(6,14042),(0,14044)]
private def C2020p16 := absTableU 2 55126 C2020p16q
private theorem C2020p16Bound : p1499.wheel.CapTable C2020p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 55126 C2020p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p17q : List (ℕ×ℕ) := [(1,14046),(16,14047),(8,14052),(14,14057),(8,14062),(50,14064),(3,14075),(27,14077),(33,14082),(18,14090),(1,14094),(32,14095),(20,14101),(48,14105),(18,14114),(0,14120)]
private def C2020p17 := absTableU 2 55343 C2020p17q
private theorem C2020p17Bound : p1499.wheel.CapTable C2020p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 55343 C2020p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p18q : List (ℕ×ℕ) := [(29,14122),(86,14131),(13,14149),(2,14153),(20,14154),(21,14157),(8,14160),(41,14162),(83,14172),(40,14193),(16,14205),(6,14208),(17,14211),(14,14216),(0,14220),(0,14221)]
private def C2020p18 := absTableU 2 55663 C2020p18q
private theorem C2020p18Bound : p1499.wheel.CapTable C2020p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 55663 C2020p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p19q : List (ℕ×ℕ) := [(22,14223),(30,14230),(39,14233),(19,14244),(70,14250),(12,14268),(16,14270),(4,14273),(36,14274),(21,14287),(12,14291),(25,14297),(115,14304),(0,14327),(4,14328),(0,14331)]
private def C2020p19 := absTableU 2 56086 C2020p19q
private theorem C2020p19Bound : p1499.wheel.CapTable C2020p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56086 C2020p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p20q : List (ℕ×ℕ) := [(4,14341),(54,14343),(51,14355),(43,14365),(29,14376),(25,14383),(15,14387),(1,14391),(54,14392),(82,14407),(71,14427),(26,14441),(17,14448),(47,14452),(86,14461),(0,14479)]
private def C2020p20 := absTableU 2 56563 C2020p20q
private theorem C2020p20Bound : p1499.wheel.CapTable C2020p20 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 56563 C2020p20q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2020p21q : List (ℕ×ℕ) := [(4,14506),(51,14508),(58,14522),(105,14538),(56,14563),(19,14572),(76,14576),(41,14594),(163,14602),(32,14642),(197,14647),(0,14697)]
private def C2020p21 := absTableU 2 57277 C2020p21q
private theorem C2020p21Bound : p1499.wheel.CapTable C2020p21 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 57277 C2020p21q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2020 : List (ℕ×ℕ) := ((((C2020p0++C2020p1)++(C2020p2++(C2020p3++C2020p4)))++((C2020p5++(C2020p6++C2020p7))++(C2020p8++(C2020p9++C2020p10))))++(((C2020p11++C2020p12)++(C2020p13++(C2020p14++C2020p15)))++((C2020p16++(C2020p17++C2020p18))++(C2020p19++(C2020p20++C2020p21)))))
def step2020 := priorityStep (25655425333333333333333367/29952000000000000000000000) (85582886666666666666666779/99840000000000000000000000) 1268063242207000000 267941000000 757473496000000
theorem paid2020 : PrimeHeightJob row job step2020 := by
  have caps : p1499.wheel.CapTable C2020 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2020p0Bound C2020p1Bound) (PhysicalCap.append C2020p2Bound (PhysicalCap.append C2020p3Bound C2020p4Bound))) (PhysicalCap.append (PhysicalCap.append C2020p5Bound (PhysicalCap.append C2020p6Bound C2020p7Bound)) (PhysicalCap.append C2020p8Bound (PhysicalCap.append C2020p9Bound C2020p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2020p11Bound C2020p12Bound) (PhysicalCap.append C2020p13Bound (PhysicalCap.append C2020p14Bound C2020p15Bound))) (PhysicalCap.append (PhysicalCap.append C2020p16Bound (PhysicalCap.append C2020p17Bound C2020p18Bound)) (PhysicalCap.append C2020p19Bound (PhysicalCap.append C2020p20Bound C2020p21Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2020 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2022
private def C2022p0q : List (ℕ×ℕ) := [(81,12285),(78,12303),(6,12323),(65,12325),(19,12341),(61,12347),(47,12360),(35,12368),(14,12377),(37,12381),(9,12397),(2,12398),(34,12399),(12,12407),(20,12411),(0,12416)]
private def C2022p0 := absTableU 2 47904 C2022p0q
private theorem C2022p0Bound : p1499.wheel.CapTable C2022p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47904 C2022p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p1q : List (ℕ×ℕ) := [(34,12420),(41,12424),(8,12429),(5,12434),(11,12437),(2,12441),(34,12442),(27,12452),(12,12458),(18,12459),(12,12465),(11,12471),(22,12475),(3,12479),(8,12480),(0,12483)]
private def C2022p1 := absTableU 2 48448 C2022p1q
private theorem C2022p1Bound : p1499.wheel.CapTable C2022p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48448 C2022p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p2q : List (ℕ×ℕ) := [(12,12487),(11,12492),(5,12494),(25,12496),(2,12499),(2,12501),(32,12502),(17,12509),(2,12513),(0,12514),(28,12515),(12,12524),(4,12526),(14,12529),(5,12533),(0,12536)]
private def C2022p2 := absTableU 2 48738 C2022p2q
private theorem C2022p2Bound : p1499.wheel.CapTable C2022p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48738 C2022p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p3q : List (ℕ×ℕ) := [(12,12541),(10,12544),(38,12545),(9,12549),(1,12551),(14,12552),(14,12554),(13,12556),(10,12561),(1,12564),(12,12565),(13,12568),(25,12572),(2,12579),(21,12580),(0,12582)]
private def C2022p3 := absTableU 2 48933 C2022p3q
private theorem C2022p3Bound : p1499.wheel.CapTable C2022p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48933 C2022p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p4q : List (ℕ×ℕ) := [(40,12583),(9,12590),(20,12593),(14,12595),(9,12601),(4,12602),(4,12603),(20,12605),(15,12608),(5,12612),(18,12614),(46,12617),(27,12629),(1,12634),(1,12635),(0,12636)]
private def C2022p4 := absTableU 2 49144 C2022p4q
private theorem C2022p4Bound : p1499.wheel.CapTable C2022p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49144 C2022p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p5q : List (ℕ×ℕ) := [(8,12638),(3,12641),(5,12643),(8,12645),(42,12647),(6,12655),(0,12658),(14,12659),(10,12662),(9,12663),(43,12668),(6,12676),(1,12677),(27,12678),(2,12681),(0,12683)]
private def C2022p5 := absTableU 2 49407 C2022p5q
private theorem C2022p5Bound : p1499.wheel.CapTable C2022p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49407 C2022p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p6q : List (ℕ×ℕ) := [(4,12687),(9,12689),(18,12691),(10,12694),(1,12695),(12,12696),(21,12699),(9,12702),(37,12706),(13,12714),(0,12720),(4,12721),(9,12722),(4,12725),(1,12727),(0,12728)]
private def C2022p6 := absTableU 2 49611 C2022p6q
private theorem C2022p6Bound : p1499.wheel.CapTable C2022p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49611 C2022p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p7q : List (ℕ×ℕ) := [(17,12732),(8,12736),(11,12738),(4,12742),(1,12744),(10,12745),(9,12746),(23,12749),(14,12754),(22,12758),(11,12762),(4,12765),(6,12766),(15,12768),(32,12770),(0,12779)]
private def C2022p7 := absTableU 2 49794 C2022p7q
private theorem C2022p7Bound : p1499.wheel.CapTable C2022p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49794 C2022p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p8q : List (ℕ×ℕ) := [(2,12783),(6,12785),(43,12786),(14,12790),(9,12792),(2,12797),(16,12799),(6,12803),(4,12806),(29,12808),(9,12812),(5,12814),(1,12817),(24,12818),(6,12824),(0,12826)]
private def C2022p8 := absTableU 2 50019 C2022p8q
private theorem C2022p8Bound : p1499.wheel.CapTable C2022p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 50019 C2022p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p9q : List (ℕ×ℕ) := [(2,12830),(23,12831),(4,12837),(3,12840),(13,12842),(49,12845),(11,12849),(1,12854),(3,12855),(7,12856),(0,12857),(8,12859),(5,12861),(9,12864),(22,12865),(0,12868)]
private def C2022p9 := absTableU 2 50226 C2022p9q
private theorem C2022p9Bound : p1499.wheel.CapTable C2022p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 50226 C2022p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p10q : List (ℕ×ℕ) := [(4,12870),(6,12874),(7,12876),(10,12878),(11,12879),(1,12882),(1,12883),(25,12885),(10,12890),(35,12892),(12,12899),(4,12902),(1,12903),(1,12904),(4,12905),(0,12906)]
private def C2022p10 := absTableU 2 50403 C2022p10q
private theorem C2022p10Bound : p1499.wheel.CapTable C2022p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 50403 C2022p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p11q : List (ℕ×ℕ) := [(19,12907),(26,12909),(68,12913),(2,12930),(9,12931),(16,12933),(3,12937),(8,12938),(5,12941),(8,12942),(2,12944),(2,12945),(30,12946),(8,12955),(30,12957),(0,12966)]
private def C2022p11 := absTableU 2 50551 C2022p11q
private theorem C2022p11Bound : p1499.wheel.CapTable C2022p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 50551 C2022p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p12q : List (ℕ×ℕ) := [(3,12969),(6,12970),(2,12972),(21,12974),(44,12979),(20,12989),(4,12994),(1,12996),(0,12997),(8,12998),(0,13000),(32,13001),(11,13006),(5,13009),(31,13010),(0,13016)]
private def C2022p12 := absTableU 2 50809 C2022p12q
private theorem C2022p12Bound : p1499.wheel.CapTable C2022p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 50809 C2022p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p13q : List (ℕ×ℕ) := [(1,13021),(37,13022),(11,13027),(2,13030),(23,13031),(1,13040),(12,13041),(17,13042),(16,13045),(2,13047),(16,13048),(25,13053),(4,13057),(44,13059),(29,13066),(0,13078)]
private def C2022p13 := absTableU 2 51033 C2022p13q
private theorem C2022p13Bound : p1499.wheel.CapTable C2022p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 51033 C2022p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p14q : List (ℕ×ℕ) := [(4,13080),(5,13082),(17,13084),(23,13089),(27,13093),(26,13101),(4,13109),(19,13110),(10,13114),(56,13116),(4,13126),(3,13128),(24,13129),(0,13136),(51,13137),(0,13151)]
private def C2022p14 := absTableU 2 51292 C2022p14q
private theorem C2022p14Bound : p1499.wheel.CapTable C2022p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 51292 C2022p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p15q : List (ℕ×ℕ) := [(29,13152),(8,13156),(2,13157),(8,13159),(19,13162),(19,13170),(26,13175),(29,13180),(43,13188),(15,13194),(14,13204),(19,13207),(2,13211),(11,13212),(45,13215),(0,13226)]
private def C2022p15 := absTableU 2 51582 C2022p15q
private theorem C2022p15Bound : p1499.wheel.CapTable C2022p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 51582 C2022p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p16q : List (ℕ×ℕ) := [(7,13231),(20,13235),(47,13242),(2,13249),(1,13250),(9,13252),(6,13255),(46,13258),(18,13266),(14,13271),(4,13275),(20,13278),(78,13282),(1,13298),(1,13299),(0,13300)]
private def C2022p16 := absTableU 2 51901 C2022p16q
private theorem C2022p16Bound : p1499.wheel.CapTable C2022p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 51901 C2022p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p17q : List (ℕ×ℕ) := [(36,13308),(61,13316),(23,13328),(23,13331),(14,13335),(29,13340),(4,13347),(2,13350),(8,13351),(45,13354),(53,13372),(60,13380),(33,13392),(2,13400),(5,13402),(0,13404)]
private def C2022p17 := absTableU 2 52216 C2022p17q
private theorem C2022p17Bound : p1499.wheel.CapTable C2022p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52216 C2022p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p18q : List (ℕ×ℕ) := [(16,13410),(28,13416),(89,13424),(13,13444),(13,13450),(20,13455),(18,13460),(32,13462),(26,13466),(98,13472),(64,13492),(54,13505),(14,13515),(42,13522),(4,13532),(0,13535)]
private def C2022p18 := absTableU 2 52657 C2022p18q
private theorem C2022p18Bound : p1499.wheel.CapTable C2022p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 52657 C2022p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2022p19q : List (ℕ×ℕ) := [(144,13539),(78,13573),(98,13591),(11,13613),(103,13615),(85,13641),(50,13666),(161,13677),(20,13717),(182,13720),(0,13766)]
private def C2022p19 := absTableU 2 53210 C2022p19q
private theorem C2022p19Bound : p1499.wheel.CapTable C2022p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 53210 C2022p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2022 : List (ℕ×ℕ) := ((((C2022p0++C2022p1)++(C2022p2++(C2022p3++C2022p4)))++((C2022p5++C2022p6)++(C2022p7++(C2022p8++C2022p9))))++(((C2022p10++C2022p11)++(C2022p12++(C2022p13++C2022p14)))++((C2022p15++C2022p16)++(C2022p17++(C2022p18++C2022p19)))))
def step2022 := priorityStep (85582886666666666666666779/99840000000000000000000000) (64235766666666666666666751/74880000000000000000000000) 1265493236535000000 267333000000 756900164000000
theorem paid2022 : PrimeHeightJob row job step2022 := by
  have caps : p1499.wheel.CapTable C2022 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2022p0Bound C2022p1Bound) (PhysicalCap.append C2022p2Bound (PhysicalCap.append C2022p3Bound C2022p4Bound))) (PhysicalCap.append (PhysicalCap.append C2022p5Bound C2022p6Bound) (PhysicalCap.append C2022p7Bound (PhysicalCap.append C2022p8Bound C2022p9Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2022p10Bound C2022p11Bound) (PhysicalCap.append C2022p12Bound (PhysicalCap.append C2022p13Bound C2022p14Bound))) (PhysicalCap.append (PhysicalCap.append C2022p15Bound C2022p16Bound) (PhysicalCap.append C2022p17Bound (PhysicalCap.append C2022p18Bound C2022p19Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2022 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2024
private def C2024p0q : List (ℕ×ℕ) := [(81,11514),(83,11532),(25,11549),(47,11553),(57,11571),(2,11582),(28,11584),(57,11591),(28,11603),(11,11609),(25,11613),(25,11620),(46,11625),(3,11639),(28,11640),(0,11649)]
private def C2024p0 := absTableU 2 44673 C2024p0q
private theorem C2024p0Bound : p1499.wheel.CapTable C2024p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44673 C2024p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p1q : List (ℕ×ℕ) := [(24,11655),(48,11658),(7,11665),(11,11667),(30,11669),(41,11677),(25,11688),(21,11691),(4,11697),(11,11699),(11,11703),(7,11706),(18,11710),(55,11713),(25,11727),(0,11731)]
private def C2024p1 := absTableU 2 45251 C2024p1q
private theorem C2024p1Bound : p1499.wheel.CapTable C2024p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45251 C2024p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p2q : List (ℕ×ℕ) := [(2,11732),(2,11733),(33,11734),(62,11744),(7,11757),(6,11759),(13,11761),(22,11765),(49,11770),(17,11779),(10,11782),(17,11783),(19,11787),(16,11793),(5,11798),(0,11800)]
private def C2024p2 := absTableU 2 45606 C2024p2q
private theorem C2024p2Bound : p1499.wheel.CapTable C2024p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45606 C2024p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p3q : List (ℕ×ℕ) := [(19,11801),(5,11809),(29,11813),(27,11819),(2,11824),(50,11826),(1,11832),(2,11833),(6,11834),(16,11837),(2,11840),(17,11842),(23,11848),(11,11852),(26,11855),(0,11858)]
private def C2024p3 := absTableU 2 45907 C2024p3q
private theorem C2024p3Bound : p1499.wheel.CapTable C2024p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45907 C2024p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p4q : List (ℕ×ℕ) := [(17,11860),(8,11866),(23,11870),(2,11874),(31,11876),(14,11887),(29,11888),(2,11898),(4,11900),(22,11902),(10,11905),(11,11907),(4,11912),(24,11914),(4,11918),(0,11920)]
private def C2024p4 := absTableU 2 46162 C2024p4q
private theorem C2024p4Bound : p1499.wheel.CapTable C2024p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46162 C2024p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p5q : List (ℕ×ℕ) := [(20,11922),(8,11925),(4,11929),(0,11932),(14,11933),(0,11936),(3,11937),(2,11939),(5,11940),(14,11943),(2,11945),(12,11946),(34,11949),(2,11957),(0,11958),(0,11959)]
private def C2024p5 := absTableU 2 46390 C2024p5q
private theorem C2024p5Bound : p1499.wheel.CapTable C2024p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46390 C2024p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p6q : List (ℕ×ℕ) := [(1,11960),(2,11961),(9,11962),(40,11966),(8,11972),(3,11974),(8,11976),(3,11977),(16,11979),(20,11983),(1,11985),(21,11986),(1,11990),(6,11991),(1,11993),(0,11994)]
private def C2024p6 := absTableU 2 46531 C2024p6q
private theorem C2024p6Bound : p1499.wheel.CapTable C2024p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46531 C2024p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p7q : List (ℕ×ℕ) := [(0,11996),(6,11997),(5,11999),(1,12002),(15,12003),(25,12008),(0,12014),(2,12015),(8,12016),(4,12017),(0,12019),(28,12020),(7,12023),(3,12024),(8,12025),(0,12028)]
private def C2024p7 := absTableU 2 46697 C2024p7q
private theorem C2024p7Bound : p1499.wheel.CapTable C2024p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46697 C2024p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p8q : List (ℕ×ℕ) := [(1,12031),(12,12033),(1,12034),(33,12035),(23,12042),(13,12047),(0,12049),(1,12050),(0,12051),(1,12052),(1,12053),(6,12055),(21,12057),(3,12061),(4,12063),(0,12066)]
private def C2024p8 := absTableU 2 46846 C2024p8q
private theorem C2024p8Bound : p1499.wheel.CapTable C2024p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46846 C2024p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p9q : List (ℕ×ℕ) := [(0,12067),(1,12068),(5,12069),(10,12072),(14,12076),(3,12077),(5,12078),(2,12079),(16,12080),(4,12082),(16,12084),(0,12085),(6,12087),(21,12089),(2,12096),(0,12098)]
private def C2024p9 := absTableU 2 46983 C2024p9q
private theorem C2024p9Bound : p1499.wheel.CapTable C2024p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46983 C2024p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p10q : List (ℕ×ℕ) := [(3,12099),(4,12100),(2,12101),(26,12104),(0,12106),(1,12107),(2,12108),(9,12110),(2,12112),(16,12113),(3,12114),(19,12116),(4,12121),(17,12122),(1,12126),(0,12127)]
private def C2024p10 := absTableU 2 47106 C2024p10q
private theorem C2024p10Bound : p1499.wheel.CapTable C2024p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47106 C2024p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p11q : List (ℕ×ℕ) := [(12,12131),(7,12134),(17,12136),(4,12142),(3,12144),(28,12145),(4,12147),(4,12148),(15,12150),(35,12152),(0,12163),(7,12164),(18,12166),(7,12169),(11,12172),(0,12175)]
private def C2024p11 := absTableU 2 47253 C2024p11q
private theorem C2024p11Bound : p1499.wheel.CapTable C2024p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47253 C2024p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p12q : List (ℕ×ℕ) := [(1,12178),(8,12179),(10,12181),(22,12185),(17,12186),(1,12190),(11,12191),(8,12192),(17,12197),(6,12202),(3,12205),(3,12206),(7,12207),(4,12211),(16,12212),(0,12213)]
private def C2024p12 := absTableU 2 47446 C2024p12q
private theorem C2024p12Bound : p1499.wheel.CapTable C2024p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47446 C2024p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p13q : List (ℕ×ℕ) := [(33,12214),(33,12220),(9,12231),(5,12234),(14,12235),(11,12238),(7,12240),(32,12241),(2,12246),(2,12247),(3,12249),(4,12251),(14,12252),(2,12255),(9,12257),(0,12259)]
private def C2024p13 := absTableU 2 47596 C2024p13q
private theorem C2024p13Bound : p1499.wheel.CapTable C2024p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47596 C2024p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p14q : List (ℕ×ℕ) := [(9,12260),(40,12262),(20,12272),(9,12276),(15,12280),(10,12283),(51,12289),(2,12295),(12,12297),(6,12300),(6,12303),(3,12307),(3,12308),(4,12309),(3,12312),(0,12313)]
private def C2024p14 := absTableU 2 47802 C2024p14q
private theorem C2024p14Bound : p1499.wheel.CapTable C2024p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 47802 C2024p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p15q : List (ℕ×ℕ) := [(24,12320),(6,12324),(0,12326),(44,12327),(16,12337),(19,12341),(37,12347),(11,12352),(1,12354),(5,12355),(35,12358),(0,12364),(17,12365),(19,12371),(12,12374),(0,12377)]
private def C2024p15 := absTableU 2 48043 C2024p15q
private theorem C2024p15Bound : p1499.wheel.CapTable C2024p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48043 C2024p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p16q : List (ℕ×ℕ) := [(14,12389),(22,12396),(42,12400),(1,12413),(12,12414),(19,12415),(11,12421),(14,12422),(42,12424),(7,12430),(20,12434),(8,12442),(2,12447),(40,12448),(43,12455),(0,12466)]
private def C2024p16 := absTableU 2 48340 C2024p16q
private theorem C2024p16Bound : p1499.wheel.CapTable C2024p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48340 C2024p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p17q : List (ℕ×ℕ) := [(6,12471),(2,12473),(28,12474),(22,12480),(22,12485),(16,12491),(30,12495),(22,12500),(44,12506),(18,12517),(13,12522),(0,12525),(20,12526),(46,12534),(99,12547),(0,12566)]
private def C2024p17 := absTableU 2 48663 C2024p17q
private theorem C2024p17Bound : p1499.wheel.CapTable C2024p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 48663 C2024p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p18q : List (ℕ×ℕ) := [(1,12569),(81,12570),(10,12584),(41,12588),(6,12597),(50,12599),(36,12609),(27,12617),(2,12621),(131,12624),(35,12654),(2,12663),(50,12665),(44,12676),(24,12687),(0,12692)]
private def C2024p18 := absTableU 2 49081 C2024p18q
private theorem C2024p18Bound : p1499.wheel.CapTable C2024p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49081 C2024p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2024p19q : List (ℕ×ℕ) := [(38,12724),(24,12734),(60,12741),(51,12757),(109,12767),(80,12789),(7,12809),(224,12810),(113,12863),(0,12892)]
private def C2024p19 := absTableU 2 49766 C2024p19q
private theorem C2024p19Bound : p1499.wheel.CapTable C2024p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 49766 C2024p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2024 : List (ℕ×ℕ) := ((((C2024p0++C2024p1)++(C2024p2++(C2024p3++C2024p4)))++((C2024p5++C2024p6)++(C2024p7++(C2024p8++C2024p9))))++(((C2024p10++C2024p11)++(C2024p12++(C2024p13++C2024p14)))++((C2024p15++C2024p16)++(C2024p17++(C2024p18++C2024p19)))))
def step2024 := priorityStep (64235766666666666666666751/74880000000000000000000000) (257137473333333333333333671/299520000000000000000000000) 1262905131243000000 266726000000 756327699000000
theorem paid2024 : PrimeHeightJob row job step2024 := by
  have caps : p1499.wheel.CapTable C2024 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2024p0Bound C2024p1Bound) (PhysicalCap.append C2024p2Bound (PhysicalCap.append C2024p3Bound C2024p4Bound))) (PhysicalCap.append (PhysicalCap.append C2024p5Bound C2024p6Bound) (PhysicalCap.append C2024p7Bound (PhysicalCap.append C2024p8Bound C2024p9Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2024p10Bound C2024p11Bound) (PhysicalCap.append C2024p12Bound (PhysicalCap.append C2024p13Bound C2024p14Bound))) (PhysicalCap.append (PhysicalCap.append C2024p15Bound C2024p16Bound) (PhysicalCap.append C2024p17Bound (PhysicalCap.append C2024p18Bound C2024p19Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2024 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2026
private def C2026p0q : List (ℕ×ℕ) := [(56,10785),(70,10801),(6,10816),(77,10818),(5,10833),(55,10834),(2,10851),(27,10853),(24,10858),(14,10866),(45,10870),(1,10881),(26,10883),(19,10888),(5,10894),(0,10895)]
private def C2026p0 := absTableU 2 41655 C2026p0q
private theorem C2026p0Bound : p1499.wheel.CapTable C2026p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41655 C2026p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p1q : List (ℕ×ℕ) := [(10,10903),(6,10906),(5,10907),(28,10911),(34,10917),(1,10924),(10,10925),(3,10926),(44,10928),(10,10935),(3,10941),(31,10942),(10,10947),(14,10950),(7,10957),(0,10960)]
private def C2026p1 := absTableU 2 42130 C2026p1q
private theorem C2026p1Bound : p1499.wheel.CapTable C2026p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42130 C2026p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p2q : List (ℕ×ℕ) := [(6,10962),(40,10965),(35,10972),(2,10976),(0,10977),(21,10978),(3,10983),(32,10985),(14,10991),(0,10997),(10,10998),(12,11002),(32,11005),(19,11011),(6,11016),(0,11017)]
private def C2026p2 := absTableU 2 42378 C2026p2q
private theorem C2026p2Bound : p1499.wheel.CapTable C2026p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42378 C2026p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p3q : List (ℕ×ℕ) := [(30,11018),(7,11026),(5,11028),(20,11031),(16,11036),(1,11041),(12,11043),(21,11046),(2,11050),(9,11052),(1,11055),(11,11056),(14,11058),(7,11061),(1,11062),(0,11063)]
private def C2026p3 := absTableU 2 42630 C2026p3q
private theorem C2026p3Bound : p1499.wheel.CapTable C2026p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42630 C2026p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p4q : List (ℕ×ℕ) := [(0,11065),(8,11066),(23,11069),(11,11072),(1,11074),(23,11075),(6,11080),(8,11083),(4,11085),(11,11086),(3,11090),(4,11091),(23,11093),(4,11098),(13,11099),(0,11101)]
private def C2026p4 := absTableU 2 42810 C2026p4q
private theorem C2026p4Bound : p1499.wheel.CapTable C2026p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42810 C2026p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p5q : List (ℕ×ℕ) := [(23,11105),(19,11108),(5,11110),(6,11114),(5,11117),(13,11118),(5,11119),(0,11120),(12,11121),(1,11125),(2,11126),(29,11128),(11,11135),(1,11140),(0,11142),(0,11143)]
private def C2026p5 := absTableU 2 42976 C2026p5q
private theorem C2026p5Bound : p1499.wheel.CapTable C2026p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42976 C2026p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p6q : List (ℕ×ℕ) := [(4,11144),(17,11145),(20,11148),(3,11150),(5,11152),(7,11153),(6,11155),(4,11158),(20,11160),(12,11161),(1,11164),(8,11165),(6,11166),(1,11167),(19,11168),(0,11175)]
private def C2026p6 := absTableU 2 43138 C2026p6q
private theorem C2026p6Bound : p1499.wheel.CapTable C2026p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43138 C2026p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p7q : List (ℕ×ℕ) := [(0,11180),(4,11181),(2,11182),(28,11184),(10,11190),(17,11193),(11,11195),(1,11197),(26,11198),(11,11204),(7,11205),(12,11209),(7,11212),(0,11213),(10,11214),(0,11218)]
private def C2026p7 := absTableU 2 43302 C2026p7q
private theorem C2026p7Bound : p1499.wheel.CapTable C2026p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43302 C2026p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p8q : List (ℕ×ℕ) := [(19,11219),(8,11221),(10,11222),(4,11226),(3,11228),(2,11229),(0,11231),(1,11232),(8,11233),(2,11235),(4,11237),(24,11240),(7,11244),(7,11246),(1,11247),(0,11248)]
private def C2026p8 := absTableU 2 43466 C2026p8q
private theorem C2026p8Bound : p1499.wheel.CapTable C2026p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43466 C2026p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p9q : List (ℕ×ℕ) := [(1,11250),(1,11251),(19,11252),(0,11258),(1,11259),(9,11261),(2,11263),(14,11264),(1,11267),(30,11268),(1,11270),(18,11271),(8,11275),(1,11277),(3,11278),(0,11280)]
private def C2026p9 := absTableU 2 43596 C2026p9q
private theorem C2026p9Bound : p1499.wheel.CapTable C2026p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43596 C2026p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p10q : List (ℕ×ℕ) := [(4,11284),(0,11286),(2,11287),(6,11288),(9,11291),(11,11294),(0,11298),(14,11299),(13,11302),(8,11303),(3,11304),(12,11306),(15,11308),(21,11310),(3,11312),(0,11313)]
private def C2026p10 := absTableU 2 43747 C2026p10q
private theorem C2026p10Bound : p1499.wheel.CapTable C2026p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43747 C2026p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p11q : List (ℕ×ℕ) := [(1,11316),(1,11317),(1,11318),(2,11319),(2,11321),(1,11323),(17,11324),(1,11329),(21,11330),(3,11333),(2,11334),(15,11335),(2,11341),(0,11344),(8,11345),(0,11348)]
private def C2026p11 := absTableU 2 43894 C2026p11q
private theorem C2026p11Bound : p1499.wheel.CapTable C2026p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43894 C2026p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p12q : List (ℕ×ℕ) := [(4,11349),(9,11352),(22,11354),(2,11358),(2,11360),(5,11361),(8,11362),(7,11365),(1,11367),(12,11368),(9,11370),(13,11371),(0,11373),(1,11374),(4,11375),(0,11377)]
private def C2026p12 := absTableU 2 43996 C2026p12q
private theorem C2026p12Bound : p1499.wheel.CapTable C2026p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43996 C2026p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p13q : List (ℕ×ℕ) := [(3,11380),(2,11382),(1,11383),(0,11384),(13,11385),(14,11386),(23,11390),(5,11395),(0,11396),(2,11397),(14,11398),(34,11399),(11,11409),(5,11412),(30,11414),(0,11422)]
private def C2026p13 := absTableU 2 44121 C2026p13q
private theorem C2026p13Bound : p1499.wheel.CapTable C2026p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44121 C2026p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p14q : List (ℕ×ℕ) := [(14,11424),(1,11425),(11,11426),(5,11431),(2,11433),(0,11434),(2,11435),(10,11436),(6,11439),(19,11443),(0,11444),(11,11445),(17,11449),(12,11452),(6,11456),(0,11459)]
private def C2026p14 := absTableU 2 44299 C2026p14q
private theorem C2026p14Bound : p1499.wheel.CapTable C2026p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44299 C2026p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p15q : List (ℕ×ℕ) := [(25,11460),(5,11466),(18,11467),(9,11472),(1,11473),(34,11474),(5,11478),(1,11480),(6,11481),(13,11483),(5,11484),(12,11487),(1,11490),(2,11491),(3,11492),(0,11494)]
private def C2026p15 := absTableU 2 44432 C2026p15q
private theorem C2026p15Bound : p1499.wheel.CapTable C2026p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44432 C2026p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p16q : List (ℕ×ℕ) := [(25,11500),(23,11502),(10,11506),(1,11509),(6,11510),(2,11512),(1,11514),(19,11516),(0,11520),(8,11521),(17,11523),(2,11528),(33,11529),(2,11533),(4,11536),(0,11538)]
private def C2026p16 := absTableU 2 44600 C2026p16q
private theorem C2026p16Bound : p1499.wheel.CapTable C2026p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44600 C2026p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p17q : List (ℕ×ℕ) := [(2,11541),(6,11542),(66,11544),(5,11553),(1,11555),(7,11557),(4,11558),(3,11561),(7,11562),(1,11564),(24,11565),(0,11572),(23,11573),(38,11577),(10,11589),(0,11590)]
private def C2026p17 := absTableU 2 44788 C2026p17q
private theorem C2026p17Bound : p1499.wheel.CapTable C2026p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 44788 C2026p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p18q : List (ℕ×ℕ) := [(34,11593),(3,11598),(28,11600),(8,11607),(5,11611),(8,11612),(1,11616),(54,11617),(17,11627),(32,11632),(5,11642),(10,11644),(9,11648),(32,11652),(8,11658),(0,11661)]
private def C2026p18 := absTableU 2 45016 C2026p18q
private theorem C2026p18Bound : p1499.wheel.CapTable C2026p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45016 C2026p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p19q : List (ℕ×ℕ) := [(4,11666),(15,11668),(31,11673),(32,11680),(40,11687),(10,11694),(10,11698),(15,11701),(5,11707),(0,11709),(4,11710),(37,11711),(27,11719),(29,11726),(7,11731),(0,11734)]
private def C2026p19 := absTableU 2 45331 C2026p19q
private theorem C2026p19Bound : p1499.wheel.CapTable C2026p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45331 C2026p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p20q : List (ℕ×ℕ) := [(39,11744),(4,11752),(8,11753),(23,11754),(30,11761),(84,11768),(5,11783),(20,11785),(40,11789),(7,11802),(14,11806),(113,11811),(1,11832),(35,11833),(50,11845),(0,11856)]
private def C2026p20 := absTableU 2 45646 C2026p20q
private theorem C2026p20Bound : p1499.wheel.CapTable C2026p20 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 45646 C2026p20q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2026p21q : List (ℕ×ℕ) := [(34,11858),(19,11871),(31,11874),(80,11886),(20,11906),(42,11912),(51,11922),(103,11937),(26,11966),(52,11969),(41,11982),(104,11988),(147,12019),(137,12047),(0,12085)]
private def C2026p21 := absTableU 2 46158 C2026p21q
private theorem C2026p21Bound : p1499.wheel.CapTable C2026p21 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 46158 C2026p21q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2026 : List (ℕ×ℕ) := ((((C2026p0++C2026p1)++(C2026p2++(C2026p3++C2026p4)))++((C2026p5++(C2026p6++C2026p7))++(C2026p8++(C2026p9++C2026p10))))++(((C2026p11++C2026p12)++(C2026p13++(C2026p14++C2026p15)))++((C2026p16++(C2026p17++C2026p18))++(C2026p19++(C2026p20++C2026p21)))))
def step2026 := priorityStep (257137473333333333333333671/299520000000000000000000000) (3299126666666666666666671/3840000000000000000000000) 1259511616401000000 266122000000 755756100000000
theorem paid2026 : PrimeHeightJob row job step2026 := by
  have caps : p1499.wheel.CapTable C2026 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2026p0Bound C2026p1Bound) (PhysicalCap.append C2026p2Bound (PhysicalCap.append C2026p3Bound C2026p4Bound))) (PhysicalCap.append (PhysicalCap.append C2026p5Bound (PhysicalCap.append C2026p6Bound C2026p7Bound)) (PhysicalCap.append C2026p8Bound (PhysicalCap.append C2026p9Bound C2026p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2026p11Bound C2026p12Bound) (PhysicalCap.append C2026p13Bound (PhysicalCap.append C2026p14Bound C2026p15Bound))) (PhysicalCap.append (PhysicalCap.append C2026p16Bound (PhysicalCap.append C2026p17Bound C2026p18Bound)) (PhysicalCap.append C2026p19Bound (PhysicalCap.append C2026p20Bound C2026p21Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2026 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux207LightWAt1900t2302Part7
end
section
namespace ClosedCusp.Aux207LightWAt1900t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At207To208Span6 Aux207WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2028
private def C2028p0q : List (ℕ×ℕ) := [(68,10104),(80,10117),(85,10135),(8,10153),(24,10156),(36,10165),(27,10176),(56,10181),(16,10194),(4,10196),(12,10198),(36,10204),(4,10215),(14,10216),(45,10219),(0,10227)]
private def C2028p0 := absTableU 2 38836 C2028p0q
private theorem C2028p0Bound : p1499.wheel.CapTable C2028p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38836 C2028p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p1q : List (ℕ×ℕ) := [(3,10228),(32,10229),(3,10236),(25,10237),(13,10243),(23,10248),(13,10257),(2,10261),(1,10262),(18,10263),(25,10268),(7,10276),(51,10278),(2,10281),(8,10284),(0,10285)]
private def C2028p1 := absTableU 2 39371 C2028p1q
private theorem C2028p1Bound : p1499.wheel.CapTable C2028p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39371 C2028p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p2q : List (ℕ×ℕ) := [(2,10286),(10,10287),(57,10288),(19,10305),(0,10310),(16,10311),(9,10317),(1,10319),(14,10320),(17,10323),(2,10329),(9,10330),(4,10333),(9,10334),(2,10337),(0,10338)]
private def C2028p2 := absTableU 2 39613 C2028p2q
private theorem C2028p2Bound : p1499.wheel.CapTable C2028p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39613 C2028p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p3q : List (ℕ×ℕ) := [(12,10340),(2,10344),(10,10346),(14,10348),(13,10350),(3,10353),(0,10355),(1,10356),(34,10357),(6,10361),(0,10364),(8,10365),(17,10368),(15,10371),(10,10376),(0,10377)]
private def C2028p3 := absTableU 2 39810 C2028p3q
private theorem C2028p3Bound : p1499.wheel.CapTable C2028p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39810 C2028p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p4q : List (ℕ×ℕ) := [(12,10378),(1,10381),(21,10382),(15,10386),(4,10388),(1,10390),(21,10391),(1,10398),(20,10399),(3,10402),(1,10403),(1,10404),(21,10405),(6,10407),(8,10410),(0,10413)]
private def C2028p4 := absTableU 2 39972 C2028p4q
private theorem C2028p4Bound : p1499.wheel.CapTable C2028p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39972 C2028p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p5q : List (ℕ×ℕ) := [(0,10416),(14,10417),(11,10420),(4,10421),(42,10422),(1,10432),(21,10433),(4,10437),(8,10438),(11,10442),(5,10444),(7,10446),(4,10449),(2,10451),(17,10452),(0,10455)]
private def C2028p5 := absTableU 2 40140 C2028p5q
private theorem C2028p5Bound : p1499.wheel.CapTable C2028p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40140 C2028p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p6q : List (ℕ×ℕ) := [(3,10459),(21,10460),(4,10465),(8,10467),(9,10469),(10,10472),(8,10475),(8,10478),(20,10480),(11,10484),(5,10489),(3,10490),(9,10491),(2,10494),(34,10495),(0,10498)]
private def C2028p6 := absTableU 2 40328 C2028p6q
private theorem C2028p6Bound : p1499.wheel.CapTable C2028p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40328 C2028p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p7q : List (ℕ×ℕ) := [(6,10500),(1,10502),(0,10503),(4,10504),(2,10505),(1,10506),(37,10507),(10,10512),(4,10515),(7,10517),(2,10521),(16,10523),(4,10524),(6,10525),(5,10528),(0,10531)]
private def C2028p7 := absTableU 2 40503 C2028p7q
private theorem C2028p7Bound : p1499.wheel.CapTable C2028p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40503 C2028p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p8q : List (ℕ×ℕ) := [(6,10534),(17,10536),(1,10539),(0,10540),(5,10541),(5,10543),(7,10545),(2,10546),(3,10547),(8,10549),(2,10551),(1,10552),(3,10553),(7,10554),(6,10556),(0,10559)]
private def C2028p8 := absTableU 2 40638 C2028p8q
private theorem C2028p8Bound : p1499.wheel.CapTable C2028p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40638 C2028p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p9q : List (ℕ×ℕ) := [(25,10562),(0,10567),(3,10568),(1,10570),(7,10571),(1,10573),(1,10574),(22,10575),(27,10578),(5,10583),(1,10584),(2,10585),(6,10587),(4,10589),(5,10591),(0,10593)]
private def C2028p9 := absTableU 2 40744 C2028p9q
private theorem C2028p9Bound : p1499.wheel.CapTable C2028p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40744 C2028p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p10q : List (ℕ×ℕ) := [(13,10594),(4,10596),(0,10597),(0,10598),(12,10599),(20,10603),(1,10607),(8,10610),(8,10612),(13,10614),(9,10616),(0,10619),(11,10620),(4,10623),(0,10625),(0,10626)]
private def C2028p10 := absTableU 2 40881 C2028p10q
private theorem C2028p10Bound : p1499.wheel.CapTable C2028p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40881 C2028p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p11q : List (ℕ×ℕ) := [(2,10628),(4,10629),(4,10631),(5,10632),(22,10633),(9,10635),(3,10637),(1,10638),(7,10639),(2,10640),(0,10641),(16,10642),(3,10648),(1,10649),(3,10650),(0,10652)]
private def C2028p11 := absTableU 2 41007 C2028p11q
private theorem C2028p11Bound : p1499.wheel.CapTable C2028p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41007 C2028p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p12q : List (ℕ×ℕ) := [(7,10655),(0,10657),(2,10658),(1,10659),(7,10660),(6,10662),(3,10664),(17,10665),(3,10668),(21,10670),(3,10672),(1,10673),(4,10674),(9,10675),(3,10678),(0,10679)]
private def C2028p12 := absTableU 2 41113 C2028p12q
private theorem C2028p12Bound : p1499.wheel.CapTable C2028p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41113 C2028p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p13q : List (ℕ×ℕ) := [(3,10684),(17,10685),(2,10687),(17,10689),(3,10690),(7,10693),(23,10695),(8,10701),(5,10704),(0,10707),(28,10708),(3,10711),(9,10713),(3,10714),(0,10715),(0,10716)]
private def C2028p13 := absTableU 2 41228 C2028p13q
private theorem C2028p13Bound : p1499.wheel.CapTable C2028p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41228 C2028p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p14q : List (ℕ×ℕ) := [(2,10720),(23,10721),(4,10726),(3,10728),(9,10729),(1,10731),(5,10732),(11,10733),(1,10735),(2,10736),(15,10737),(8,10741),(4,10743),(17,10745),(1,10749),(0,10751)]
private def C2028p14 := absTableU 2 41389 C2028p14q
private theorem C2028p14Bound : p1499.wheel.CapTable C2028p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41389 C2028p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p15q : List (ℕ×ℕ) := [(19,10756),(3,10759),(6,10760),(2,10762),(5,10763),(0,10764),(7,10765),(10,10768),(8,10771),(36,10774),(12,10778),(9,10780),(1,10783),(0,10785),(14,10787),(0,10791)]
private def C2028p15 := absTableU 2 41524 C2028p15q
private theorem C2028p15Bound : p1499.wheel.CapTable C2028p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41524 C2028p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p16q : List (ℕ×ℕ) := [(3,10792),(28,10795),(0,10802),(1,10803),(5,10804),(28,10806),(8,10809),(2,10811),(25,10812),(8,10819),(2,10823),(2,10824),(53,10826),(1,10829),(5,10830),(0,10833)]
private def C2028p16 := absTableU 2 41682 C2028p16q
private theorem C2028p16Bound : p1499.wheel.CapTable C2028p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41682 C2028p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p17q : List (ℕ×ℕ) := [(3,10835),(2,10838),(4,10839),(8,10841),(31,10844),(27,10853),(14,10858),(2,10861),(6,10862),(6,10866),(7,10868),(8,10870),(32,10874),(4,10879),(0,10882),(0,10883)]
private def C2028p17 := absTableU 2 41880 C2028p17q
private theorem C2028p17Bound : p1499.wheel.CapTable C2028p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 41880 C2028p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p18q : List (ℕ×ℕ) := [(3,10885),(11,10887),(1,10888),(23,10889),(2,10895),(0,10897),(19,10898),(9,10902),(14,10905),(62,10909),(3,10922),(1,10924),(10,10925),(18,10926),(31,10931),(0,10936)]
private def C2028p18 := absTableU 2 42060 C2028p18q
private theorem C2028p18Bound : p1499.wheel.CapTable C2028p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42060 C2028p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p19q : List (ℕ×ℕ) := [(37,10937),(23,10945),(7,10951),(6,10957),(17,10959),(23,10962),(57,10968),(16,10975),(10,10982),(1,10983),(1,10984),(33,10985),(2,10992),(25,10995),(18,11003),(0,11007)]
private def C2028p19 := absTableU 2 42283 C2028p19q
private theorem C2028p19Bound : p1499.wheel.CapTable C2028p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42283 C2028p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p20q : List (ℕ×ℕ) := [(14,11016),(12,11019),(4,11021),(25,11023),(12,11032),(25,11035),(31,11044),(16,11049),(42,11056),(22,11064),(12,11070),(26,11072),(23,11078),(23,11084),(41,11091),(0,11100)]
private def C2028p20 := absTableU 2 42618 C2028p20q
private theorem C2028p20Bound : p1499.wheel.CapTable C2028p20 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42618 C2028p20q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p21q : List (ℕ×ℕ) := [(62,11105),(33,11118),(11,11125),(34,11131),(55,11140),(23,11149),(80,11155),(3,11172),(2,11174),(100,11176),(43,11201),(67,11211),(19,11225),(92,11233),(113,11256),(0,11281)]
private def C2028p21 := absTableU 2 42976 C2028p21q
private theorem C2028p21Bound : p1499.wheel.CapTable C2028p21 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 42976 C2028p21q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2028p22q : List (ℕ×ℕ) := [(0,11311)]
private def C2028p22 := absTableU 2 43868 C2028p22q
private theorem C2028p22Bound : p1499.wheel.CapTable C2028p22 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 43868 C2028p22q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2028 : List (ℕ×ℕ) := ((((C2028p0++C2028p1)++(C2028p2++(C2028p3++C2028p4)))++((C2028p5++(C2028p6++C2028p7))++(C2028p8++(C2028p9++C2028p10))))++(((C2028p11++(C2028p12++C2028p13))++(C2028p14++(C2028p15++C2028p16)))++((C2028p17++(C2028p18++C2028p19))++(C2028p20++(C2028p21++C2028p22)))))
def step2028 := priorityStep (3299126666666666666666671/3840000000000000000000000) (51505257333333333333333401/59904000000000000000000000) 1256279994954000000 265519000000 755185364000000
theorem paid2028 : PrimeHeightJob row job step2028 := by
  have caps : p1499.wheel.CapTable C2028 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2028p0Bound C2028p1Bound) (PhysicalCap.append C2028p2Bound (PhysicalCap.append C2028p3Bound C2028p4Bound))) (PhysicalCap.append (PhysicalCap.append C2028p5Bound (PhysicalCap.append C2028p6Bound C2028p7Bound)) (PhysicalCap.append C2028p8Bound (PhysicalCap.append C2028p9Bound C2028p10Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2028p11Bound (PhysicalCap.append C2028p12Bound C2028p13Bound)) (PhysicalCap.append C2028p14Bound (PhysicalCap.append C2028p15Bound C2028p16Bound))) (PhysicalCap.append (PhysicalCap.append C2028p17Bound (PhysicalCap.append C2028p18Bound C2028p19Bound)) (PhysicalCap.append C2028p20Bound (PhysicalCap.append C2028p21Bound C2028p22Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2028 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2030
private def C2030p0q : List (ℕ×ℕ) := [(70,9472),(37,9488),(22,9500),(38,9506),(34,9513),(20,9522),(2,9529),(45,9530),(1,9541),(7,9542),(44,9545),(4,9554),(12,9556),(25,9560),(3,9567),(0,9569)]
private def C2030p0 := absTableU 2 36229 C2030p0q
private theorem C2030p0Bound : p1499.wheel.CapTable C2030p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36229 C2030p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p1q : List (ℕ×ℕ) := [(2,9576),(12,9577),(8,9579),(34,9581),(17,9586),(3,9591),(25,9594),(9,9598),(36,9600),(1,9609),(7,9610),(11,9611),(2,9614),(26,9615),(2,9622),(0,9623)]
private def C2030p1 := absTableU 2 36633 C2030p1q
private theorem C2030p1Bound : p1499.wheel.CapTable C2030p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36633 C2030p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p2q : List (ℕ×ℕ) := [(5,9625),(4,9628),(9,9632),(19,9634),(7,9637),(6,9640),(18,9643),(6,9647),(1,9650),(6,9651),(7,9652),(23,9653),(9,9657),(7,9659),(14,9663),(0,9665)]
private def C2030p2 := absTableU 2 36865 C2030p2q
private theorem C2030p2Bound : p1499.wheel.CapTable C2030p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36865 C2030p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p3q : List (ℕ×ℕ) := [(5,9668),(6,9669),(7,9672),(1,9674),(20,9676),(2,9683),(3,9684),(7,9686),(27,9687),(4,9690),(12,9693),(7,9697),(7,9699),(8,9701),(19,9705),(0,9706)]
private def C2030p3 := absTableU 2 37045 C2030p3q
private theorem C2030p3Bound : p1499.wheel.CapTable C2030p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37045 C2030p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p4q : List (ℕ×ℕ) := [(16,9707),(2,9710),(0,9711),(4,9712),(3,9713),(29,9715),(1,9721),(41,9723),(3,9729),(7,9731),(11,9732),(4,9734),(24,9735),(2,9741),(0,9742),(0,9743)]
private def C2030p4 := absTableU 2 37198 C2030p4q
private theorem C2030p4Bound : p1499.wheel.CapTable C2030p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37198 C2030p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p5q : List (ℕ×ℕ) := [(14,9748),(1,9751),(14,9752),(3,9757),(19,9758),(38,9763),(1,9773),(1,9774),(25,9775),(6,9780),(4,9781),(16,9783),(2,9787),(4,9788),(4,9789),(0,9792)]
private def C2030p5 := absTableU 2 37396 C2030p5q
private theorem C2030p5Bound : p1499.wheel.CapTable C2030p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37396 C2030p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p6q : List (ℕ×ℕ) := [(9,9793),(0,9795),(4,9797),(8,9799),(23,9802),(9,9806),(7,9808),(22,9811),(1,9816),(10,9817),(1,9819),(6,9820),(0,9821),(12,9822),(3,9825),(0,9826)]
private def C2030p6 := absTableU 2 37565 C2030p6q
private theorem C2030p6Bound : p1499.wheel.CapTable C2030p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37565 C2030p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p7q : List (ℕ×ℕ) := [(1,9827),(12,9829),(13,9831),(5,9833),(23,9834),(4,9835),(0,9836),(23,9837),(0,9844),(1,9845),(7,9846),(3,9848),(5,9849),(16,9853),(3,9857),(0,9859)]
private def C2030p7 := absTableU 2 37696 C2030p7q
private theorem C2030p7Bound : p1499.wheel.CapTable C2030p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37696 C2030p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p8q : List (ℕ×ℕ) := [(25,9860),(3,9865),(10,9866),(2,9868),(2,9870),(4,9872),(7,9874),(10,9876),(10,9880),(1,9882),(8,9883),(28,9885),(5,9891),(0,9894),(5,9895),(0,9897)]
private def C2030p8 := absTableU 2 37846 C2030p8q
private theorem C2030p8Bound : p1499.wheel.CapTable C2030p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37846 C2030p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p9q : List (ℕ×ℕ) := [(25,9899),(0,9903),(8,9904),(19,9906),(0,9911),(2,9912),(2,9914),(5,9915),(3,9917),(1,9918),(1,9919),(14,9920),(6,9921),(13,9923),(4,9925),(0,9926)]
private def C2030p9 := absTableU 2 37984 C2030p9q
private theorem C2030p9Bound : p1499.wheel.CapTable C2030p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37984 C2030p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p10q : List (ℕ×ℕ) := [(10,9933),(2,9935),(8,9936),(4,9938),(18,9939),(5,9941),(21,9945),(7,9947),(7,9951),(4,9953),(4,9954),(8,9956),(2,9957),(2,9959),(13,9960),(0,9963)]
private def C2030p10 := absTableU 2 38125 C2030p10q
private theorem C2030p10Bound : p1499.wheel.CapTable C2030p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38125 C2030p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p11q : List (ℕ×ℕ) := [(18,9964),(9,9967),(2,9969),(18,9970),(2,9973),(10,9975),(6,9978),(4,9980),(6,9983),(15,9984),(11,9987),(14,9991),(1,9997),(2,9998),(6,9999),(0,10000)]
private def C2030p11 := absTableU 2 38256 C2030p11q
private theorem C2030p11Bound : p1499.wheel.CapTable C2030p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38256 C2030p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p12q : List (ℕ×ℕ) := [(8,10001),(29,10004),(2,10008),(0,10009),(7,10010),(12,10013),(3,10015),(1,10016),(9,10017),(10,10020),(26,10024),(0,10031),(1,10032),(11,10033),(7,10034),(0,10035)]
private def C2030p12 := absTableU 2 38397 C2030p12q
private theorem C2030p12Bound : p1499.wheel.CapTable C2030p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38397 C2030p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p13q : List (ℕ×ℕ) := [(13,10037),(20,10041),(3,10045),(8,10046),(1,10048),(5,10049),(2,10051),(45,10052),(4,10058),(7,10060),(6,10062),(0,10064),(7,10065),(3,10067),(7,10069),(0,10071)]
private def C2030p13 := absTableU 2 38545 C2030p13q
private theorem C2030p13Bound : p1499.wheel.CapTable C2030p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38545 C2030p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p14q : List (ℕ×ℕ) := [(2,10079),(7,10080),(16,10081),(9,10085),(10,10087),(9,10088),(37,10091),(3,10095),(3,10097),(32,10099),(7,10106),(21,10107),(6,10111),(2,10113),(0,10115),(0,10116)]
private def C2030p14 := absTableU 2 38720 C2030p14q
private theorem C2030p14Bound : p1499.wheel.CapTable C2030p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38720 C2030p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p15q : List (ℕ×ℕ) := [(16,10117),(18,10121),(38,10127),(5,10134),(66,10135),(25,10147),(1,10155),(8,10156),(5,10158),(14,10162),(24,10167),(1,10173),(14,10174),(17,10179),(1,10181),(0,10182)]
private def C2030p15 := absTableU 2 38905 C2030p15q
private theorem C2030p15Bound : p1499.wheel.CapTable C2030p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 38905 C2030p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p16q : List (ℕ×ℕ) := [(17,10187),(49,10190),(20,10199),(9,10209),(9,10212),(6,10214),(49,10216),(22,10223),(23,10230),(9,10234),(22,10237),(24,10242),(23,10249),(0,10258),(25,10259),(0,10266)]
private def C2030p16 := absTableU 2 39189 C2030p16q
private theorem C2030p16Bound : p1499.wheel.CapTable C2030p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39189 C2030p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p17q : List (ℕ×ℕ) := [(24,10267),(9,10275),(51,10278),(89,10281),(0,10306),(3,10307),(12,10308),(5,10312),(8,10313),(26,10317),(3,10323),(112,10326),(5,10354),(17,10357),(18,10360),(0,10363)]
private def C2030p17 := absTableU 2 39513 C2030p17q
private theorem C2030p17Bound : p1499.wheel.CapTable C2030p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39513 C2030p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p18q : List (ℕ×ℕ) := [(26,10365),(28,10371),(81,10378),(5,10398),(24,10400),(32,10405),(21,10412),(83,10416),(45,10435),(11,10445),(74,10450),(25,10467),(126,10474),(25,10502),(88,10508),(0,10532)]
private def C2030p18 := absTableU 2 39916 C2030p18q
private theorem C2030p18Bound : p1499.wheel.CapTable C2030p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 39916 C2030p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2030p19q : List (ℕ×ℕ) := [(13,10561),(12,10564),(134,10565),(0,10596)]
private def C2030p19 := absTableU 2 40732 C2030p19q
private theorem C2030p19Bound : p1499.wheel.CapTable C2030p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 40732 C2030p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2030 : List (ℕ×ℕ) := ((((C2030p0++C2030p1)++(C2030p2++(C2030p3++C2030p4)))++((C2030p5++C2030p6)++(C2030p7++(C2030p8++C2030p9))))++(((C2030p10++C2030p11)++(C2030p12++(C2030p13++C2030p14)))++((C2030p15++C2030p16)++(C2030p17++(C2030p18++C2030p19)))))
def step2030 := priorityStep (51505257333333333333333401/59904000000000000000000000) (32215086666666666666666709/37440000000000000000000000) 1253732917085000000 264918000000 754615490000000
theorem paid2030 : PrimeHeightJob row job step2030 := by
  have caps : p1499.wheel.CapTable C2030 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2030p0Bound C2030p1Bound) (PhysicalCap.append C2030p2Bound (PhysicalCap.append C2030p3Bound C2030p4Bound))) (PhysicalCap.append (PhysicalCap.append C2030p5Bound C2030p6Bound) (PhysicalCap.append C2030p7Bound (PhysicalCap.append C2030p8Bound C2030p9Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2030p10Bound C2030p11Bound) (PhysicalCap.append C2030p12Bound (PhysicalCap.append C2030p13Bound C2030p14Bound))) (PhysicalCap.append (PhysicalCap.append C2030p15Bound C2030p16Bound) (PhysicalCap.append C2030p17Bound (PhysicalCap.append C2030p18Bound C2030p19Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2030 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2032
private def C2032p0q : List (ℕ×ℕ) := [(89,8878),(47,8893),(33,8906),(28,8917),(11,8927),(17,8932),(33,8938),(2,8943),(20,8944),(26,8954),(1,8958),(1,8959),(20,8960),(6,8969),(38,8971),(0,8975)]
private def C2032p0 := absTableU 2 33780 C2032p0q
private theorem C2032p0Bound : p1499.wheel.CapTable C2032p0 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 33780 C2032p0q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p1q : List (ℕ×ℕ) := [(15,8979),(3,8983),(17,8985),(5,8987),(9,8991),(21,8996),(16,9003),(12,9005),(3,9010),(5,9012),(22,9013),(16,9015),(28,9017),(4,9024),(0,9026),(0,9027)]
private def C2032p1 := absTableU 2 34192 C2032p1q
private theorem C2032p1Bound : p1499.wheel.CapTable C2032p1 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34192 C2032p1q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p2q : List (ℕ×ℕ) := [(41,9029),(1,9039),(4,9040),(1,9041),(2,9042),(27,9045),(14,9049),(1,9051),(20,9052),(5,9056),(14,9059),(17,9063),(8,9066),(11,9071),(2,9073),(0,9075)]
private def C2032p2 := absTableU 2 34392 C2032p2q
private theorem C2032p2Bound : p1499.wheel.CapTable C2032p2 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34392 C2032p2q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p3q : List (ℕ×ℕ) := [(5,9077),(1,9079),(15,9080),(28,9082),(4,9085),(11,9086),(3,9091),(15,9092),(3,9095),(1,9097),(2,9098),(6,9099),(34,9102),(6,9107),(0,9111),(0,9112)]
private def C2032p3 := absTableU 2 34584 C2032p3q
private theorem C2032p3Bound : p1499.wheel.CapTable C2032p3 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34584 C2032p3q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p4q : List (ℕ×ℕ) := [(3,9114),(9,9116),(9,9119),(35,9122),(4,9124),(1,9127),(1,9128),(8,9129),(2,9132),(6,9133),(12,9136),(3,9139),(2,9141),(0,9142),(4,9143),(0,9145)]
private def C2032p4 := absTableU 2 34737 C2032p4q
private theorem C2032p4Bound : p1499.wheel.CapTable C2032p4 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34737 C2032p4q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p5q : List (ℕ×ℕ) := [(5,9146),(5,9149),(5,9150),(1,9152),(2,9153),(2,9154),(5,9155),(29,9158),(6,9160),(4,9163),(0,9165),(10,9166),(12,9167),(10,9170),(3,9172),(0,9173)]
private def C2032p5 := absTableU 2 34876 C2032p5q
private theorem C2032p5Bound : p1499.wheel.CapTable C2032p5 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34876 C2032p5q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p6q : List (ℕ×ℕ) := [(9,9174),(1,9176),(2,9177),(4,9178),(3,9180),(11,9182),(9,9185),(4,9188),(32,9190),(3,9193),(2,9194),(1,9195),(3,9196),(1,9197),(3,9198),(0,9201)]
private def C2032p6 := absTableU 2 34992 C2032p6q
private theorem C2032p6Bound : p1499.wheel.CapTable C2032p6 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 34992 C2032p6q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p7q : List (ℕ×ℕ) := [(4,9202),(12,9204),(7,9205),(7,9206),(9,9210),(0,9212),(2,9213),(1,9214),(31,9215),(1,9219),(0,9220),(1,9221),(11,9222),(4,9223),(8,9224),(0,9226)]
private def C2032p7 := absTableU 2 35101 C2032p7q
private theorem C2032p7Bound : p1499.wheel.CapTable C2032p7 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35101 C2032p7q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p8q : List (ℕ×ℕ) := [(10,9228),(5,9229),(1,9230),(9,9231),(4,9233),(15,9236),(6,9242),(1,9244),(5,9245),(1,9246),(39,9247),(0,9251),(1,9252),(5,9253),(15,9254),(0,9256)]
private def C2032p8 := absTableU 2 35221 C2032p8q
private theorem C2032p8Bound : p1499.wheel.CapTable C2032p8 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35221 C2032p8q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p9q : List (ℕ×ℕ) := [(2,9262),(1,9264),(0,9265),(4,9267),(1,9268),(7,9270),(1,9272),(0,9273),(1,9274),(23,9275),(0,9277),(4,9278),(4,9280),(9,9281),(11,9283),(0,9284)]
private def C2032p9 := absTableU 2 35365 C2032p9q
private theorem C2032p9Bound : p1499.wheel.CapTable C2032p9 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35365 C2032p9q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p10q : List (ℕ×ℕ) := [(5,9286),(1,9287),(1,9288),(2,9289),(39,9290),(6,9293),(12,9294),(4,9298),(1,9299),(0,9300),(1,9301),(6,9302),(2,9303),(17,9304),(10,9306),(0,9308)]
private def C2032p10 := absTableU 2 35455 C2032p10q
private theorem C2032p10Bound : p1499.wheel.CapTable C2032p10 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35455 C2032p10q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p11q : List (ℕ×ℕ) := [(1,9309),(17,9310),(20,9319),(10,9321),(1,9322),(5,9323),(13,9325),(4,9328),(25,9330),(1,9335),(14,9336),(11,9338),(2,9342),(11,9344),(5,9347),(0,9349)]
private def C2032p11 := absTableU 2 35581 C2032p11q
private theorem C2032p11Bound : p1499.wheel.CapTable C2032p11 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35581 C2032p11q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p12q : List (ℕ×ℕ) := [(5,9350),(1,9353),(15,9355),(8,9359),(35,9361),(0,9367),(11,9368),(1,9371),(5,9372),(0,9374),(7,9375),(8,9377),(17,9378),(6,9382),(2,9385),(0,9387)]
private def C2032p12 := absTableU 2 35739 C2032p12q
private theorem C2032p12Bound : p1499.wheel.CapTable C2032p12 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35739 C2032p12q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p13q : List (ℕ×ℕ) := [(13,9392),(11,9398),(1,9400),(8,9401),(14,9402),(0,9405),(1,9407),(17,9408),(6,9409),(4,9411),(1,9412),(17,9413),(9,9418),(14,9422),(9,9425),(0,9428)]
private def C2032p13 := absTableU 2 35888 C2032p13q
private theorem C2032p13Bound : p1499.wheel.CapTable C2032p13 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 35888 C2032p13q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p14q : List (ℕ×ℕ) := [(0,9429),(53,9430),(4,9437),(0,9438),(0,9439),(0,9440),(5,9441),(3,9442),(53,9443),(11,9454),(22,9457),(8,9461),(2,9464),(15,9465),(37,9468),(0,9478)]
private def C2032p14 := absTableU 2 36030 C2032p14q
private theorem C2032p14Bound : p1499.wheel.CapTable C2032p14 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36030 C2032p14q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p15q : List (ℕ×ℕ) := [(12,9479),(1,9482),(10,9485),(6,9487),(20,9488),(5,9493),(15,9496),(41,9501),(4,9508),(9,9509),(5,9513),(19,9516),(9,9520),(1,9523),(32,9525),(0,9531)]
private def C2032p15 := absTableU 2 36267 C2032p15q
private theorem C2032p15Bound : p1499.wheel.CapTable C2032p15 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36267 C2032p15q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p16q : List (ℕ×ℕ) := [(5,9533),(29,9537),(1,9544),(47,9545),(14,9555),(9,9560),(3,9561),(4,9564),(8,9565),(3,9568),(11,9570),(4,9572),(30,9574),(41,9581),(1,9588),(0,9589)]
private def C2032p16 := absTableU 2 36477 C2032p16q
private theorem C2032p16Bound : p1499.wheel.CapTable C2032p16 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36477 C2032p16q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p17q : List (ℕ×ℕ) := [(12,9598),(1,9601),(27,9602),(25,9607),(2,9614),(12,9615),(8,9617),(27,9619),(9,9624),(24,9629),(16,9635),(2,9641),(47,9642),(23,9654),(14,9658),(0,9662)]
private def C2032p17 := absTableU 2 36741 C2032p17q
private theorem C2032p17Bound : p1499.wheel.CapTable C2032p17 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 36741 C2032p17q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p18q : List (ℕ×ℕ) := [(1,9667),(19,9668),(26,9673),(3,9684),(7,9686),(11,9687),(102,9688),(4,9712),(0,9713),(20,9714),(51,9717),(3,9727),(23,9729),(51,9734),(71,9747),(0,9762)]
private def C2032p18 := absTableU 2 37043 C2032p18q
private theorem C2032p18Bound : p1499.wheel.CapTable C2032p18 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37043 C2032p18q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
private def C2032p19q : List (ℕ×ℕ) := [(12,9763),(29,9769),(49,9775),(22,9785),(93,9794),(14,9818),(18,9821),(51,9827),(147,9835),(16,9873),(208,9879),(0,9931)]
private def C2032p19 := absTableU 2 37452 C2032p19q
private theorem C2032p19Bound : p1499.wheel.CapTable C2032p19 := QuotientTable.certify_fast p1499 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book1499 37452 C2032p19q QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered1499 (by decide +kernel)
def C2032 : List (ℕ×ℕ) := ((((C2032p0++C2032p1)++(C2032p2++(C2032p3++C2032p4)))++((C2032p5++C2032p6)++(C2032p7++(C2032p8++C2032p9))))++(((C2032p10++C2032p11)++(C2032p12++(C2032p13++C2032p14)))++((C2032p15++C2032p16)++(C2032p17++(C2032p18++C2032p19)))))
def step2032 := priorityStep (32215086666666666666666709/37440000000000000000000000) (28657233333333333333333371/33280000000000000000000000) 1251154931457000000 264319000000 754046474000000
theorem paid2032 : PrimeHeightJob row job step2032 := by
  have caps : p1499.wheel.CapTable C2032 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2032p0Bound C2032p1Bound) (PhysicalCap.append C2032p2Bound (PhysicalCap.append C2032p3Bound C2032p4Bound))) (PhysicalCap.append (PhysicalCap.append C2032p5Bound C2032p6Bound) (PhysicalCap.append C2032p7Bound (PhysicalCap.append C2032p8Bound C2032p9Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2032p10Bound C2032p11Bound) (PhysicalCap.append C2032p12Bound (PhysicalCap.append C2032p13Bound C2032p14Bound))) (PhysicalCap.append (PhysicalCap.append C2032p15Bound C2032p16Bound) (PhysicalCap.append C2032p17Bound (PhysicalCap.append C2032p18Bound C2032p19Bound)))))
  exact RowWheel.cap_paid (domain:=p1499.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2032 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2034
private def C2034p0q : List (ℕ×ℕ) := [(68,8319),(40,8335),(35,8343),(32,8354),(22,8362),(33,8368),(25,8374),(7,8380),(31,8384),(17,8392),(27,8396),(22,8402),(35,8408),(2,8417),(8,8420),(0,8422)]
private def C2034p0 := absTableU 2 31516 C2034p0q
private theorem C2034p0Bound : p113.wheel.CapTable C2034p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31516 C2034p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p1q : List (ℕ×ℕ) := [(1,8425),(25,8426),(28,8433),(2,8441),(3,8442),(3,8444),(1,8445),(17,8446),(24,8451),(14,8456),(1,8458),(36,8459),(4,8464),(0,8465),(1,8467),(0,8468)]
private def C2034p1 := absTableU 2 31943 C2034p1q
private theorem C2034p1Bound : p113.wheel.CapTable C2034p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31943 C2034p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p2q : List (ℕ×ℕ) := [(42,8470),(2,8477),(22,8479),(7,8484),(10,8486),(1,8490),(4,8491),(7,8492),(1,8494),(31,8495),(0,8505),(2,8506),(23,8507),(16,8511),(6,8515),(0,8517)]
private def C2034p2 := absTableU 2 32133 C2034p2q
private theorem C2034p2Bound : p113.wheel.CapTable C2034p2 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32133 C2034p2q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p3q : List (ℕ×ℕ) := [(22,8519),(7,8522),(15,8526),(0,8527),(2,8528),(24,8530),(9,8539),(2,8542),(6,8543),(3,8545),(8,8546),(1,8548),(7,8549),(16,8551),(4,8556),(0,8557)]
private def C2034p3 := absTableU 2 32327 C2034p3q
private theorem C2034p3Bound : p113.wheel.CapTable C2034p3 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32327 C2034p3q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p4q : List (ℕ×ℕ) := [(0,8558),(1,8559),(3,8561),(13,8562),(13,8563),(4,8567),(11,8568),(2,8569),(1,8571),(3,8572),(29,8574),(11,8576),(2,8578),(10,8580),(0,8582),(0,8583)]
private def C2034p4 := absTableU 2 32475 C2034p4q
private theorem C2034p4Bound : p113.wheel.CapTable C2034p4 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32475 C2034p4q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p5q : List (ℕ×ℕ) := [(5,8584),(7,8585),(1,8588),(10,8590),(1,8592),(18,8594),(1,8598),(5,8600),(5,8603),(0,8605),(7,8606),(0,8609),(8,8610),(16,8612),(4,8614),(0,8615)]
private def C2034p5 := absTableU 2 32599 C2034p5q
private theorem C2034p5Bound : p113.wheel.CapTable C2034p5 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32599 C2034p5q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p6q : List (ℕ×ℕ) := [(17,8617),(1,8620),(2,8621),(2,8622),(3,8623),(11,8625),(2,8626),(2,8627),(25,8628),(2,8632),(0,8633),(4,8634),(0,8635),(10,8636),(0,8638),(0,8639)]
private def C2034p6 := absTableU 2 32713 C2034p6q
private theorem C2034p6Bound : p113.wheel.CapTable C2034p6 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32713 C2034p6q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p7q : List (ℕ×ℕ) := [(8,8640),(1,8643),(0,8644),(2,8645),(5,8646),(1,8647),(29,8648),(4,8651),(1,8653),(6,8654),(5,8655),(10,8657),(1,8659),(6,8660),(4,8663),(0,8665)]
private def C2034p7 := absTableU 2 32815 C2034p7q
private theorem C2034p7Bound : p113.wheel.CapTable C2034p7 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32815 C2034p7q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p8q : List (ℕ×ℕ) := [(18,8666),(3,8667),(18,8668),(4,8670),(2,8672),(9,8673),(3,8675),(33,8676),(2,8679),(6,8681),(5,8683),(8,8684),(4,8686),(0,8688),(6,8689),(0,8691)]
private def C2034p8 := absTableU 2 32914 C2034p8q
private theorem C2034p8Bound : p113.wheel.CapTable C2034p8 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32914 C2034p8q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p9q : List (ℕ×ℕ) := [(1,8693),(2,8694),(14,8695),(0,8697),(2,8698),(5,8700),(4,8702),(0,8704),(3,8705),(34,8706),(1,8711),(2,8712),(3,8713),(1,8714),(5,8715),(0,8718)]
private def C2034p9 := absTableU 2 33055 C2034p9q
private theorem C2034p9Bound : p113.wheel.CapTable C2034p9 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33055 C2034p9q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p10q : List (ℕ×ℕ) := [(19,8720),(11,8723),(4,8725),(22,8726),(16,8732),(4,8735),(1,8737),(4,8738),(0,8739),(0,8740),(7,8741),(12,8743),(8,8747),(1,8748),(8,8750),(0,8753)]
private def C2034p10 := absTableU 2 33166 C2034p10q
private theorem C2034p10Bound : p113.wheel.CapTable C2034p10 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33166 C2034p10q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p11q : List (ℕ×ℕ) := [(38,8754),(1,8761),(5,8762),(1,8763),(7,8764),(1,8768),(2,8769),(34,8771),(1,8775),(23,8776),(1,8779),(2,8780),(5,8781),(12,8783),(1,8788),(0,8789)]
private def C2034p11 := absTableU 2 33301 C2034p11q
private theorem C2034p11Bound : p113.wheel.CapTable C2034p11 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33301 C2034p11q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p12q : List (ℕ×ℕ) := [(19,8791),(18,8797),(4,8802),(1,8803),(27,8804),(11,8812),(6,8815),(2,8816),(9,8817),(2,8820),(6,8821),(10,8824),(1,8827),(14,8828),(0,8832),(0,8834)]
private def C2034p12 := absTableU 2 33459 C2034p12q
private theorem C2034p12Bound : p113.wheel.CapTable C2034p12 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33459 C2034p12q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p13q : List (ℕ×ℕ) := [(2,8838),(21,8840),(3,8843),(5,8844),(1,8847),(9,8848),(13,8851),(12,8853),(2,8857),(2,8859),(13,8860),(4,8861),(31,8863),(2,8869),(2,8871),(0,8872)]
private def C2034p13 := absTableU 2 33616 C2034p13q
private theorem C2034p13Bound : p113.wheel.CapTable C2034p13 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33616 C2034p13q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p14q : List (ℕ×ℕ) := [(16,8874),(2,8877),(15,8878),(13,8882),(5,8883),(28,8884),(3,8891),(20,8892),(12,8893),(19,8897),(17,8902),(17,8910),(2,8912),(2,8913),(2,8914),(0,8917)]
private def C2034p14 := absTableU 2 33760 C2034p14q
private theorem C2034p14Bound : p113.wheel.CapTable C2034p14 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33760 C2034p14q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p15q : List (ℕ×ℕ) := [(10,8918),(0,8922),(18,8923),(7,8929),(10,8932),(8,8934),(12,8939),(10,8940),(9,8942),(8,8943),(11,8947),(16,8952),(16,8955),(5,8960),(3,8961),(0,8963)]
private def C2034p15 := absTableU 2 33952 C2034p15q
private theorem C2034p15Bound : p113.wheel.CapTable C2034p15 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33952 C2034p15q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p16q : List (ℕ×ℕ) := [(4,8966),(7,8969),(29,8972),(45,8974),(2,8982),(7,8983),(16,8986),(3,8989),(0,8993),(48,8994),(2,9007),(17,9008),(27,9014),(13,9017),(0,9019),(0,9020)]
private def C2034p16 := absTableU 2 34116 C2034p16q
private theorem C2034p16Bound : p113.wheel.CapTable C2034p16 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34116 C2034p16q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p17q : List (ℕ×ℕ) := [(5,9022),(16,9024),(9,9028),(4,9031),(64,9033),(6,9048),(18,9049),(22,9052),(0,9057),(2,9058),(8,9059),(46,9063),(2,9074),(16,9076),(10,9081),(0,9082)]
private def C2034p17 := absTableU 2 34360 C2034p17q
private theorem C2034p17Bound : p113.wheel.CapTable C2034p17 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34360 C2034p17q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p18q : List (ℕ×ℕ) := [(8,9087),(28,9090),(4,9099),(14,9101),(32,9106),(12,9113),(9,9119),(41,9121),(46,9126),(30,9142),(11,9146),(1,9150),(11,9151),(45,9155),(76,9165),(0,9185)]
private def C2034p18 := absTableU 2 34642 C2034p18q
private theorem C2034p18Bound : p113.wheel.CapTable C2034p18 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 34642 C2034p18q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2034p19q : List (ℕ×ℕ) := [(14,9186),(32,9191),(12,9194),(13,9198),(81,9204),(52,9222),(35,9232),(90,9245),(56,9264),(114,9283),(0,9304)]
private def C2034p19 := absTableU 2 35028 C2034p19q
private theorem C2034p19Bound : p113.wheel.CapTable C2034p19 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 35028 C2034p19q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2034 : List (ℕ×ℕ) := ((((C2034p0++C2034p1)++(C2034p2++(C2034p3++C2034p4)))++((C2034p5++C2034p6)++(C2034p7++(C2034p8++C2034p9))))++(((C2034p10++C2034p11)++(C2034p12++(C2034p13++C2034p14)))++((C2034p15++C2034p16)++(C2034p17++(C2034p18++C2034p19)))))
def step2034 := priorityStep (28657233333333333333333371/33280000000000000000000000) (129054753333333333333333503/149760000000000000000000000) 1247704770484000000 263722000000 753478317000000
theorem paid2034 : PrimeHeightJob row job step2034 := by
  have caps : p113.wheel.CapTable C2034 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2034p0Bound C2034p1Bound) (PhysicalCap.append C2034p2Bound (PhysicalCap.append C2034p3Bound C2034p4Bound))) (PhysicalCap.append (PhysicalCap.append C2034p5Bound C2034p6Bound) (PhysicalCap.append C2034p7Bound (PhysicalCap.append C2034p8Bound C2034p9Bound)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2034p10Bound C2034p11Bound) (PhysicalCap.append C2034p12Bound (PhysicalCap.append C2034p13Bound C2034p14Bound))) (PhysicalCap.append (PhysicalCap.append C2034p15Bound C2034p16Bound) (PhysicalCap.append C2034p17Bound (PhysicalCap.append C2034p18Bound C2034p19Bound)))))
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2034 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2036
private def C2036p0q : List (ℕ×ℕ) := [(68,7795),(23,7807),(37,7818),(15,7825),(63,7829),(2,7841),(3,7842),(65,7844),(19,7858),(1,7863),(49,7864),(11,7878),(22,7881),(7,7885),(2,7887),(0,7888)]
private def C2036p0 := absTableU 2 29374 C2036p0q
private theorem C2036p0Bound : p113.wheel.CapTable C2036p0 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29374 C2036p0q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p1q : List (ℕ×ℕ) := [(0,7897),(36,7898),(14,7904),(2,7909),(13,7910),(1,7914),(7,7915),(19,7917),(5,7922),(56,7925),(3,7933),(24,7934),(0,7938),(3,7939),(43,7940),(0,7951)]
private def C2036p1 := absTableU 2 29805 C2036p1q
private theorem C2036p1Bound : p113.wheel.CapTable C2036p1 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29805 C2036p1q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p2q : List (ℕ×ℕ) := [(6,7956),(3,7959),(3,7961),(29,7963),(6,7968),(20,7971),(12,7974),(7,7980),(8,7982),(19,7985),(11,7990),(2,7992),(1,7993),(22,7994),(12,7997),(0,8003)]
private def C2036p2 := absTableU 2 30065 C2036p2q
private theorem C2036p2Bound : p113.wheel.CapTable C2036p2 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30065 C2036p2q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p3q : List (ℕ×ℕ) := [(7,8004),(1,8008),(0,8009),(5,8010),(25,8011),(23,8016),(11,8022),(3,8024),(1,8025),(0,8026),(16,8027),(0,8028),(10,8029),(14,8031),(0,8036),(0,8037)]
private def C2036p3 := absTableU 2 30245 C2036p3q
private theorem C2036p3Bound : p113.wheel.CapTable C2036p3 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30245 C2036p3q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p4q : List (ℕ×ℕ) := [(5,8041),(11,8044),(5,8047),(2,8049),(9,8050),(31,8054),(12,8057),(1,8059),(8,8060),(2,8061),(18,8062),(1,8064),(10,8066),(3,8070),(9,8073),(0,8074)]
private def C2036p4 := absTableU 2 30399 C2036p4q
private theorem C2036p4Bound : p113.wheel.CapTable C2036p4 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30399 C2036p4q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p5q : List (ℕ×ℕ) := [(15,8075),(3,8079),(6,8080),(23,8081),(9,8085),(1,8091),(3,8092),(1,8093),(5,8094),(4,8095),(6,8097),(0,8099),(1,8100),(1,8101),(2,8102),(0,8103)]
private def C2036p5 := absTableU 2 30543 C2036p5q
private theorem C2036p5Bound : p113.wheel.CapTable C2036p5 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30543 C2036p5q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p6q : List (ℕ×ℕ) := [(12,8105),(16,8107),(5,8113),(14,8116),(2,8117),(3,8118),(11,8119),(2,8121),(8,8123),(5,8125),(10,8126),(5,8129),(10,8132),(3,8133),(0,8134),(0,8135)]
private def C2036p6 := absTableU 2 30645 C2036p6q
private theorem C2036p6Bound : p113.wheel.CapTable C2036p6 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30645 C2036p6q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p7q : List (ℕ×ℕ) := [(0,8136),(1,8137),(5,8138),(3,8139),(6,8141),(1,8142),(4,8143),(18,8145),(13,8148),(14,8149),(8,8151),(3,8152),(4,8153),(8,8154),(0,8156),(0,8157)]
private def C2036p7 := absTableU 2 30768 C2036p7q
private theorem C2036p7Bound : p113.wheel.CapTable C2036p7 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30768 C2036p7q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p8q : List (ℕ×ℕ) := [(2,8159),(9,8160),(1,8162),(1,8163),(3,8164),(16,8166),(17,8170),(5,8173),(23,8175),(27,8179),(20,8182),(5,8187),(2,8188),(32,8190),(2,8195),(0,8196)]
private def C2036p8 := absTableU 2 30880 C2036p8q
private theorem C2036p8Bound : p113.wheel.CapTable C2036p8 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30880 C2036p8q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p9q : List (ℕ×ℕ) := [(1,8198),(12,8199),(14,8201),(32,8206),(6,8210),(3,8212),(2,8215),(2,8217),(9,8218),(13,8221),(2,8225),(19,8228),(4,8231),(16,8232),(1,8238),(0,8239)]
private def C2036p9 := absTableU 2 31066 C2036p9q
private theorem C2036p9Bound : p113.wheel.CapTable C2036p9 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31066 C2036p9q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p10q : List (ℕ×ℕ) := [(2,8244),(27,8245),(9,8248),(1,8251),(5,8252),(21,8254),(7,8261),(4,8262),(8,8264),(0,8266),(17,8267),(8,8270),(11,8272),(12,8275),(3,8278),(0,8279)]
private def C2036p10 := absTableU 2 31227 C2036p10q
private theorem C2036p10Bound : p113.wheel.CapTable C2036p10 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31227 C2036p10q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p11q : List (ℕ×ℕ) := [(15,8283),(4,8286),(6,8288),(5,8290),(16,8292),(9,8300),(20,8302),(23,8307),(7,8312),(0,8314),(5,8315),(4,8317),(14,8318),(16,8322),(12,8327),(0,8331)]
private def C2036p11 := absTableU 2 31389 C2036p11q
private theorem C2036p11Bound : p113.wheel.CapTable C2036p11 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31389 C2036p11q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p12q : List (ℕ×ℕ) := [(18,8332),(7,8335),(18,8336),(5,8339),(23,8340),(29,8346),(1,8357),(20,8358),(0,8362),(19,8363),(61,8367),(3,8380),(3,8382),(1,8384),(14,8385),(0,8389)]
private def C2036p12 := absTableU 2 31566 C2036p12q
private theorem C2036p12Bound : p113.wheel.CapTable C2036p12 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31566 C2036p12q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p13q : List (ℕ×ℕ) := [(8,8393),(0,8399),(29,8400),(11,8403),(4,8406),(33,8408),(1,8416),(0,8417),(22,8419),(30,8427),(7,8435),(11,8437),(22,8440),(9,8449),(3,8451),(0,8453)]
private def C2036p13 := absTableU 2 31830 C2036p13q
private theorem C2036p13Bound : p113.wheel.CapTable C2036p13 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31830 C2036p13q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p14q : List (ℕ×ℕ) := [(3,8455),(3,8456),(47,8457),(25,8463),(20,8471),(1,8475),(23,8476),(5,8480),(14,8481),(27,8484),(7,8493),(23,8495),(21,8502),(44,8510),(16,8520),(0,8521)]
private def C2036p14 := absTableU 2 32052 C2036p14q
private theorem C2036p14Bound : p113.wheel.CapTable C2036p14 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32052 C2036p14q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p15q : List (ℕ×ℕ) := [(2,8528),(3,8530),(17,8532),(19,8538),(55,8544),(33,8559),(19,8567),(5,8571),(44,8574),(11,8580),(53,8583),(4,8598),(51,8602),(34,8616),(69,8623),(0,8639)]
private def C2036p15 := absTableU 2 32375 C2036p15q
private theorem C2036p15Bound : p113.wheel.CapTable C2036p15 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32375 C2036p15q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
private def C2036p16q : List (ℕ×ℕ) := [(88,8643),(101,8665),(5,8681),(106,8683),(0,8711)]
private def C2036p16 := absTableU 2 32824 C2036p16q
private theorem C2036p16Bound : p113.wheel.CapTable C2036p16 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32824 C2036p16q QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
def C2036 : List (ℕ×ℕ) := ((((C2036p0++C2036p1)++(C2036p2++C2036p3))++((C2036p4++C2036p5)++(C2036p6++C2036p7)))++(((C2036p8++C2036p9)++(C2036p10++C2036p11))++((C2036p12++C2036p13)++(C2036p14++(C2036p15++C2036p16)))))
def step2036 := priorityStep (129054753333333333333333503/149760000000000000000000000) (258303913333333333333333673/299520000000000000000000000) 1244564510317000000 263126000000 752911015000000
theorem paid2036 : PrimeHeightJob row job step2036 := by
  have caps : p113.wheel.CapTable C2036 := (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2036p0Bound C2036p1Bound) (PhysicalCap.append C2036p2Bound C2036p3Bound)) (PhysicalCap.append (PhysicalCap.append C2036p4Bound C2036p5Bound) (PhysicalCap.append C2036p6Bound C2036p7Bound))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append C2036p8Bound C2036p9Bound) (PhysicalCap.append C2036p10Bound C2036p11Bound)) (PhysicalCap.append (PhysicalCap.append C2036p12Bound C2036p13Bound) (PhysicalCap.append C2036p14Bound (PhysicalCap.append C2036p15Bound C2036p16Bound)))))
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2036 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2038
def qs2038 : List (ℕ×ℕ) := [(57,7310),(16,7326),(49,7331),(3,7343),(20,7345),(17,7353),(11,7360),(7,7361),(54,7363),(14,7370),(7,7373),(6,7374),(52,7375),(6,7390),(13,7392),(7,7396),(58,7400),(1,7410),(24,7412),(10,7416),(22,7422),(4,7429),(20,7431),(4,7434),(11,7436),(45,7439),(15,7445),(2,7448),(1,7449),(10,7450),(26,7452),(5,7457),(32,7460),(15,7469),(1,7472),(11,7473),(8,7476),(2,7480),(36,7481),(16,7488),(2,7493),(12,7495),(2,7496),(19,7497),(14,7499),(2,7504),(27,7505),(1,7516),(23,7517),(3,7521),(11,7522),(1,7524),(7,7525),(27,7528),(11,7535),(15,7538),(1,7542),(15,7543),(8,7546),(5,7547),(17,7549),(2,7552),(4,7553),(2,7555),(12,7556),(13,7559),(3,7562),(15,7564),(6,7569),(10,7570),(7,7573),(13,7574),(5,7579),(1,7580),(1,7581),(9,7582),(2,7585),(11,7586),(4,7591),(19,7593),(0,7596),(1,7597),(4,7598),(1,7601),(5,7602),(10,7604),(2,7605),(24,7606),(14,7610),(4,7613),(17,7615),(17,7618),(5,7622),(2,7624),(3,7625),(1,7626),(12,7627),(7,7631),(2,7634),(0,7635),(3,7636),(1,7637),(5,7639),(2,7642),(10,7643),(5,7645),(6,7646),(12,7647),(12,7649),(2,7652),(9,7653),(4,7654),(16,7656),(1,7662),(28,7663),(17,7664),(0,7666),(8,7667),(2,7671),(4,7672),(2,7673),(3,7674),(12,7675),(1,7677),(1,7678),(2,7679),(21,7680),(2,7686),(5,7687),(8,7690),(1,7692),(33,7693),(7,7699),(8,7701),(3,7705),(17,7706),(2,7709),(6,7710),(2,7713),(8,7714),(18,7715),(13,7721),(10,7722),(11,7725),(2,7727),(10,7729),(2,7731),(32,7733),(12,7736),(2,7741),(14,7742),(13,7747),(8,7751),(3,7755),(3,7757),(1,7758),(9,7759),(44,7761),(22,7766),(5,7772),(4,7776),(0,7779),(4,7780),(3,7781),(16,7783),(6,7786),(14,7788),(8,7793),(28,7795),(0,7799),(15,7800),(4,7803),(8,7804),(1,7805),(5,7806),(6,7807),(14,7810),(7,7816),(3,7821),(28,7823),(0,7826),(13,7827),(36,7830),(12,7836),(14,7839),(2,7842),(3,7843),(22,7845),(10,7850),(24,7852),(28,7856),(16,7865),(10,7869),(2,7873),(0,7874),(25,7874),(3,7880),(38,7882),(9,7891),(15,7895),(18,7900),(16,7904),(3,7906),(10,7908),(28,7911),(5,7920),(4,7921),(4,7923),(68,7924),(10,7936),(16,7938),(7,7942),(1,7944),(52,7945),(4,7957),(11,7959),(15,7965),(29,7966),(41,7975),(11,7987),(13,7990),(50,7994),(10,8007),(5,8013),(17,8014),(10,8016),(39,8019),(29,8029),(27,8034),(43,8040),(31,8055),(5,8057),(15,8060),(39,8063),(35,8073),(21,8083),(52,8087),(45,8106),(32,8120),(65,8125),(44,8145),(53,8152),(0,8163)]
private def wheel2038At0Qs : List (ℕ×ℕ) := [(57,7310),(16,7326),(49,7331),(3,7343),(20,7345),(17,7353),(11,7360),(7,7361),(54,7363),(14,7370),(7,7373),(6,7374),(52,7375),(6,7390),(13,7392),(7,7396)]
private def wheel2038At0Caps := absTableU 2 27415 wheel2038At0Qs
private theorem wheel2038At0 : p109.wheel.CapTable wheel2038At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27415 wheel2038At0Qs (by decide +kernel)
private def wheel2038At16Qs : List (ℕ×ℕ) := [(58,7400),(1,7410),(24,7412),(10,7416),(22,7422),(4,7429),(20,7431),(4,7434),(11,7436),(45,7439),(15,7445),(2,7448),(1,7449),(10,7450),(26,7452),(5,7457)]
private def wheel2038At16Caps := absTableU 2 27770 wheel2038At16Qs
private theorem wheel2038At16 : p109.wheel.CapTable wheel2038At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27770 wheel2038At16Qs (by decide +kernel)
private def wheel2038At32Qs : List (ℕ×ℕ) := [(32,7460),(15,7469),(1,7472),(11,7473),(8,7476),(2,7480),(36,7481),(16,7488),(2,7493),(12,7495),(2,7496),(19,7497),(14,7499),(2,7504),(27,7505),(1,7516)]
private def wheel2038At32Caps := absTableU 2 28044 wheel2038At32Qs
private theorem wheel2038At32 : p109.wheel.CapTable wheel2038At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28044 wheel2038At32Qs (by decide +kernel)
private def wheel2038At48Qs : List (ℕ×ℕ) := [(23,7517),(3,7521),(11,7522),(1,7524),(7,7525),(27,7528),(11,7535),(15,7538),(1,7542),(15,7543),(8,7546),(5,7547),(17,7549),(2,7552),(4,7553),(2,7555)]
private def wheel2038At48Caps := absTableU 2 28260 wheel2038At48Qs
private theorem wheel2038At48 : p109.wheel.CapTable wheel2038At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28260 wheel2038At48Qs (by decide +kernel)
private def wheel2038At64Qs : List (ℕ×ℕ) := [(12,7556),(13,7559),(3,7562),(15,7564),(6,7569),(10,7570),(7,7573),(13,7574),(5,7579),(1,7580),(1,7581),(9,7582),(2,7585),(11,7586),(4,7591),(19,7593)]
private def wheel2038At64Caps := absTableU 2 28428 wheel2038At64Qs
private theorem wheel2038At64 : p109.wheel.CapTable wheel2038At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28428 wheel2038At64Qs (by decide +kernel)
private def wheel2038At80Qs : List (ℕ×ℕ) := [(0,7596),(1,7597),(4,7598),(1,7601),(5,7602),(10,7604),(2,7605),(24,7606),(14,7610),(4,7613),(17,7615),(17,7618),(5,7622),(2,7624),(3,7625),(1,7626)]
private def wheel2038At80Caps := absTableU 2 28575 wheel2038At80Qs
private theorem wheel2038At80 : p109.wheel.CapTable wheel2038At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28575 wheel2038At80Qs (by decide +kernel)
private def wheel2038At96Qs : List (ℕ×ℕ) := [(12,7627),(7,7631),(2,7634),(0,7635),(3,7636),(1,7637),(5,7639),(2,7642),(10,7643),(5,7645),(6,7646),(12,7647),(12,7649),(2,7652),(9,7653),(4,7654)]
private def wheel2038At96Caps := absTableU 2 28701 wheel2038At96Qs
private theorem wheel2038At96 : p109.wheel.CapTable wheel2038At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28701 wheel2038At96Qs (by decide +kernel)
private def wheel2038At112Qs : List (ℕ×ℕ) := [(16,7656),(1,7662),(28,7663),(17,7664),(0,7666),(8,7667),(2,7671),(4,7672),(2,7673),(3,7674),(12,7675),(1,7677),(1,7678),(2,7679),(21,7680),(2,7686)]
private def wheel2038At112Caps := absTableU 2 28809 wheel2038At112Qs
private theorem wheel2038At112 : p109.wheel.CapTable wheel2038At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28809 wheel2038At112Qs (by decide +kernel)
private def wheel2038At128Qs : List (ℕ×ℕ) := [(5,7687),(8,7690),(1,7692),(33,7693),(7,7699),(8,7701),(3,7705),(17,7706),(2,7709),(6,7710),(2,7713),(8,7714),(18,7715),(13,7721),(10,7722),(11,7725)]
private def wheel2038At128Caps := absTableU 2 28945 wheel2038At128Qs
private theorem wheel2038At128 : p109.wheel.CapTable wheel2038At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28945 wheel2038At128Qs (by decide +kernel)
private def wheel2038At144Qs : List (ℕ×ℕ) := [(2,7727),(10,7729),(2,7731),(32,7733),(12,7736),(2,7741),(14,7742),(13,7747),(8,7751),(3,7755),(3,7757),(1,7758),(9,7759),(44,7761),(22,7766),(5,7772)]
private def wheel2038At144Caps := absTableU 2 29113 wheel2038At144Qs
private theorem wheel2038At144 : p109.wheel.CapTable wheel2038At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29113 wheel2038At144Qs (by decide +kernel)
private def wheel2038At160Qs : List (ℕ×ℕ) := [(4,7776),(0,7779),(4,7780),(3,7781),(16,7783),(6,7786),(14,7788),(8,7793),(28,7795),(0,7799),(15,7800),(4,7803),(8,7804),(1,7805),(5,7806),(6,7807)]
private def wheel2038At160Caps := absTableU 2 29311 wheel2038At160Qs
private theorem wheel2038At160 : p109.wheel.CapTable wheel2038At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29311 wheel2038At160Qs (by decide +kernel)
private def wheel2038At176Qs : List (ℕ×ℕ) := [(14,7810),(7,7816),(3,7821),(28,7823),(0,7826),(13,7827),(36,7830),(12,7836),(14,7839),(2,7842),(3,7843),(22,7845),(10,7850),(24,7852),(28,7856),(16,7865)]
private def wheel2038At176Caps := absTableU 2 29449 wheel2038At176Qs
private theorem wheel2038At176 : p109.wheel.CapTable wheel2038At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29449 wheel2038At176Qs (by decide +kernel)
private def wheel2038At192Qs : List (ℕ×ℕ) := [(10,7869),(2,7873),(0,7874),(25,7874),(3,7880),(38,7882),(9,7891),(15,7895),(18,7900),(16,7904),(3,7906),(10,7908),(28,7911),(5,7920),(4,7921),(4,7923)]
private def wheel2038At192Caps := absTableU 2 29697 wheel2038At192Qs
private theorem wheel2038At192 : p109.wheel.CapTable wheel2038At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29697 wheel2038At192Qs (by decide +kernel)
private def wheel2038At208Qs : List (ℕ×ℕ) := [(68,7924),(10,7936),(16,7938),(7,7942),(1,7944),(52,7945),(4,7957),(11,7959),(15,7965),(29,7966),(41,7975),(11,7987),(13,7990),(50,7994),(10,8007),(5,8013)]
private def wheel2038At208Caps := absTableU 2 29903 wheel2038At208Qs
private theorem wheel2038At208 : p109.wheel.CapTable wheel2038At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29903 wheel2038At208Qs (by decide +kernel)
private def wheel2038At224Qs : List (ℕ×ℕ) := [(17,8014),(10,8016),(39,8019),(29,8029),(27,8034),(43,8040),(31,8055),(5,8057),(15,8060),(39,8063),(35,8073),(21,8083),(52,8087),(45,8106),(32,8120),(65,8125)]
private def wheel2038At224Caps := absTableU 2 30262 wheel2038At224Qs
private theorem wheel2038At224 : p109.wheel.CapTable wheel2038At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30262 wheel2038At224Qs (by decide +kernel)
private def wheel2038At240Qs : List (ℕ×ℕ) := [(44,8145),(53,8152),(0,8163)]
private def wheel2038At240Caps := absTableU 2 30783 wheel2038At240Qs
private theorem wheel2038At240 : p109.wheel.CapTable wheel2038At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30783 wheel2038At240Qs (by decide +kernel)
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
def step2038 := priorityStep (258303913333333333333333673/299520000000000000000000000) (4308305333333333333333339/4992000000000000000000000) 1242227369303000000 262533000000 752344566000000
theorem paid2038 : PrimeHeightJob row job step2038 := by
  have caps : p109.wheel.CapTable C2038 := caps2038
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2038 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(26,6854),(64,6858),(28,6866),(42,6874),(31,6883),(17,6889),(16,6894),(26,6902),(5,6909),(2,6912),(30,6913),(28,6920),(6,6924),(4,6925),(33,6926),(16,6934),(2,6939),(14,6940),(15,6944),(19,6947),(12,6950),(6,6954),(19,6958),(1,6963),(26,6964),(0,6969),(7,6970),(12,6971),(19,6974),(41,6977),(6,6985),(10,6988),(11,6990),(42,6994),(31,7001),(4,7010),(0,7011),(5,7012),(0,7014),(19,7015),(15,7021),(23,7025),(1,7032),(2,7033),(8,7034),(17,7036),(17,7040),(12,7046),(7,7049),(8,7050),(1,7053),(12,7054),(3,7056),(5,7058),(18,7060),(7,7064),(4,7067),(12,7069),(8,7073),(4,7075),(15,7076),(1,7080),(15,7081),(21,7084),(9,7086),(9,7088),(3,7091),(6,7094),(2,7095),(32,7096),(11,7102),(14,7105),(0,7108),(3,7109),(19,7111),(16,7116),(3,7120),(14,7122),(6,7124),(15,7125),(2,7129),(5,7131),(4,7134),(12,7136),(13,7138),(6,7139),(6,7141),(5,7143),(1,7146),(18,7147),(13,7153),(9,7157),(2,7159),(1,7160),(0,7161),(2,7162),(13,7163),(14,7167),(11,7172),(0,7173),(4,7174),(17,7176),(15,7179),(10,7184),(5,7185),(14,7189),(6,7191),(2,7193),(10,7194),(2,7196),(3,7197),(1,7198),(0,7199),(32,7200),(4,7203),(3,7206),(4,7207),(2,7209),(2,7212),(9,7214),(23,7216),(10,7218),(2,7222),(2,7223),(8,7224),(4,7226),(4,7228),(1,7230),(17,7231),(3,7235),(2,7238),(16,7239),(41,7243),(2,7250),(15,7251),(16,7254),(0,7256),(11,7257),(4,7260),(3,7261),(5,7262),(2,7264),(1,7265),(6,7266),(5,7267),(7,7270),(25,7274),(6,7277),(26,7279),(14,7284),(18,7287),(10,7292),(5,7295),(0,7296),(7,7297),(14,7300),(25,7302),(12,7309),(5,7311),(2,7313),(3,7314),(10,7317),(20,7320),(1,7325),(6,7326),(25,7329),(15,7332),(2,7337),(1,7338),(1,7340),(7,7340),(29,7342),(9,7354),(2,7356),(14,7358),(7,7361),(11,7363),(15,7364),(28,7366),(1,7371),(39,7372),(1,7377),(2,7378),(5,7379),(7,7381),(1,7384),(9,7385),(16,7387),(41,7393),(0,7403),(39,7404),(7,7413),(14,7414),(13,7416),(11,7423),(0,7428),(21,7428),(14,7432),(2,7435),(34,7437),(12,7440),(23,7444),(15,7448),(39,7452),(4,7462),(4,7463),(12,7465),(30,7468),(13,7475),(21,7481),(9,7484),(19,7488),(2,7492),(66,7494),(6,7510),(32,7512),(48,7519),(0,7533),(0,7534),(11,7535),(6,7537),(70,7539),(36,7554),(54,7564),(10,7579),(1,7582),(13,7584),(63,7587),(91,7606),(16,7626),(74,7631),(0,7652)]
private def wheel2040At0Qs : List (ℕ×ℕ) := [(26,6854),(64,6858),(28,6866),(42,6874),(31,6883),(17,6889),(16,6894),(26,6902),(5,6909),(2,6912),(30,6913),(28,6920),(6,6924),(4,6925),(33,6926),(16,6934)]
private def wheel2040At0Caps := absTableU 2 25521 wheel2040At0Qs
private theorem wheel2040At0 : p109.wheel.CapTable wheel2040At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25521 wheel2040At0Qs (by decide +kernel)
private def wheel2040At16Qs : List (ℕ×ℕ) := [(2,6939),(14,6940),(15,6944),(19,6947),(12,6950),(6,6954),(19,6958),(1,6963),(26,6964),(0,6969),(7,6970),(12,6971),(19,6974),(41,6977),(6,6985),(10,6988)]
private def wheel2040At16Caps := absTableU 2 25911 wheel2040At16Qs
private theorem wheel2040At16 : p109.wheel.CapTable wheel2040At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25911 wheel2040At16Qs (by decide +kernel)
private def wheel2040At32Qs : List (ℕ×ℕ) := [(11,6990),(42,6994),(31,7001),(4,7010),(0,7011),(5,7012),(0,7014),(19,7015),(15,7021),(23,7025),(1,7032),(2,7033),(8,7034),(17,7036),(17,7040),(12,7046)]
private def wheel2040At32Caps := absTableU 2 26136 wheel2040At32Qs
private theorem wheel2040At32 : p109.wheel.CapTable wheel2040At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26136 wheel2040At32Qs (by decide +kernel)
private def wheel2040At48Qs : List (ℕ×ℕ) := [(7,7049),(8,7050),(1,7053),(12,7054),(3,7056),(5,7058),(18,7060),(7,7064),(4,7067),(12,7069),(8,7073),(4,7075),(15,7076),(1,7080),(15,7081),(21,7084)]
private def wheel2040At48Caps := absTableU 2 26359 wheel2040At48Qs
private theorem wheel2040At48 : p109.wheel.CapTable wheel2040At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26359 wheel2040At48Qs (by decide +kernel)
private def wheel2040At64Qs : List (ℕ×ℕ) := [(9,7086),(9,7088),(3,7091),(6,7094),(2,7095),(32,7096),(11,7102),(14,7105),(0,7108),(3,7109),(19,7111),(16,7116),(3,7120),(14,7122),(6,7124),(15,7125)]
private def wheel2040At64Caps := absTableU 2 26516 wheel2040At64Qs
private theorem wheel2040At64 : p109.wheel.CapTable wheel2040At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26516 wheel2040At64Qs (by decide +kernel)
private def wheel2040At80Qs : List (ℕ×ℕ) := [(2,7129),(5,7131),(4,7134),(12,7136),(13,7138),(6,7139),(6,7141),(5,7143),(1,7146),(18,7147),(13,7153),(9,7157),(2,7159),(1,7160),(0,7161),(2,7162)]
private def wheel2040At80Caps := absTableU 2 26694 wheel2040At80Qs
private theorem wheel2040At80 : p109.wheel.CapTable wheel2040At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26694 wheel2040At80Qs (by decide +kernel)
private def wheel2040At96Qs : List (ℕ×ℕ) := [(13,7163),(14,7167),(11,7172),(0,7173),(4,7174),(17,7176),(15,7179),(10,7184),(5,7185),(14,7189),(6,7191),(2,7193),(10,7194),(2,7196),(3,7197),(1,7198)]
private def wheel2040At96Caps := absTableU 2 26809 wheel2040At96Qs
private theorem wheel2040At96 : p109.wheel.CapTable wheel2040At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26809 wheel2040At96Qs (by decide +kernel)
private def wheel2040At112Qs : List (ℕ×ℕ) := [(0,7199),(32,7200),(4,7203),(3,7206),(4,7207),(2,7209),(2,7212),(9,7214),(23,7216),(10,7218),(2,7222),(2,7223),(8,7224),(4,7226),(4,7228),(1,7230)]
private def wheel2040At112Caps := absTableU 2 26952 wheel2040At112Qs
private theorem wheel2040At112 : p109.wheel.CapTable wheel2040At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26952 wheel2040At112Qs (by decide +kernel)
private def wheel2040At128Qs : List (ℕ×ℕ) := [(17,7231),(3,7235),(2,7238),(16,7239),(41,7243),(2,7250),(15,7251),(16,7254),(0,7256),(11,7257),(4,7260),(3,7261),(5,7262),(2,7264),(1,7265),(6,7266)]
private def wheel2040At128Caps := absTableU 2 27078 wheel2040At128Qs
private theorem wheel2040At128 : p109.wheel.CapTable wheel2040At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27078 wheel2040At128Qs (by decide +kernel)
private def wheel2040At144Qs : List (ℕ×ℕ) := [(5,7267),(7,7270),(25,7274),(6,7277),(26,7279),(14,7284),(18,7287),(10,7292),(5,7295),(0,7296),(7,7297),(14,7300),(25,7302),(12,7309),(5,7311),(2,7313)]
private def wheel2040At144Caps := absTableU 2 27238 wheel2040At144Qs
private theorem wheel2040At144 : p109.wheel.CapTable wheel2040At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27238 wheel2040At144Qs (by decide +kernel)
private def wheel2040At160Qs : List (ℕ×ℕ) := [(3,7314),(10,7317),(20,7320),(1,7325),(6,7326),(25,7329),(15,7332),(2,7337),(1,7338),(1,7340),(7,7340),(29,7342),(9,7354),(2,7356),(14,7358),(7,7361)]
private def wheel2040At160Caps := absTableU 2 27435 wheel2040At160Qs
private theorem wheel2040At160 : p109.wheel.CapTable wheel2040At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27435 wheel2040At160Qs (by decide +kernel)
private def wheel2040At176Qs : List (ℕ×ℕ) := [(11,7363),(15,7364),(28,7366),(1,7371),(39,7372),(1,7377),(2,7378),(5,7379),(7,7381),(1,7384),(9,7385),(16,7387),(41,7393),(0,7403),(39,7404),(7,7413)]
private def wheel2040At176Caps := absTableU 2 27603 wheel2040At176Qs
private theorem wheel2040At176 : p109.wheel.CapTable wheel2040At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27603 wheel2040At176Qs (by decide +kernel)
private def wheel2040At192Qs : List (ℕ×ℕ) := [(14,7414),(13,7416),(11,7423),(0,7428),(21,7428),(14,7432),(2,7435),(34,7437),(12,7440),(23,7444),(15,7448),(39,7452),(4,7462),(4,7463),(12,7465),(30,7468)]
private def wheel2040At192Caps := absTableU 2 27841 wheel2040At192Qs
private theorem wheel2040At192 : p109.wheel.CapTable wheel2040At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27841 wheel2040At192Qs (by decide +kernel)
private def wheel2040At208Qs : List (ℕ×ℕ) := [(13,7475),(21,7481),(9,7484),(19,7488),(2,7492),(66,7494),(6,7510),(32,7512),(48,7519),(0,7533),(0,7534),(11,7535),(6,7537),(70,7539),(36,7554),(54,7564)]
private def wheel2040At208Caps := absTableU 2 28105 wheel2040At208Qs
private theorem wheel2040At208 : p109.wheel.CapTable wheel2040At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28105 wheel2040At208Qs (by decide +kernel)
private def wheel2040At224Qs : List (ℕ×ℕ) := [(10,7579),(1,7582),(13,7584),(63,7587),(91,7606),(16,7626),(74,7631),(0,7652)]
private def wheel2040At224Caps := absTableU 2 28514 wheel2040At224Qs
private theorem wheel2040At224 : p109.wheel.CapTable wheel2040At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28514 wheel2040At224Qs (by decide +kernel)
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
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1239629084718000000 261941000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p109.wheel.CapTable C2040 := caps2040
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(64,6421),(72,6439),(9,6454),(2,6456),(46,6458),(11,6474),(7,6476),(61,6479),(1,6490),(18,6492),(4,6495),(35,6498),(6,6508),(1,6511),(8,6512),(26,6513),(18,6521),(2,6525),(5,6526),(5,6529),(33,6532),(19,6539),(1,6541),(0,6542),(11,6543),(7,6547),(2,6550),(0,6551),(23,6552),(14,6555),(1,6559),(13,6560),(10,6562),(16,6564),(1,6567),(7,6568),(5,6569),(4,6571),(21,6572),(17,6577),(2,6582),(1,6583),(6,6584),(4,6587),(14,6588),(20,6593),(3,6597),(1,6599),(11,6600),(5,6603),(5,6604),(0,6607),(7,6608),(4,6611),(27,6613),(6,6616),(14,6618),(2,6620),(1,6621),(2,6622),(12,6623),(3,6626),(1,6627),(7,6628),(14,6630),(3,6635),(8,6637),(4,6639),(5,6640),(12,6642),(1,6644),(8,6645),(3,6646),(16,6648),(4,6651),(6,6653),(2,6654),(5,6655),(2,6656),(6,6658),(6,6660),(9,6661),(3,6662),(8,6664),(4,6665),(2,6666),(8,6667),(4,6671),(2,6672),(11,6673),(10,6674),(7,6677),(23,6680),(2,6681),(8,6682),(14,6683),(0,6685),(2,6687),(5,6689),(2,6691),(18,6693),(7,6698),(5,6700),(4,6701),(4,6702),(3,6703),(3,6704),(18,6706),(6,6711),(0,6713),(17,6714),(7,6717),(2,6720),(2,6722),(0,6724),(19,6725),(8,6727),(4,6728),(6,6729),(3,6731),(1,6733),(1,6734),(18,6735),(7,6737),(10,6740),(4,6743),(3,6744),(12,6745),(7,6749),(6,6753),(6,6755),(0,6757),(10,6758),(3,6762),(2,6763),(1,6765),(9,6767),(4,6769),(1,6770),(1,6771),(22,6772),(0,6775),(10,6776),(12,6780),(6,6783),(4,6784),(1,6785),(5,6786),(14,6788),(5,6790),(0,6792),(4,6793),(5,6794),(2,6796),(9,6797),(12,6800),(3,6804),(4,6806),(7,6807),(4,6809),(10,6811),(9,6814),(0,6815),(13,6816),(6,6819),(8,6821),(1,6824),(9,6825),(6,6828),(9,6830),(0,6832),(1,6833),(6,6834),(11,6835),(10,6840),(1,6842),(2,6843),(1,6844),(2,6845),(12,6846),(6,6850),(20,6853),(6,6856),(1,6857),(8,6858),(6,6860),(1,6861),(20,6862),(2,6864),(1,6864),(31,6865),(0,6870),(10,6871),(14,6873),(7,6875),(8,6877),(9,6879),(6,6881),(6,6883),(5,6884),(12,6886),(5,6887),(5,6889),(1,6891),(8,6892),(6,6893),(1,6895),(6,6896),(19,6901),(12,6906),(4,6911),(2,6913),(5,6915),(5,6917),(15,6919),(12,6920),(39,6922),(0,6928),(19,6929),(5,6933),(0,6935),(4,6936),(0,6937),(4,6938),(2,6939),(0,6940),(49,6941),(15,6950),(13,6956),(1,6960),(0,6961),(27,6961),(1,6966),(2,6967),(12,6968),(10,6972),(0,6973),(23,6974),(39,6978),(6,6986),(35,6989),(15,6997),(11,6999),(36,7001),(3,7011),(3,7013),(9,7015),(4,7020),(19,7020),(56,7024),(1,7040),(12,7041),(38,7045),(10,7055),(10,7057),(5,7061),(3,7063),(61,7064),(21,7080),(17,7085),(16,7086),(46,7090),(1,7100),(69,7102),(14,7120),(29,7124),(54,7131),(84,7146),(0,7171)]
private def wheel2042At0Qs : List (ℕ×ℕ) := [(64,6421),(72,6439),(9,6454),(2,6456),(46,6458),(11,6474),(7,6476),(61,6479),(1,6490),(18,6492),(4,6495),(35,6498),(6,6508),(1,6511),(8,6512),(26,6513)]
private def wheel2042At0Caps := absTableU 2 23850 wheel2042At0Qs
private theorem wheel2042At0 : p109.wheel.CapTable wheel2042At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23850 wheel2042At0Qs (by decide +kernel)
private def wheel2042At16Qs : List (ℕ×ℕ) := [(18,6521),(2,6525),(5,6526),(5,6529),(33,6532),(19,6539),(1,6541),(0,6542),(11,6543),(7,6547),(2,6550),(0,6551),(23,6552),(14,6555),(1,6559),(13,6560)]
private def wheel2042At16Caps := absTableU 2 24237 wheel2042At16Qs
private theorem wheel2042At16 : p109.wheel.CapTable wheel2042At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24237 wheel2042At16Qs (by decide +kernel)
private def wheel2042At32Qs : List (ℕ×ℕ) := [(10,6562),(16,6564),(1,6567),(7,6568),(5,6569),(4,6571),(21,6572),(17,6577),(2,6582),(1,6583),(6,6584),(4,6587),(14,6588),(20,6593),(3,6597),(1,6599)]
private def wheel2042At32Caps := absTableU 2 24407 wheel2042At32Qs
private theorem wheel2042At32 : p109.wheel.CapTable wheel2042At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24407 wheel2042At32Qs (by decide +kernel)
private def wheel2042At48Qs : List (ℕ×ℕ) := [(11,6600),(5,6603),(5,6604),(0,6607),(7,6608),(4,6611),(27,6613),(6,6616),(14,6618),(2,6620),(1,6621),(2,6622),(12,6623),(3,6626),(1,6627),(7,6628)]
private def wheel2042At48Caps := absTableU 2 24555 wheel2042At48Qs
private theorem wheel2042At48 : p109.wheel.CapTable wheel2042At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24555 wheel2042At48Qs (by decide +kernel)
private def wheel2042At64Qs : List (ℕ×ℕ) := [(14,6630),(3,6635),(8,6637),(4,6639),(5,6640),(12,6642),(1,6644),(8,6645),(3,6646),(16,6648),(4,6651),(6,6653),(2,6654),(5,6655),(2,6656),(6,6658)]
private def wheel2042At64Caps := absTableU 2 24678 wheel2042At64Qs
private theorem wheel2042At64 : p109.wheel.CapTable wheel2042At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24678 wheel2042At64Qs (by decide +kernel)
private def wheel2042At80Qs : List (ℕ×ℕ) := [(6,6660),(9,6661),(3,6662),(8,6664),(4,6665),(2,6666),(8,6667),(4,6671),(2,6672),(11,6673),(10,6674),(7,6677),(23,6680),(2,6681),(8,6682),(14,6683)]
private def wheel2042At80Caps := absTableU 2 24793 wheel2042At80Qs
private theorem wheel2042At80 : p109.wheel.CapTable wheel2042At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24793 wheel2042At80Qs (by decide +kernel)
private def wheel2042At96Qs : List (ℕ×ℕ) := [(0,6685),(2,6687),(5,6689),(2,6691),(18,6693),(7,6698),(5,6700),(4,6701),(4,6702),(3,6703),(3,6704),(18,6706),(6,6711),(0,6713),(17,6714),(7,6717)]
private def wheel2042At96Caps := absTableU 2 24930 wheel2042At96Qs
private theorem wheel2042At96 : p109.wheel.CapTable wheel2042At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24930 wheel2042At96Qs (by decide +kernel)
private def wheel2042At112Qs : List (ℕ×ℕ) := [(2,6720),(2,6722),(0,6724),(19,6725),(8,6727),(4,6728),(6,6729),(3,6731),(1,6733),(1,6734),(18,6735),(7,6737),(10,6740),(4,6743),(3,6744),(12,6745)]
private def wheel2042At112Caps := absTableU 2 25047 wheel2042At112Qs
private theorem wheel2042At112 : p109.wheel.CapTable wheel2042At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25047 wheel2042At112Qs (by decide +kernel)
private def wheel2042At128Qs : List (ℕ×ℕ) := [(7,6749),(6,6753),(6,6755),(0,6757),(10,6758),(3,6762),(2,6763),(1,6765),(9,6767),(4,6769),(1,6770),(1,6771),(22,6772),(0,6775),(10,6776),(12,6780)]
private def wheel2042At128Caps := absTableU 2 25163 wheel2042At128Qs
private theorem wheel2042At128 : p109.wheel.CapTable wheel2042At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25163 wheel2042At128Qs (by decide +kernel)
private def wheel2042At144Qs : List (ℕ×ℕ) := [(6,6783),(4,6784),(1,6785),(5,6786),(14,6788),(5,6790),(0,6792),(4,6793),(5,6794),(2,6796),(9,6797),(12,6800),(3,6804),(4,6806),(7,6807),(4,6809)]
private def wheel2042At144Caps := absTableU 2 25273 wheel2042At144Qs
private theorem wheel2042At144 : p109.wheel.CapTable wheel2042At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25273 wheel2042At144Qs (by decide +kernel)
private def wheel2042At160Qs : List (ℕ×ℕ) := [(10,6811),(9,6814),(0,6815),(13,6816),(6,6819),(8,6821),(1,6824),(9,6825),(6,6828),(9,6830),(0,6832),(1,6833),(6,6834),(11,6835),(10,6840),(1,6842)]
private def wheel2042At160Caps := absTableU 2 25374 wheel2042At160Qs
private theorem wheel2042At160 : p109.wheel.CapTable wheel2042At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25374 wheel2042At160Qs (by decide +kernel)
private def wheel2042At176Qs : List (ℕ×ℕ) := [(2,6843),(1,6844),(2,6845),(12,6846),(6,6850),(20,6853),(6,6856),(1,6857),(8,6858),(6,6860),(1,6861),(20,6862),(2,6864),(1,6864),(31,6865),(0,6870)]
private def wheel2042At176Caps := absTableU 2 25490 wheel2042At176Qs
private theorem wheel2042At176 : p109.wheel.CapTable wheel2042At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25490 wheel2042At176Qs (by decide +kernel)
private def wheel2042At192Qs : List (ℕ×ℕ) := [(10,6871),(14,6873),(7,6875),(8,6877),(9,6879),(6,6881),(6,6883),(5,6884),(12,6886),(5,6887),(5,6889),(1,6891),(8,6892),(6,6893),(1,6895),(6,6896)]
private def wheel2042At192Caps := absTableU 2 25625 wheel2042At192Qs
private theorem wheel2042At192 : p109.wheel.CapTable wheel2042At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25625 wheel2042At192Qs (by decide +kernel)
private def wheel2042At208Qs : List (ℕ×ℕ) := [(19,6901),(12,6906),(4,6911),(2,6913),(5,6915),(5,6917),(15,6919),(12,6920),(39,6922),(0,6928),(19,6929),(5,6933),(0,6935),(4,6936),(0,6937),(4,6938)]
private def wheel2042At208Caps := absTableU 2 25750 wheel2042At208Qs
private theorem wheel2042At208 : p109.wheel.CapTable wheel2042At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25750 wheel2042At208Qs (by decide +kernel)
private def wheel2042At224Qs : List (ℕ×ℕ) := [(2,6939),(0,6940),(49,6941),(15,6950),(13,6956),(1,6960),(0,6961),(27,6961),(1,6966),(2,6967),(12,6968),(10,6972),(0,6973),(23,6974),(39,6978),(6,6986)]
private def wheel2042At224Caps := absTableU 2 25911 wheel2042At224Qs
private theorem wheel2042At224 : p109.wheel.CapTable wheel2042At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25911 wheel2042At224Qs (by decide +kernel)
private def wheel2042At240Qs : List (ℕ×ℕ) := [(35,6989),(15,6997),(11,6999),(36,7001),(3,7011),(3,7013),(9,7015),(4,7020),(19,7020),(56,7024),(1,7040),(12,7041),(38,7045),(10,7055),(10,7057),(5,7061)]
private def wheel2042At240Caps := absTableU 2 26127 wheel2042At240Qs
private theorem wheel2042At240 : p109.wheel.CapTable wheel2042At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26127 wheel2042At240Qs (by decide +kernel)
private def wheel2042At256Qs : List (ℕ×ℕ) := [(3,7063),(61,7064),(21,7080),(17,7085),(16,7086),(46,7090),(1,7100),(69,7102),(14,7120),(29,7124),(54,7131),(84,7146),(0,7171)]
private def wheel2042At256Caps := absTableU 2 26410 wheel2042At256Qs
private theorem wheel2042At256 : p109.wheel.CapTable wheel2042At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26410 wheel2042At256Qs (by decide +kernel)
def C2042 : List (ℕ×ℕ) := [wheel2042At0Caps,wheel2042At16Caps,wheel2042At32Caps,wheel2042At48Caps,wheel2042At64Caps,wheel2042At80Caps,wheel2042At96Caps,wheel2042At112Caps,wheel2042At128Caps,wheel2042At144Caps,wheel2042At160Caps,wheel2042At176Caps,wheel2042At192Caps,wheel2042At208Caps,wheel2042At224Caps,wheel2042At240Caps,wheel2042At256Caps].flatten
private theorem caps2042 : p109.wheel.CapTable C2042 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2042At256 item hit
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1235892036019000000 261351000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p109.wheel.CapTable C2042 := caps2042
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2042 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux207LightWAt1900t2302Part8
end
section
namespace ClosedCusp.Aux207LightWAt1900t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open LocalRow25Curve13Over10At207To208Span6 Aux207WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(67,6018),(0,6036),(64,6037),(11,6053),(2,6054),(53,6056),(25,6070),(6,6075),(23,6078),(3,6087),(32,6089),(29,6098),(0,6101),(12,6102),(0,6104),(41,6105),(8,6116),(5,6119),(17,6121),(4,6126),(38,6127),(0,6135),(4,6136),(4,6137),(4,6139),(20,6140),(19,6148),(8,6151),(1,6153),(10,6154),(5,6156),(12,6161),(3,6165),(18,6167),(14,6169),(4,6172),(5,6174),(2,6177),(2,6178),(4,6179),(25,6180),(11,6184),(8,6187),(1,6189),(0,6190),(1,6191),(7,6193),(1,6195),(26,6196),(10,6200),(4,6203),(6,6205),(0,6207),(7,6209),(26,6211),(2,6214),(6,6215),(4,6217),(2,6218),(5,6219),(10,6221),(1,6224),(4,6225),(2,6226),(18,6227),(1,6231),(2,6232),(15,6233),(2,6235),(2,6236),(0,6238),(7,6239),(4,6243),(2,6244),(5,6245),(4,6246),(9,6248),(0,6249),(23,6250),(1,6254),(0,6256),(17,6257),(4,6260),(11,6262),(0,6263),(1,6264),(26,6265),(3,6268),(17,6269),(2,6272),(4,6273),(1,6275),(6,6276),(7,6279),(32,6280),(11,6286),(1,6288),(2,6290),(2,6291),(10,6292),(3,6296),(1,6297),(9,6298),(7,6301),(4,6303),(1,6305),(4,6306),(12,6308),(2,6310),(5,6311),(4,6312),(5,6314),(0,6316),(34,6317),(14,6320),(3,6322),(4,6324),(2,6326),(0,6327),(5,6328),(19,6329),(15,6333),(1,6338),(8,6339),(0,6340),(2,6341),(13,6343),(5,6345),(2,6347),(27,6348),(16,6353),(3,6358),(1,6360),(1,6361),(3,6362),(20,6364),(30,6371),(2,6376),(7,6377),(17,6380),(0,6381),(1,6382),(12,6383),(7,6386),(6,6388),(1,6391),(11,6392),(15,6395),(10,6398),(6,6400),(4,6404),(0,6406),(17,6407),(9,6412),(25,6414),(1,6417),(5,6418),(2,6420),(9,6421),(5,6423),(9,6425),(3,6426),(3,6427),(1,6429),(5,6431),(18,6433),(1,6437),(21,6438),(6,6440),(15,6443),(2,6446),(18,6447),(4,6450),(2,6452),(9,6454),(12,6456),(3,6460),(15,6460),(6,6466),(2,6470),(22,6471),(3,6478),(18,6479),(5,6480),(2,6480),(21,6481),(4,6487),(1,6488),(4,6489),(20,6490),(0,6495),(10,6496),(20,6501),(4,6506),(2,6507),(6,6508),(28,6511),(8,6519),(2,6521),(18,6522),(11,6526),(18,6532),(2,6535),(9,6536),(1,6538),(10,6539),(16,6540),(12,6545),(1,6549),(44,6550),(13,6560),(1,6562),(8,6563),(18,6564),(18,6568),(14,6572),(23,6577),(8,6581),(23,6585),(19,6593),(18,6597),(5,6603),(14,6604),(37,6611),(19,6618),(17,6621),(37,6626),(1,6638),(40,6639),(36,6648),(27,6656),(0,6662),(48,6663),(5,6674),(72,6675),(41,6691),(36,6702),(0,6713)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(67,6018),(0,6036),(64,6037),(11,6053),(2,6054),(53,6056),(25,6070),(6,6075),(23,6078),(3,6087),(32,6089),(29,6098),(0,6101),(12,6102),(0,6104),(41,6105)]
private def wheel2044At0Caps := absTableU 2 22249 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22249 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(8,6116),(5,6119),(17,6121),(4,6126),(38,6127),(0,6135),(4,6136),(4,6137),(4,6139),(20,6140),(19,6148),(8,6151),(1,6153),(10,6154),(5,6156),(12,6161)]
private def wheel2044At16Caps := absTableU 2 22633 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22633 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(3,6165),(18,6167),(14,6169),(4,6172),(5,6174),(2,6177),(2,6178),(4,6179),(25,6180),(11,6184),(8,6187),(1,6189),(0,6190),(1,6191),(7,6193),(1,6195)]
private def wheel2044At32Caps := absTableU 2 22808 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22808 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(26,6196),(10,6200),(4,6203),(6,6205),(0,6207),(7,6209),(26,6211),(2,6214),(6,6215),(4,6217),(2,6218),(5,6219),(10,6221),(1,6224),(4,6225),(2,6226)]
private def wheel2044At48Caps := absTableU 2 22930 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22930 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(18,6227),(1,6231),(2,6232),(15,6233),(2,6235),(2,6236),(0,6238),(7,6239),(4,6243),(2,6244),(5,6245),(4,6246),(9,6248),(0,6249),(23,6250),(1,6254)]
private def wheel2044At64Caps := absTableU 2 23061 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23061 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(0,6256),(17,6257),(4,6260),(11,6262),(0,6263),(1,6264),(26,6265),(3,6268),(17,6269),(2,6272),(4,6273),(1,6275),(6,6276),(7,6279),(32,6280),(11,6286)]
private def wheel2044At80Caps := absTableU 2 23172 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23172 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(1,6288),(2,6290),(2,6291),(10,6292),(3,6296),(1,6297),(9,6298),(7,6301),(4,6303),(1,6305),(4,6306),(12,6308),(2,6310),(5,6311),(4,6312),(5,6314)]
private def wheel2044At96Caps := absTableU 2 23330 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23330 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(0,6316),(34,6317),(14,6320),(3,6322),(4,6324),(2,6326),(0,6327),(5,6328),(19,6329),(15,6333),(1,6338),(8,6339),(0,6340),(2,6341),(13,6343),(5,6345)]
private def wheel2044At112Caps := absTableU 2 23418 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23418 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(2,6347),(27,6348),(16,6353),(3,6358),(1,6360),(1,6361),(3,6362),(20,6364),(30,6371),(2,6376),(7,6377),(17,6380),(0,6381),(1,6382),(12,6383),(7,6386)]
private def wheel2044At128Caps := absTableU 2 23559 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23559 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(6,6388),(1,6391),(11,6392),(15,6395),(10,6398),(6,6400),(4,6404),(0,6406),(17,6407),(9,6412),(25,6414),(1,6417),(5,6418),(2,6420),(9,6421),(5,6423)]
private def wheel2044At144Caps := absTableU 2 23724 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23724 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(9,6425),(3,6426),(3,6427),(1,6429),(5,6431),(18,6433),(1,6437),(21,6438),(6,6440),(15,6443),(2,6446),(18,6447),(4,6450),(2,6452),(9,6454),(12,6456)]
private def wheel2044At160Caps := absTableU 2 23866 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23866 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(3,6460),(15,6460),(6,6466),(2,6470),(22,6471),(3,6478),(18,6479),(5,6480),(2,6480),(21,6481),(4,6487),(1,6488),(4,6489),(20,6490),(0,6495),(10,6496)]
private def wheel2044At176Caps := absTableU 2 24011 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24011 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(20,6501),(4,6506),(2,6507),(6,6508),(28,6511),(8,6519),(2,6521),(18,6522),(11,6526),(18,6532),(2,6535),(9,6536),(1,6538),(10,6539),(16,6540),(12,6545)]
private def wheel2044At192Caps := absTableU 2 24163 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24163 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(1,6549),(44,6550),(13,6560),(1,6562),(8,6563),(18,6564),(18,6568),(14,6572),(23,6577),(8,6581),(23,6585),(19,6593),(18,6597),(5,6603),(14,6604),(37,6611)]
private def wheel2044At208Caps := absTableU 2 24346 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24346 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(19,6618),(17,6621),(37,6626),(1,6638),(40,6639),(36,6648),(27,6656),(0,6662),(48,6663),(5,6674),(72,6675),(41,6691),(36,6702),(0,6713)]
private def wheel2044At224Caps := absTableU 2 24626 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24626 wheel2044At224Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps,wheel2044At224Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2044At0 item hit
  · exact wheel2044At16 item hit
  · exact wheel2044At32 item hit
  · exact wheel2044At48 item hit
  · exact wheel2044At64 item hit
  · exact wheel2044At80 item hit
  · exact wheel2044At96 item hit
  · exact wheel2044At112 item hit
  · exact wheel2044At128 item hit
  · exact wheel2044At144 item hit
  · exact wheel2044At160 item hit
  · exact wheel2044At176 item hit
  · exact wheel2044At192 item hit
  · exact wheel2044At208 item hit
  · exact wheel2044At224 item hit
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1232770556832000000 260763000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(34,5638),(31,5647),(12,5654),(23,5657),(19,5664),(6,5669),(22,5670),(12,5674),(12,5679),(35,5681),(7,5686),(3,5687),(18,5689),(8,5696),(2,5701),(12,5702),(16,5706),(4,5711),(2,5712),(29,5713),(1,5718),(3,5719),(5,5720),(20,5722),(28,5728),(4,5730),(0,5733),(9,5734),(1,5735),(12,5737),(5,5743),(1,5745),(11,5746),(5,5749),(5,5750),(14,5751),(5,5756),(0,5757),(20,5758),(13,5760),(0,5763),(10,5764),(8,5766),(0,5767),(14,5768),(4,5772),(5,5773),(2,5774),(32,5775),(2,5781),(15,5783),(9,5785),(0,5786),(0,5787),(16,5788),(5,5794),(14,5796),(4,5799),(9,5801),(1,5803),(10,5804),(1,5805),(2,5806),(16,5807),(13,5810),(1,5814),(9,5815),(1,5817),(11,5818),(6,5820),(1,5821),(0,5822),(13,5823),(0,5826),(9,5827),(6,5830),(7,5832),(2,5835),(7,5836),(7,5837),(12,5839),(1,5841),(2,5842),(14,5843),(5,5848),(5,5851),(2,5852),(2,5853),(0,5854),(5,5855),(20,5857),(1,5862),(24,5863),(1,5864),(2,5865),(2,5866),(2,5867),(5,5869),(14,5871),(2,5873),(2,5876),(3,5877),(1,5879),(0,5880),(2,5881),(4,5882),(3,5884),(4,5885),(32,5887),(0,5889),(10,5890),(0,5893),(6,5894),(16,5895),(5,5899),(0,5900),(1,5901),(7,5903),(5,5905),(12,5906),(3,5909),(2,5911),(1,5912),(20,5913),(7,5915),(0,5919),(2,5920),(1,5922),(2,5923),(15,5925),(1,5929),(6,5930),(1,5931),(5,5932),(9,5933),(4,5934),(13,5936),(13,5937),(20,5940),(5,5942),(4,5943),(2,5944),(0,5945),(1,5946),(0,5947),(1,5948),(9,5949),(8,5951),(10,5956),(12,5958),(6,5960),(2,5962),(1,5963),(7,5964),(4,5967),(7,5969),(1,5970),(17,5971),(9,5976),(1,5979),(8,5980),(37,5982),(10,5987),(9,5989),(6,5990),(9,5991),(7,5994),(3,5997),(22,5999),(0,6004),(5,6005),(2,6006),(6,6007),(24,6011),(3,6015),(13,6018),(2,6023),(16,6025),(15,6028),(2,6031),(11,6033),(4,6035),(12,6038),(3,6038),(7,6040),(3,6043),(5,6045),(1,6047),(1,6048),(10,6049),(5,6050),(13,6051),(18,6054),(3,6061),(18,6062),(9,6066),(14,6068),(3,6072),(6,6073),(12,6073),(4,6076),(2,6078),(6,6080),(5,6081),(3,6084),(0,6085),(2,6086),(11,6087),(8,6093),(69,6096),(0,6108),(7,6110),(7,6110),(0,6113),(5,6114),(17,6115),(29,6119),(15,6128),(21,6133),(15,6135),(4,6140),(11,6143),(2,6146),(0,6147),(0,6148),(40,6149),(18,6156),(6,6165),(30,6168),(4,6172),(1,6174),(33,6175),(3,6182),(2,6182),(23,6184),(40,6191),(8,6201),(11,6203),(0,6207),(16,6209),(32,6213),(8,6218),(62,6221),(2,6236),(6,6237),(56,6241),(5,6254),(72,6258),(10,6270),(61,6272),(0,6287)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(34,5638),(31,5647),(12,5654),(23,5657),(19,5664),(6,5669),(22,5670),(12,5674),(12,5679),(35,5681),(7,5686),(3,5687),(18,5689),(8,5696),(2,5701),(12,5702)]
private def wheel2046At0Caps := absTableU 2 20716 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20716 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(16,5706),(4,5711),(2,5712),(29,5713),(1,5718),(3,5719),(5,5720),(20,5722),(28,5728),(4,5730),(0,5733),(9,5734),(1,5735),(12,5737),(5,5743),(1,5745)]
private def wheel2046At16Caps := absTableU 2 20988 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20988 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(11,5746),(5,5749),(5,5750),(14,5751),(5,5756),(0,5757),(20,5758),(13,5760),(0,5763),(10,5764),(8,5766),(0,5767),(14,5768),(4,5772),(5,5773),(2,5774)]
private def wheel2046At32Caps := absTableU 2 21144 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21144 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(32,5775),(2,5781),(15,5783),(9,5785),(0,5786),(0,5787),(16,5788),(5,5794),(14,5796),(4,5799),(9,5801),(1,5803),(10,5804),(1,5805),(2,5806),(16,5807)]
private def wheel2046At48Caps := absTableU 2 21276 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21276 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(13,5810),(1,5814),(9,5815),(1,5817),(11,5818),(6,5820),(1,5821),(0,5822),(13,5823),(0,5826),(9,5827),(6,5830),(7,5832),(2,5835),(7,5836),(7,5837)]
private def wheel2046At64Caps := absTableU 2 21428 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21428 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(12,5839),(1,5841),(2,5842),(14,5843),(5,5848),(5,5851),(2,5852),(2,5853),(0,5854),(5,5855),(20,5857),(1,5862),(24,5863),(1,5864),(2,5865),(2,5866)]
private def wheel2046At80Caps := absTableU 2 21537 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21537 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(2,5867),(5,5869),(14,5871),(2,5873),(2,5876),(3,5877),(1,5879),(0,5880),(2,5881),(4,5882),(3,5884),(4,5885),(32,5887),(0,5889),(10,5890),(0,5893)]
private def wheel2046At96Caps := absTableU 2 21651 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21651 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(6,5894),(16,5895),(5,5899),(0,5900),(1,5901),(7,5903),(5,5905),(12,5906),(3,5909),(2,5911),(1,5912),(20,5913),(7,5915),(0,5919),(2,5920),(1,5922)]
private def wheel2046At112Caps := absTableU 2 21751 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21751 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(2,5923),(15,5925),(1,5929),(6,5930),(1,5931),(5,5932),(9,5933),(4,5934),(13,5936),(13,5937),(20,5940),(5,5942),(4,5943),(2,5944),(0,5945),(1,5946)]
private def wheel2046At128Caps := absTableU 2 21855 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21855 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(0,5947),(1,5948),(9,5949),(8,5951),(10,5956),(12,5958),(6,5960),(2,5962),(1,5963),(7,5964),(4,5967),(7,5969),(1,5970),(17,5971),(9,5976),(1,5979)]
private def wheel2046At144Caps := absTableU 2 21972 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21972 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(8,5980),(37,5982),(10,5987),(9,5989),(6,5990),(9,5991),(7,5994),(3,5997),(22,5999),(0,6004),(5,6005),(2,6006),(6,6007),(24,6011),(3,6015),(13,6018)]
private def wheel2046At160Caps := absTableU 2 22083 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22083 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(2,6023),(16,6025),(15,6028),(2,6031),(11,6033),(4,6035),(12,6038),(3,6038),(7,6040),(3,6043),(5,6045),(1,6047),(1,6048),(10,6049),(5,6050),(13,6051)]
private def wheel2046At176Caps := absTableU 2 22263 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22263 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(18,6054),(3,6061),(18,6062),(9,6066),(14,6068),(3,6072),(6,6073),(12,6073),(4,6076),(2,6078),(6,6080),(5,6081),(3,6084),(0,6085),(2,6086),(11,6087)]
private def wheel2046At192Caps := absTableU 2 22389 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22389 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(8,6093),(69,6096),(0,6108),(7,6110),(7,6110),(0,6113),(5,6114),(17,6115),(29,6119),(15,6128),(21,6133),(15,6135),(4,6140),(11,6143),(2,6146),(0,6147)]
private def wheel2046At208Caps := absTableU 2 22521 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22521 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(0,6148),(40,6149),(18,6156),(6,6165),(30,6168),(4,6172),(1,6174),(33,6175),(3,6182),(2,6182),(23,6184),(40,6191),(8,6201),(11,6203),(0,6207),(16,6209)]
private def wheel2046At224Caps := absTableU 2 22747 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22747 wheel2046At224Qs (by decide +kernel)
private def wheel2046At240Qs : List (ℕ×ℕ) := [(32,6213),(8,6218),(62,6221),(2,6236),(6,6237),(56,6241),(5,6254),(72,6258),(10,6270),(61,6272),(0,6287)]
private def wheel2046At240Caps := absTableU 2 22998 wheel2046At240Qs
private theorem wheel2046At240 : p109.wheel.CapTable wheel2046At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22998 wheel2046At240Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps,wheel2046At240Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2046At0 item hit
  · exact wheel2046At16 item hit
  · exact wheel2046At32 item hit
  · exact wheel2046At48 item hit
  · exact wheel2046At64 item hit
  · exact wheel2046At80 item hit
  · exact wheel2046At96 item hit
  · exact wheel2046At112 item hit
  · exact wheel2046At128 item hit
  · exact wheel2046At144 item hit
  · exact wheel2046At160 item hit
  · exact wheel2046At176 item hit
  · exact wheel2046At192 item hit
  · exact wheel2046At208 item hit
  · exact wheel2046At224 item hit
  · exact wheel2046At240 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1228876100021000000 260176000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(54,5290),(10,5304),(49,5308),(4,5319),(27,5322),(13,5326),(17,5334),(8,5337),(33,5340),(16,5348),(11,5355),(15,5359),(3,5363),(7,5364),(22,5365),(0,5370),(20,5371),(1,5375),(5,5376),(15,5379),(25,5381),(4,5389),(6,5390),(2,5392),(8,5394),(11,5397),(7,5399),(1,5403),(0,5404),(10,5405),(1,5408),(25,5409),(2,5413),(6,5414),(2,5415),(15,5416),(6,5421),(4,5424),(1,5425),(26,5426),(17,5430),(0,5433),(6,5434),(1,5436),(1,5437),(18,5438),(19,5440),(11,5442),(4,5446),(15,5448),(2,5451),(1,5452),(2,5453),(18,5455),(5,5460),(11,5463),(2,5466),(0,5468),(5,5469),(10,5473),(0,5475),(1,5477),(33,5479),(7,5481),(2,5482),(0,5483),(2,5484),(4,5485),(2,5487),(20,5488),(3,5491),(1,5492),(2,5493),(2,5494),(8,5496),(25,5497),(1,5501),(2,5502),(5,5503),(4,5506),(2,5507),(5,5508),(0,5511),(13,5512),(1,5514),(2,5516),(1,5517),(1,5518),(5,5519),(12,5520),(4,5521),(2,5522),(3,5524),(1,5525),(2,5526),(0,5527),(13,5528),(6,5530),(17,5532),(1,5535),(3,5536),(2,5537),(4,5538),(5,5539),(3,5541),(2,5542),(1,5543),(3,5544),(1,5545),(1,5546),(10,5547),(19,5549),(1,5553),(6,5555),(0,5556),(8,5557),(12,5561),(2,5563),(6,5564),(0,5567),(18,5568),(14,5570),(6,5572),(18,5573),(1,5576),(1,5577),(4,5578),(2,5580),(14,5582),(3,5585),(2,5586),(1,5587),(1,5588),(5,5589),(14,5593),(12,5595),(8,5599),(1,5600),(8,5601),(8,5605),(3,5607),(16,5611),(1,5613),(1,5614),(4,5615),(17,5616),(6,5618),(22,5620),(1,5625),(4,5626),(1,5629),(14,5630),(3,5632),(6,5634),(1,5636),(5,5637),(14,5639),(11,5640),(7,5645),(11,5647),(5,5649),(3,5650),(4,5651),(13,5652),(5,5654),(7,5656),(2,5657),(1,5658),(9,5659),(5,5661),(5,5664),(1,5666),(2,5667),(33,5668),(8,5674),(8,5676),(1,5678),(23,5679),(20,5686),(9,5687),(9,5690),(7,5692),(4,5695),(2,5698),(4,5699),(2,5700),(21,5702),(12,5710),(3,5714),(2,5715),(7,5716),(37,5720),(3,5725),(9,5727),(4,5729),(4,5731),(29,5733),(0,5735),(1,5736),(11,5738),(6,5741),(8,5744),(16,5749),(11,5753),(9,5755),(11,5757),(14,5762),(4,5764),(0,5764),(50,5765),(8,5778),(1,5780),(32,5780),(2,5786),(15,5787),(12,5791),(65,5793),(1,5812),(37,5812),(0,5822),(8,5823),(16,5824),(3,5828),(62,5828),(13,5846),(18,5848),(29,5855),(3,5865),(67,5866),(19,5880),(47,5890),(0,5898)]
def C2048 := absTableU 2 19355 qs2048
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1226812067613000000 259591000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p97.wheel.CapTable C2048 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19355 qs2048 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(44,4954),(10,4965),(40,4968),(5,4978),(7,4979),(41,4981),(7,4992),(14,4993),(46,4995),(4,5006),(0,5007),(1,5008),(47,5009),(3,5023),(4,5024),(9,5025),(31,5028),(1,5035),(1,5036),(8,5037),(5,5039),(1,5040),(9,5043),(2,5047),(14,5051),(10,5054),(0,5056),(1,5057),(12,5058),(1,5059),(2,5060),(19,5061),(3,5064),(3,5065),(16,5067),(0,5071),(4,5072),(3,5073),(2,5075),(1,5076),(5,5077),(0,5078),(2,5079),(9,5080),(1,5083),(1,5084),(22,5085),(1,5086),(4,5087),(0,5088),(2,5089),(13,5090),(0,5093),(4,5094),(1,5095),(22,5096),(7,5100),(2,5102),(11,5103),(2,5105),(4,5106),(1,5107),(5,5108),(2,5110),(6,5111),(2,5113),(24,5114),(4,5115),(3,5117),(5,5119),(1,5121),(15,5122),(9,5126),(2,5128),(1,5129),(2,5130),(5,5131),(0,5134),(1,5135),(9,5136),(1,5139),(15,5140),(4,5141),(9,5143),(7,5146),(0,5147),(4,5148),(2,5149),(0,5150),(1,5151),(2,5152),(0,5154),(7,5155),(8,5156),(2,5157),(0,5158),(3,5159),(13,5160),(13,5161),(2,5163),(3,5164),(13,5165),(6,5168),(2,5170),(5,5172),(4,5174),(0,5175),(4,5176),(11,5178),(12,5182),(1,5183),(2,5184),(0,5185),(22,5186),(2,5191),(0,5192),(5,5193),(2,5195),(2,5196),(1,5197),(12,5198),(1,5199),(2,5200),(14,5201),(3,5203),(4,5206),(1,5207),(2,5208),(4,5209),(16,5210),(0,5214),(13,5215),(5,5217),(1,5219),(10,5220),(6,5223),(12,5226),(6,5227),(5,5230),(5,5231),(10,5232),(3,5233),(5,5234),(7,5235),(5,5237),(3,5238),(2,5239),(5,5240),(4,5243),(3,5244),(2,5245),(20,5246),(21,5252),(9,5256),(1,5257),(4,5258),(2,5259),(1,5261),(14,5262),(0,5265),(17,5266),(3,5270),(14,5271),(9,5273),(7,5275),(9,5277),(6,5279),(1,5281),(5,5282),(5,5285),(2,5286),(0,5287),(3,5289),(2,5290),(15,5291),(0,5295),(22,5296),(8,5301),(8,5303),(1,5306),(2,5307),(9,5308),(16,5311),(1,5313),(1,5314),(14,5315),(3,5318),(4,5319),(8,5322),(18,5324),(10,5326),(7,5332),(4,5335),(2,5336),(4,5336),(8,5337),(11,5340),(2,5343),(0,5344),(17,5345),(8,5348),(2,5351),(4,5352),(6,5355),(11,5357),(8,5362),(14,5363),(9,5367),(31,5368),(5,5375),(17,5378),(1,5381),(0,5382),(1,5383),(11,5384),(5,5385),(2,5388),(24,5389),(14,5398),(3,5401),(13,5403),(1,5408),(3,5409),(21,5410),(14,5413),(0,5418),(9,5418),(2,5419),(47,5421),(5,5432),(5,5432),(8,5434),(39,5437),(0,5442),(2,5442),(57,5443),(3,5461),(1,5462),(19,5464),(6,5472),(28,5474),(62,5481),(5,5493),(17,5496),(37,5499),(58,5510),(3,5525),(0,5527)]
def C2050 := absTableU 2 18027 qs2050
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1222464598823000000 259008000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p97.wheel.CapTable C2050 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18027 qs2050 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(42,4645),(3,4658),(49,4660),(8,4670),(10,4671),(32,4673),(0,4684),(1,4685),(20,4686),(12,4692),(2,4697),(18,4698),(33,4700),(0,4706),(7,4707),(9,4708),(31,4710),(23,4716),(2,4722),(5,4723),(14,4724),(26,4730),(8,4736),(3,4740),(1,4742),(26,4743),(5,4745),(9,4748),(10,4752),(4,4755),(1,4759),(10,4760),(2,4762),(8,4763),(17,4764),(1,4768),(20,4769),(4,4773),(4,4775),(5,4777),(3,4778),(17,4781),(3,4784),(3,4786),(25,4787),(2,4791),(3,4792),(3,4794),(16,4795),(0,4798),(3,4799),(22,4801),(7,4806),(7,4811),(3,4813),(6,4814),(13,4815),(7,4817),(10,4820),(6,4823),(2,4825),(3,4826),(4,4827),(22,4828),(10,4832),(8,4835),(0,4836),(1,4837),(6,4838),(4,4839),(1,4840),(4,4841),(1,4842),(2,4843),(2,4845),(5,4847),(9,4851),(2,4853),(1,4855),(2,4856),(8,4857),(8,4860),(0,4861),(4,4862),(3,4864),(6,4865),(2,4866),(1,4867),(0,4868),(0,4869),(2,4870),(2,4871),(11,4872),(0,4873),(1,4874),(17,4875),(5,4878),(0,4880),(2,4881),(4,4882),(0,4883),(5,4884),(8,4885),(1,4887),(6,4888),(10,4890),(2,4893),(5,4894),(3,4895),(4,4896),(0,4897),(1,4898),(3,4899),(14,4900),(13,4902),(6,4905),(13,4906),(2,4907),(8,4909),(10,4914),(7,4916),(2,4917),(1,4919),(5,4920),(18,4923),(1,4925),(7,4926),(6,4930),(20,4932),(2,4935),(9,4936),(2,4937),(2,4938),(2,4939),(23,4941),(1,4946),(6,4947),(1,4950),(6,4951),(17,4952),(1,4953),(0,4954),(12,4955),(3,4956),(5,4956),(14,4958),(5,4963),(2,4965),(7,4966),(13,4968),(10,4970),(11,4972),(9,4977),(9,4979),(9,4982),(2,4983),(11,4985),(14,4986),(22,4992),(1,4995),(1,4996),(0,4997),(7,4998),(26,5002),(6,5005),(12,5006),(1,5012),(34,5013),(5,5021),(14,5023),(15,5028),(2,5029),(5,5030),(3,5032),(10,5034),(8,5037),(6,5039),(0,5043),(9,5043),(29,5047),(1,5057),(13,5058),(6,5060),(24,5062),(0,5067),(16,5068),(6,5072),(1,5075),(11,5075),(41,5079),(12,5087),(15,5091),(1,5095),(9,5096),(16,5098),(6,5102),(49,5103),(40,5115),(8,5125),(6,5127),(12,5128),(44,5132),(57,5145),(29,5161),(27,5165),(0,5173)]
def C2052 := absTableU 2 16824 qs2052
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1219633191210000000 258427000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p97.wheel.CapTable C2052 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16824 qs2052 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(40,4353),(14,4365),(30,4368),(2,4377),(22,4378),(20,4384),(1,4389),(6,4390),(25,4392),(1,4400),(14,4401),(12,4403),(7,4407),(11,4410),(4,4412),(4,4413),(3,4415),(14,4417),(3,4420),(9,4422),(0,4424),(25,4425),(14,4430),(1,4432),(5,4433),(18,4434),(17,4437),(1,4445),(4,4446),(0,4447),(8,4448),(14,4449),(10,4451),(12,4453),(8,4456),(11,4457),(2,4459),(4,4461),(2,4462),(5,4463),(21,4465),(3,4474),(1,4475),(4,4476),(7,4477),(1,4481),(19,4482),(2,4483),(4,4484),(3,4485),(2,4486),(14,4488),(6,4491),(10,4494),(4,4496),(3,4497),(2,4500),(0,4501),(1,4502),(7,4504),(34,4507),(1,4509),(3,4510),(1,4512),(7,4513),(22,4515),(1,4520),(20,4521),(4,4523),(1,4524),(5,4525),(6,4526),(1,4528),(2,4529),(2,4530),(5,4532),(7,4535),(0,4536),(2,4537),(14,4538),(15,4541),(2,4544),(3,4545),(3,4546),(1,4548),(23,4549),(2,4552),(2,4553),(6,4554),(4,4556),(0,4557),(1,4558),(4,4559),(7,4561),(5,4563),(4,4564),(6,4567),(22,4568),(0,4572),(7,4573),(2,4575),(0,4577),(12,4578),(4,4581),(14,4583),(4,4588),(11,4589),(0,4591),(1,4592),(4,4593),(4,4594),(1,4596),(17,4597),(0,4599),(1,4600),(3,4601),(7,4602),(2,4603),(9,4604),(2,4606),(4,4607),(2,4609),(10,4610),(34,4614),(7,4623),(5,4625),(12,4627),(15,4628),(3,4633),(0,4634),(1,4635),(14,4636),(8,4639),(11,4642),(0,4645),(0,4646),(4,4648),(10,4649),(6,4650),(8,4653),(3,4656),(4,4657),(3,4658),(1,4660),(1,4662),(11,4663),(2,4664),(17,4665),(2,4666),(1,4668),(13,4669),(11,4671),(1,4672),(8,4673),(0,4675),(1,4676),(6,4677),(8,4680),(1,4682),(6,4683),(16,4687),(2,4690),(2,4692),(6,4693),(1,4695),(19,4696),(10,4700),(16,4703),(9,4705),(7,4707),(5,4708),(3,4710),(1,4710),(14,4711),(2,4713),(20,4714),(7,4718),(18,4722),(9,4727),(22,4729),(12,4734),(4,4739),(2,4741),(31,4743),(15,4748),(10,4753),(24,4759),(12,4764),(6,4766),(16,4769),(15,4772),(33,4778),(18,4787),(17,4790),(16,4795),(17,4798),(50,4804),(2,4817),(25,4819),(26,4826),(53,4831),(0,4847)]
def C2054 := absTableU 2 15694 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1215846344666000000 257847000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15694 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(42,4082),(28,4093),(4,4102),(22,4104),(14,4113),(22,4115),(1,4121),(18,4122),(8,4126),(3,4129),(22,4131),(0,4137),(10,4138),(4,4141),(7,4142),(9,4146),(6,4148),(20,4150),(3,4154),(5,4156),(1,4159),(17,4160),(8,4162),(17,4165),(5,4169),(2,4170),(0,4171),(16,4172),(3,4174),(13,4176),(4,4178),(1,4181),(4,4182),(0,4183),(8,4184),(19,4187),(2,4191),(8,4193),(7,4194),(1,4195),(5,4196),(11,4199),(1,4203),(0,4204),(18,4205),(1,4209),(1,4211),(0,4212),(0,4213),(12,4214),(2,4215),(8,4216),(13,4219),(1,4221),(1,4222),(3,4223),(2,4224),(6,4225),(4,4226),(1,4227),(10,4228),(1,4230),(1,4231),(8,4232),(18,4235),(2,4237),(1,4238),(18,4239),(1,4242),(8,4243),(0,4246),(1,4247),(6,4248),(4,4249),(4,4251),(2,4253),(9,4254),(2,4255),(14,4256),(2,4258),(11,4260),(8,4261),(0,4262),(1,4263),(5,4264),(0,4265),(1,4266),(2,4267),(23,4268),(11,4272),(6,4274),(11,4276),(2,4278),(2,4279),(2,4280),(13,4283),(0,4285),(11,4286),(16,4289),(2,4295),(0,4296),(10,4297),(8,4300),(8,4301),(3,4304),(10,4305),(3,4308),(5,4309),(1,4310),(5,4311),(11,4312),(6,4313),(3,4316),(7,4317),(5,4318),(7,4321),(17,4323),(12,4329),(1,4332),(2,4334),(0,4335),(16,4337),(2,4340),(11,4341),(17,4343),(2,4345),(0,4346),(10,4347),(6,4349),(4,4351),(3,4352),(2,4354),(2,4355),(17,4357),(8,4359),(4,4363),(0,4365),(9,4366),(7,4367),(3,4370),(3,4372),(2,4374),(0,4375),(14,4376),(1,4377),(14,4378),(0,4381),(5,4382),(16,4383),(5,4388),(2,4389),(0,4391),(15,4391),(14,4395),(15,4400),(2,4403),(17,4404),(9,4409),(2,4411),(9,4412),(1,4415),(2,4416),(2,4418),(1,4418),(19,4419),(22,4423),(8,4430),(12,4431),(26,4432),(7,4437),(2,4440),(1,4441),(12,4443),(21,4448),(18,4451),(15,4455),(13,4457),(27,4461),(6,4470),(5,4473),(1,4475),(5,4476),(31,4478),(11,4484),(4,4488),(40,4490),(7,4502),(49,4507),(2,4515),(3,4515),(41,4517),(49,4523),(0,4539)]
def C2056 := absTableU 2 14658 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1212730485014000000 257269000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14658 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(19,3822),(20,3826),(9,3831),(19,3832),(8,3837),(3,3839),(15,3842),(12,3846),(14,3847),(4,3853),(1,3854),(5,3855),(4,3856),(20,3858),(3,3861),(2,3863),(23,3864),(1,3869),(12,3870),(4,3873),(8,3874),(21,3877),(1,3878),(11,3880),(2,3884),(11,3885),(6,3887),(5,3890),(10,3892),(9,3893),(5,3894),(6,3896),(6,3898),(8,3900),(1,3904),(26,3905),(0,3910),(8,3911),(0,3913),(1,3914),(3,3915),(11,3916),(20,3918),(1,3922),(2,3923),(4,3924),(2,3925),(1,3926),(1,3927),(18,3928),(1,3933),(1,3934),(4,3935),(2,3936),(6,3937),(1,3940),(8,3942),(11,3943),(1,3944),(2,3945),(0,3946),(5,3947),(9,3949),(2,3951),(1,3953),(1,3954),(5,3955),(15,3956),(1,3957),(12,3958),(4,3961),(0,3962),(14,3963),(1,3965),(2,3966),(0,3967),(5,3968),(1,3969),(2,3970),(4,3971),(10,3972),(7,3975),(6,3976),(17,3979),(2,3983),(13,3984),(0,3986),(1,3987),(6,3988),(2,3989),(1,3991),(2,3992),(2,3993),(2,3994),(8,3995),(12,3997),(4,3999),(0,4000),(5,4001),(4,4002),(3,4004),(7,4005),(11,4007),(0,4010),(1,4011),(5,4012),(5,4015),(2,4017),(11,4018),(7,4021),(1,4024),(2,4025),(13,4026),(0,4028),(16,4029),(2,4033),(1,4034),(9,4035),(0,4036),(1,4037),(1,4038),(15,4039),(6,4042),(9,4043),(6,4045),(5,4046),(9,4048),(10,4049),(2,4052),(3,4054),(7,4055),(5,4057),(1,4059),(1,4061),(30,4062),(9,4067),(0,4068),(1,4069),(1,4070),(6,4071),(18,4072),(1,4075),(11,4075),(2,4077),(5,4079),(2,4080),(5,4081),(5,4084),(3,4086),(1,4087),(1,4088),(9,4088),(15,4091),(13,4093),(1,4096),(0,4097),(4,4097),(3,4099),(12,4101),(4,4105),(2,4106),(13,4109),(7,4114),(2,4114),(4,4115),(8,4118),(8,4120),(9,4121),(2,4124),(7,4125),(8,4126),(16,4129),(7,4134),(1,4136),(0,4137),(7,4138),(14,4140),(0,4144),(2,4146),(6,4147),(7,4148),(1,4151),(32,4152),(9,4161),(10,4162),(2,4163),(5,4165),(8,4167),(15,4168),(34,4173),(8,4180),(0,4183),(1,4184),(2,4185),(26,4186),(12,4193),(26,4195),(12,4205),(5,4206),(44,4209),(10,4221),(24,4225),(7,4230),(1,4233),(45,4234),(10,4242),(34,4246),(0,4256)]
def C2058 := absTableU 2 13615 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1207861030346000000 256693000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13615 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux207WheelTails.admiss Aux207WheelTails.degree 208 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux207LightWAt1900t2302Part9
end
end

-- SmoothPrices.MiddleAux.R207.Physical360
section
namespace ClosedCusp.Aux207Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207Receipt1700.paid pe
  · exact Aux207Receipt1704.paid pe
  · exact Aux207Receipt1708.paid pe
  · exact Aux207Receipt1712.paid pe
  · exact Aux207Receipt1716.paid pe
  · exact Aux207Receipt1720.paid pe
  · exact Aux207Receipt1724.paid pe
  · exact Aux207Receipt1728.paid pe
  · exact Aux207Receipt1732.paid pe
  · exact Aux207Receipt1736.paid pe
  · exact Aux207Receipt1740.paid pe
  · exact Aux207Receipt1744.paid pe
  · exact Aux207Receipt1748.paid pe
  · exact Aux207Receipt1752.paid pe
  · exact Aux207Receipt1756.paid pe
  · exact Aux207Receipt1760.paid pe
  · exact Aux207Receipt1764.paid pe
  · exact Aux207Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207Receipt1772.paid pe
  · exact Aux207Receipt1776.paid pe
  · exact Aux207Receipt1780.paid pe
  · exact Aux207Receipt1784.paid pe
  · exact Aux207Receipt1788.paid pe
  · exact Aux207PureFixed1792.paid pe
  · exact Aux207PureFixed1796.paid pe
  · exact Aux207PureFixed1800.paid pe
  · exact Aux207PureFixed1804.paid pe
  · exact Aux207PureFixed1808.paid pe
  · exact Aux207PureFixed1812.paid pe
  · exact Aux207PureFixed1816.paid pe
  · exact Aux207PureFixed1820.paid pe
  · exact Aux207PureFixed1824.paid pe
  · exact Aux207PureFixed1828.paid pe
  · exact Aux207PureFixed1832.paid pe
  · exact Aux207PureFixed1836.paid pe
  · exact Aux207PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207PureFixed1844.paid pe
  · exact Aux207PureFixed1848.paid pe
  · exact Aux207PureFixed1852.paid pe
  · exact Aux207PureFixed1856.paid pe
  · exact Aux207PureFixed1860.paid pe
  · exact Aux207PureFixed1864.paid pe
  · exact Aux207PureFixed1868.paid pe
  · exact Aux207PureFixed1872.paid pe
  · exact Aux207PureFixed1876.paid pe
  · exact Aux207PureFixed1880.paid pe
  · exact Aux207PureFixed1884.paid pe
  · exact Aux207PureFixed1888.paid pe
  · exact Aux207PureFixed1892.paid pe
  · exact Aux207PureFixed1896.paid pe
  · exact Aux207LightWAt1900t2302Part0.paid1900
  · exact Aux207LightWAt1900t2302Part0.paid1902
  · exact Aux207LightWAt1900t2302Part0.paid1904
  · exact Aux207LightWAt1900t2302Part0.paid1906
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part0.paid1908
  · exact Aux207LightWAt1900t2302Part0.paid1910
  · exact Aux207LightWAt1900t2302Part0.paid1912
  · exact Aux207LightWAt1900t2302Part0.paid1914
  · exact Aux207LightWAt1900t2302Part1.paid1916
  · exact Aux207LightWAt1900t2302Part1.paid1918
  · exact Aux207LightWAt1900t2302Part1.paid1920
  · exact Aux207LightWAt1900t2302Part1.paid1922
  · exact Aux207LightWAt1900t2302Part1.paid1924
  · exact Aux207LightWAt1900t2302Part1.paid1926
  · exact Aux207LightWAt1900t2302Part1.paid1928
  · exact Aux207LightWAt1900t2302Part1.paid1930
  · exact Aux207LightWAt1900t2302Part2.paid1932
  · exact Aux207LightWAt1900t2302Part2.paid1934
  · exact Aux207LightWAt1900t2302Part2.paid1936
  · exact Aux207LightWAt1900t2302Part2.paid1938
  · exact Aux207LightWAt1900t2302Part2.paid1940
  · exact Aux207LightWAt1900t2302Part2.paid1942
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part2.paid1944
  · exact Aux207LightWAt1900t2302Part2.paid1946
  · exact Aux207LightWAt1900t2302Part3.paid1948
  · exact Aux207LightWAt1900t2302Part3.paid1950
  · exact Aux207LightWAt1900t2302Part3.paid1952
  · exact Aux207LightWAt1900t2302Part3.paid1954
  · exact Aux207LightWAt1900t2302Part3.paid1956
  · exact Aux207LightWAt1900t2302Part3.paid1958
  · exact Aux207LightWAt1900t2302Part3.paid1960
  · exact Aux207LightWAt1900t2302Part3.paid1962
  · exact Aux207LightWAt1900t2302Part4.paid1964
  · exact Aux207LightWAt1900t2302Part4.paid1966
  · exact Aux207LightWAt1900t2302Part4.paid1968
  · exact Aux207LightWAt1900t2302Part4.paid1970
  · exact Aux207LightWAt1900t2302Part4.paid1972
  · exact Aux207LightWAt1900t2302Part4.paid1974
  · exact Aux207LightWAt1900t2302Part4.paid1976
  · exact Aux207LightWAt1900t2302Part4.paid1978
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part5.paid1980
  · exact Aux207LightWAt1900t2302Part5.paid1982
  · exact Aux207LightWAt1900t2302Part5.paid1984
  · exact Aux207LightWAt1900t2302Part5.paid1986
  · exact Aux207LightWAt1900t2302Part5.paid1988
  · exact Aux207LightWAt1900t2302Part5.paid1990
  · exact Aux207LightWAt1900t2302Part5.paid1992
  · exact Aux207LightWAt1900t2302Part5.paid1994
  · exact Aux207LightWAt1900t2302Part6.paid1996
  · exact Aux207LightWAt1900t2302Part6.paid1998
  · exact Aux207LightWAt1900t2302Part6.paid2000
  · exact Aux207LightWAt1900t2302Part6.paid2002
  · exact Aux207LightWAt1900t2302Part6.paid2004
  · exact Aux207LightWAt1900t2302Part6.paid2006
  · exact Aux207LightWAt1900t2302Part6.paid2008
  · exact Aux207LightWAt1900t2302Part6.paid2010
  · exact Aux207LightWAt1900t2302Part7.paid2012
  · exact Aux207LightWAt1900t2302Part7.paid2014
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part7.paid2016
  · exact Aux207LightWAt1900t2302Part7.paid2018
  · exact Aux207LightWAt1900t2302Part7.paid2020
  · exact Aux207LightWAt1900t2302Part7.paid2022
  · exact Aux207LightWAt1900t2302Part7.paid2024
  · exact Aux207LightWAt1900t2302Part7.paid2026
  · exact Aux207LightWAt1900t2302Part8.paid2028
  · exact Aux207LightWAt1900t2302Part8.paid2030
  · exact Aux207LightWAt1900t2302Part8.paid2032
  · exact Aux207LightWAt1900t2302Part8.paid2034
  · exact Aux207LightWAt1900t2302Part8.paid2036
  · exact Aux207LightWAt1900t2302Part8.paid2038
  · exact Aux207LightWAt1900t2302Part8.paid2040
  · exact Aux207LightWAt1900t2302Part8.paid2042
  · exact Aux207LightWAt1900t2302Part9.paid2044
  · exact Aux207LightWAt1900t2302Part9.paid2046
  · exact Aux207LightWAt1900t2302Part9.paid2048
  · exact Aux207LightWAt1900t2302Part9.paid2050
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part9.paid2052
  · exact Aux207LightWAt1900t2302Part9.paid2054
  · exact Aux207LightWAt1900t2302Part9.paid2056
  · exact Aux207LightWAt1900t2302Part9.paid2058
  · exact Aux207LightWAt1900t2302Part10.paid2060
  · exact Aux207LightWAt1900t2302Part10.paid2062
  · exact Aux207LightWAt1900t2302Part10.paid2064
  · exact Aux207LightWAt1900t2302Part10.paid2066
  · exact Aux207LightWAt1900t2302Part10.paid2068
  · exact Aux207LightWAt1900t2302Part10.paid2070
  · exact Aux207LightWAt1900t2302Part10.paid2072
  · exact Aux207LightWAt1900t2302Part10.paid2074
  · exact Aux207LightWAt1900t2302Part11.paid2076
  · exact Aux207LightWAt1900t2302Part11.paid2078
  · exact Aux207LightWAt1900t2302Part11.paid2080
  · exact Aux207LightWAt1900t2302Part11.paid2082
  · exact Aux207LightWAt1900t2302Part11.paid2084
  · exact Aux207LightWAt1900t2302Part11.paid2086
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part11.paid2088
  · exact Aux207LightWAt1900t2302Part11.paid2090
  · exact Aux207LightWAt1900t2302Part12.paid2092
  · exact Aux207LightWAt1900t2302Part12.paid2094
  · exact Aux207LightWAt1900t2302Part12.paid2096
  · exact Aux207LightWAt1900t2302Part12.paid2098
  · exact Aux207LightWAt1900t2302Part12.paid2100
  · exact Aux207LightWAt1900t2302Part12.paid2102
  · exact Aux207LightWAt1900t2302Part12.paid2104
  · exact Aux207LightWAt1900t2302Part12.paid2106
  · exact Aux207LightWAt1900t2302Part13.paid2108
  · exact Aux207LightWAt1900t2302Part13.paid2110
  · exact Aux207LightWAt1900t2302Part13.paid2112
  · exact Aux207LightWAt1900t2302Part13.paid2114
  · exact Aux207LightWAt1900t2302Part13.paid2116
  · exact Aux207LightWAt1900t2302Part13.paid2118
  · exact Aux207LightWAt1900t2302Part13.paid2120
  · exact Aux207LightWAt1900t2302Part13.paid2122
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part14.paid2124
  · exact Aux207LightWAt1900t2302Part14.paid2126
  · exact Aux207LightWAt1900t2302Part14.paid2128
  · exact Aux207LightWAt1900t2302Part14.paid2130
  · exact Aux207LightWAt1900t2302Part14.paid2132
  · exact Aux207LightWAt1900t2302Part14.paid2134
  · exact Aux207LightWAt1900t2302Part14.paid2136
  · exact Aux207LightWAt1900t2302Part14.paid2138
  · exact Aux207LightWAt1900t2302Part15.paid2140
  · exact Aux207LightWAt1900t2302Part15.paid2142
  · exact Aux207LightWAt1900t2302Part15.paid2144
  · exact Aux207LightWAt1900t2302Part15.paid2146
  · exact Aux207LightWAt1900t2302Part15.paid2148
  · exact Aux207LightWAt1900t2302Part15.paid2150
  · exact Aux207LightWAt1900t2302Part15.paid2152
  · exact Aux207LightWAt1900t2302Part15.paid2154
  · exact Aux207LightWAt1900t2302Part16.paid2156
  · exact Aux207LightWAt1900t2302Part16.paid2158
end ClosedCusp.Aux207Funding
end

-- SmoothPrices.MiddleAux.R207.Physical540
section
namespace ClosedCusp.Aux207Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part16.paid2160
  · exact Aux207LightWAt1900t2302Part16.paid2162
  · exact Aux207LightWAt1900t2302Part16.paid2164
  · exact Aux207LightWAt1900t2302Part16.paid2166
  · exact Aux207LightWAt1900t2302Part16.paid2168
  · exact Aux207LightWAt1900t2302Part16.paid2170
  · exact Aux207LightWAt1900t2302Part17.paid2172
  · exact Aux207LightWAt1900t2302Part17.paid2174
  · exact Aux207LightWAt1900t2302Part17.paid2176
  · exact Aux207LightWAt1900t2302Part17.paid2178
  · exact Aux207LightWAt1900t2302Part17.paid2180
  · exact Aux207LightWAt1900t2302Part17.paid2182
  · exact Aux207LightWAt1900t2302Part17.paid2184
  · exact Aux207LightWAt1900t2302Part17.paid2186
  · exact Aux207LightWAt1900t2302Part18.paid2188
  · exact Aux207LightWAt1900t2302Part18.paid2190
  · exact Aux207LightWAt1900t2302Part18.paid2192
  · exact Aux207LightWAt1900t2302Part18.paid2194
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part18.paid2196
  · exact Aux207LightWAt1900t2302Part18.paid2198
  · exact Aux207LightWAt1900t2302Part18.paid2200
  · exact Aux207LightWAt1900t2302Part18.paid2202
  · exact Aux207LightWAt1900t2302Part19.paid2204
  · exact Aux207LightWAt1900t2302Part19.paid2206
  · exact Aux207LightWAt1900t2302Part19.paid2208
  · exact Aux207LightWAt1900t2302Part19.paid2210
  · exact Aux207LightWAt1900t2302Part19.paid2212
  · exact Aux207LightWAt1900t2302Part19.paid2214
  · exact Aux207LightWAt1900t2302Part19.paid2216
  · exact Aux207LightWAt1900t2302Part19.paid2218
  · exact Aux207LightWAt1900t2302Part20.paid2220
  · exact Aux207LightWAt1900t2302Part20.paid2222
  · exact Aux207LightWAt1900t2302Part20.paid2224
  · exact Aux207LightWAt1900t2302Part20.paid2226
  · exact Aux207LightWAt1900t2302Part20.paid2228
  · exact Aux207LightWAt1900t2302Part20.paid2230
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part20.paid2232
  · exact Aux207LightWAt1900t2302Part20.paid2234
  · exact Aux207LightWAt1900t2302Part21.paid2236
  · exact Aux207LightWAt1900t2302Part21.paid2238
  · exact Aux207LightWAt1900t2302Part21.paid2240
  · exact Aux207LightWAt1900t2302Part21.paid2242
  · exact Aux207LightWAt1900t2302Part21.paid2244
  · exact Aux207LightWAt1900t2302Part21.paid2246
  · exact Aux207LightWAt1900t2302Part21.paid2248
  · exact Aux207LightWAt1900t2302Part21.paid2250
  · exact Aux207LightWAt1900t2302Part22.paid2252
  · exact Aux207LightWAt1900t2302Part22.paid2254
  · exact Aux207LightWAt1900t2302Part22.paid2256
  · exact Aux207LightWAt1900t2302Part22.paid2258
  · exact Aux207LightWAt1900t2302Part22.paid2260
  · exact Aux207LightWAt1900t2302Part22.paid2262
  · exact Aux207LightWAt1900t2302Part22.paid2264
  · exact Aux207LightWAt1900t2302Part22.paid2266
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 612) :
    PrimeHeightJob Aux207.row Aux207.job (Aux207.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux207LightWAt1900t2302Part23.paid2268
  · exact Aux207LightWAt1900t2302Part23.paid2270
  · exact Aux207LightWAt1900t2302Part23.paid2272
  · exact Aux207LightWAt1900t2302Part23.paid2274
  · exact Aux207LightWAt1900t2302Part23.paid2276
  · exact Aux207LightWAt1900t2302Part23.paid2278
  · exact Aux207LightWAt1900t2302Part23.paid2280
  · exact Aux207LightWAt1900t2302Part23.paid2282
  · exact Aux207LightWAt1900t2302Part24.paid2284
  · exact Aux207LightWAt1900t2302Part24.paid2286
  · exact Aux207LightWAt1900t2302Part24.paid2288
  · exact Aux207LightWAt1900t2302Part24.paid2290
  · exact Aux207LightWAt1900t2302Part24.paid2292
  · exact Aux207LightWAt1900t2302Part24.paid2294
  · exact Aux207LightWAt1900t2302Part24.paid2296
  · exact Aux207LightWAt1900t2302Part24.paid2298
  · exact Aux207LightWAt1900t2302Part25.paid2300
  · exact Aux207LightWAt1900t2302Part25.paid2302
end ClosedCusp.Aux207Funding
end

-- SmoothPrices.MiddleAux.R207.Complete
section
namespace ClosedCusp.Aux207Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux207
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=612 := by decide +kernel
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
    exact block594 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row NativeFunding25.gain :=
  Aux207.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (NativeFunding25.credit pe) (by decide +kernel) NativeFunding25.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (210:ℚ) at ht
  have e : 210=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux207Funding
namespace ClosedCusp.Aux207Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 207 208 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux207Funding
end
