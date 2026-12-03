import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step1968 := priorityStep (10479153333333333333333347/12480000000000000000000000) (50338817333333333333333399/59904000000000000000000000) 1395146256648000000 246886000000 772691116000000
private def c1968g0 := [(1209728,133655),(1234496,136531),(1259104,139330),(1290368,142103),(1319200,145573),(1354272,148841),(1358464,149508)]
private theorem c1968g0OK : p281.wheel.CapTable c1968g0 :=
  recover c1968g0 [(1209728,131903),(1234496,134741),(1259104,137506),(1290368,140235),(1319200,143663),(1354272,146882),(1358464,147541)] [(34,504),(172,505),(209,506),(508,624),(195,509),(511,624),(152,511)] (by decide +kernel) (by decide +kernel)
def box1968 := c1968g0
theorem paid1968 : PrimeHeightJob row job step1968 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1968g0OK row admiss degree 218 rfl .leaf job step1968 rfl (by decide +kernel) (by decide +kernel)
def step1970 := priorityStep (50338817333333333333333399/59904000000000000000000000) (125944246666666666666666831/149760000000000000000000000) 1393919229996000000 246314000000 772094525000000
private def c1970g0 := [(1123936,124920),(1146432,127498),(1174080,130037),(1200896,133180),(1229472,135742),(1257120,139045),(1262080,139739)]
private theorem c1970g0OK : p281.wheel.CapTable c1970g0 :=
  recover c1970g0 [(1123936,123292),(1146432,125836),(1174080,128335),(1200896,131441),(1229472,133961),(1257120,137224),(1262080,137911)] [(175,499),(210,500),(119,502),(208,503),(67,505),(196,506),(224,506)] (by decide +kernel) (by decide +kernel)
def box1970 := c1970g0
theorem paid1970 : PrimeHeightJob row job step1970 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1970g0OK row admiss degree 218 rfl .leaf job step1970 rfl (by decide +kernel) (by decide +kernel)
def step1972 := priorityStep (125944246666666666666666831/149760000000000000000000000) (84027633333333333333333443/99840000000000000000000000) 1393103519295000000 245744000000 771498855000000
private def c1972g0 := [(1048352,116652),(1072448,119566),(1101024,122296),(1127520,125438),(1158848,128569),(1172576,129782)]
private theorem c1972g0OK : p281.wheel.CapTable c1972g0 :=
  recover c1972g0 [(1048352,115132),(1072448,118011),(1101024,120700),(1127520,123804),(1158848,126890),(1172576,128083)] [(495,624),(189,496),(101,498),(203,499),(166,501),(74,502)] (by decide +kernel) (by decide +kernel)
def box1972 := c1972g0
theorem paid1972 : PrimeHeightJob row job step1972 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1972g0OK row admiss degree 218 rfl .leaf job step1972 rfl (by decide +kernel) (by decide +kernel)
def step1974 := priorityStep (84027633333333333333333443/99840000000000000000000000) (4851486666666666666666673/5760000000000000000000000) 1391290031150000000 245176000000 770904103000000
private def c1974g0 := [(973632,108993),(1000096,111562),(1024000,114466),(1052576,117337),(1081728,120141),(1089376,121326)]
private theorem c1974g0OK : p281.wheel.CapTable c1974g0 :=
  recover c1974g0 [(973632,107582),(1000096,110112),(1024000,112982),(1052576,115811),(1081728,118574),(1089376,119747)] [(157,490),(492,624),(191,493),(154,495),(497,624),(189,497)] (by decide +kernel) (by decide +kernel)
def box1974 := c1974g0
theorem paid1974 : PrimeHeightJob row job step1974 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1974g0OK row admiss degree 218 rfl .leaf job step1974 rfl (by decide +kernel) (by decide +kernel)
def step1976 := priorityStep (4851486666666666666666673/5760000000000000000000000) (252471713333333333333333663/299520000000000000000000000) 1362609117361000000 244610000000 770310268000000
private def c1976g0 := [(886048,99775)]
private theorem c1976g0OK : p281.wheel.CapTable c1976g0 :=
  recover c1976g0 [(886048,98489)] [(171,484)] (by decide +kernel) (by decide +kernel)
private def c1976g1 := [(889488,100024),(891776,100223)]
private theorem c1976g1OK : p281.wheel.CapTable c1976g1 :=
  recover97 c1976g1 [(889488,98994),(891776,99191)] [(200,484),(485,624)] (by decide +kernel) (by decide +kernel)
private def c1976g2 := [(896416,100628),(899936,101192)]
private theorem c1976g2OK : p281.wheel.CapTable c1976g2 :=
  recover c1976g2 [(896416,99328),(899936,99888)] [(75,485),(156,485)] (by decide +kernel) (by decide +kernel)
private def c1976g3 := [(904448,101585)]
private theorem c1976g3OK : p281.wheel.CapTable c1976g3 :=
  recover97 c1976g3 [(904448,100537)] [(198,485)] (by decide +kernel) (by decide +kernel)
private def c1976g4 := [(910480,102121),(914800,102804)]
private theorem c1976g4OK : p281.wheel.CapTable c1976g4 :=
  recover c1976g4 [(910480,100801),(914800,101478)] [(78,486),(166,486)] (by decide +kernel) (by decide +kernel)
private def c1976g5 := [(920480,103224)]
private theorem c1976g5OK : p281.wheel.CapTable c1976g5 :=
  recover97 c1976g5 [(920480,102159)] [(487,624)] (by decide +kernel) (by decide +kernel)
private def c1976g6 := [(926464,103920)]
private theorem c1976g6OK : p281.wheel.CapTable c1976g6 :=
  recover c1976g6 [(926464,102577)] [(124,487)] (by decide +kernel) (by decide +kernel)
private def c1976g7 := [(932848,104608)]
private theorem c1976g7OK : p281.wheel.CapTable c1976g7 :=
  recover97 c1976g7 [(932848,103527)] [(199,487)] (by decide +kernel) (by decide +kernel)
private def c1976g8 := [(940128,105314)]
private theorem c1976g8OK : p281.wheel.CapTable c1976g8 :=
  recover c1976g8 [(940128,103952)] [(112,488)] (by decide +kernel) (by decide +kernel)
private def c1976g9 := [(947536,106145)]
private theorem c1976g9OK : p281.wheel.CapTable c1976g9 :=
  recover97 c1976g9 [(947536,105049)] [(199,488)] (by decide +kernel) (by decide +kernel)
private def c1976g10 := [(955232,106969)]
private theorem c1976g10OK : p281.wheel.CapTable c1976g10 :=
  recover c1976g10 [(955232,105584)] [(113,489)] (by decide +kernel) (by decide +kernel)
private def c1976g11 := [(963072,107816)]
private theorem c1976g11OK : p281.wheel.CapTable c1976g11 :=
  recover97 c1976g11 [(963072,106704)] [(204,489)] (by decide +kernel) (by decide +kernel)
private def c1976g12 := [(971856,108719)]
private theorem c1976g12OK : p281.wheel.CapTable c1976g12 :=
  recover c1976g12 [(971856,107310)] [(127,490)] (by decide +kernel) (by decide +kernel)
private def c1976g13 := [(981312,109597),(992064,110791)]
private theorem c1976g13OK : p281.wheel.CapTable c1976g13 :=
  recover97 c1976g13 [(981312,108464),(992064,109651)] [(491,624),(189,491)] (by decide +kernel) (by decide +kernel)
private def c1976g14 := [(1002800,111995)]
private theorem c1976g14OK : p281.wheel.CapTable c1976g14 :=
  recover c1976g14 [(1002800,110540)] [(125,492)] (by decide +kernel) (by decide +kernel)
private def c1976g15 := [(1012096,112936)]
private theorem c1976g15OK : p281.wheel.CapTable c1976g15 :=
  recover97 c1976g15 [(1012096,111772)] [(493,624)] (by decide +kernel) (by decide +kernel)
def box1976 := ((((c1976g0 ++ c1976g1) ++ (c1976g2 ++ c1976g3)) ++ ((c1976g4 ++ c1976g5) ++ (c1976g6 ++ c1976g7))) ++ (((c1976g8 ++ c1976g9) ++ (c1976g10 ++ c1976g11)) ++ ((c1976g12 ++ c1976g13) ++ (c1976g14 ++ c1976g15))))
theorem paid1976 : PrimeHeightJob row job step1976 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g0OK c1976g1OK) (PhysicalCap.append c1976g2OK c1976g3OK)) (PhysicalCap.append (PhysicalCap.append c1976g4OK c1976g5OK) (PhysicalCap.append c1976g6OK c1976g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1976g8OK c1976g9OK) (PhysicalCap.append c1976g10OK c1976g11OK)) (PhysicalCap.append (PhysicalCap.append c1976g12OK c1976g13OK) (PhysicalCap.append c1976g14OK c1976g15OK)))) row admiss degree 218 rfl .leaf job step1976 rfl (by decide +kernel) (by decide +kernel)
def step1978 := priorityStep (252471713333333333333333663/299520000000000000000000000) (2807401333333333333333337/3328000000000000000000000) 1360747338717000000 244045000000 769717347000000
private def c1978g0 := [(825856,93120),(828752,93596),(831392,93989)]
private theorem c1978g0OK : p281.wheel.CapTable c1978g0 :=
  recover c1978g0 [(825856,91921),(828752,92392),(831392,92784)] [(22,480),(135,480),(172,480)] (by decide +kernel) (by decide +kernel)
private def c1978g1 := [(834800,94224)]
private theorem c1978g1OK : p281.wheel.CapTable c1978g1 :=
  recover97 c1978g1 [(834800,93252)] [(481,624)] (by decide +kernel) (by decide +kernel)
private def c1978g2 := [(840000,94707),(843520,95260)]
private theorem c1978g2OK : p281.wheel.CapTable c1978g2 :=
  recover c1978g2 [(840000,93489),(843520,94037)] [(106,481),(163,481)] (by decide +kernel) (by decide +kernel)
private def c1978g3 := [(847984,95669)]
private theorem c1978g3OK : p281.wheel.CapTable c1978g3 :=
  recover97 c1978g3 [(847984,94684)] [(202,481)] (by decide +kernel) (by decide +kernel)
private def c1978g4 := [(854208,96202),(858752,96913),(866496,97419),(872096,98311),(880816,98947)]
private theorem c1978g4OK : p281.wheel.CapTable c1978g4 :=
  recover c1978g4 [(854208,94962),(858752,95667),(866496,96162),(872096,97046),(880816,97669)] [(105,482),(175,482),(9,483),(172,483),(46,484)] (by decide +kernel) (by decide +kernel)
private def c1978g5 := [(888688,99902)]
private theorem c1978g5OK : p281.wheel.CapTable c1978g5 :=
  recover97 c1978g5 [(888688,98872)] [(194,484)] (by decide +kernel) (by decide +kernel)
private def c1978g6 := [(897232,100794)]
private theorem c1978g6OK : p281.wheel.CapTable c1978g6 :=
  recover c1978g6 [(897232,99492)] [(112,485)] (by decide +kernel) (by decide +kernel)
private def c1978g7 := [(905520,101705)]
private theorem c1978g7OK : p281.wheel.CapTable c1978g7 :=
  recover97 c1978g7 [(905520,100657)] [(486,624)] (by decide +kernel) (by decide +kernel)
private def c1978g8 := [(914096,102706),(924864,103656)]
private theorem c1978g8OK : p281.wheel.CapTable c1978g8 :=
  recover c1978g8 [(914096,101381),(924864,102315)] [(158,486),(82,487)] (by decide +kernel) (by decide +kernel)
private def c1978g9 := [(933760,104739)]
private theorem c1978g9OK : p281.wheel.CapTable c1978g9 :=
  recover97 c1978g9 [(933760,103657)] [(205,487)] (by decide +kernel) (by decide +kernel)
private def c1978g10 := [(940304,105391)]
private theorem c1978g10OK : p281.wheel.CapTable c1978g10 :=
  recover c1978g10 [(940304,104029)] [(113,488)] (by decide +kernel) (by decide +kernel)
def box1978 := (((c1978g0 ++ c1978g1) ++ (c1978g2 ++ (c1978g3 ++ c1978g4))) ++ ((c1978g5 ++ (c1978g6 ++ c1978g7)) ++ (c1978g8 ++ (c1978g9 ++ c1978g10))))
theorem paid1978 : PrimeHeightJob row job step1978 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1978g0OK c1978g1OK) (PhysicalCap.append c1978g2OK (PhysicalCap.append c1978g3OK c1978g4OK))) (PhysicalCap.append (PhysicalCap.append c1978g5OK (PhysicalCap.append c1978g6OK c1978g7OK)) (PhysicalCap.append c1978g8OK (PhysicalCap.append c1978g9OK c1978g10OK)))) row admiss degree 218 rfl .leaf job step1978 rfl (by decide +kernel) (by decide +kernel)
def step1980 := priorityStep (2807401333333333333333337/3328000000000000000000000) (252860526666666666666666997/299520000000000000000000000) 1359168049366000000 243482000000 769125338000000
private def c1980g0 := [(766608,87066),(768704,87374),(774144,87631),(777680,88203),(780288,88599),(786800,88971),(791056,89664),(794704,90194),(800928,90560),(805936,91328),(813552,91896)]
private theorem c1980g0OK : p281.wheel.CapTable c1980g0 :=
  recover c1980g0 [(766608,85953),(768704,86257),(774144,86508),(777680,87075),(780288,87467),(786800,87830),(791056,88517),(794704,89040),(800928,89397),(805936,90158),(813552,90715)] [(163,475),(184,475),(56,476),(152,476),(182,476),(477,624),(154,477),(191,477),(112,478),(181,478),(106,479)] (by decide +kernel) (by decide +kernel)
private def c1980g1 := [(820688,92741)]
private theorem c1980g1OK : p281.wheel.CapTable c1980g1 :=
  recover97 c1980g1 [(820688,91785)] [(196,479)] (by decide +kernel) (by decide +kernel)
private def c1980g2 := [(828624,93577),(838672,94477)]
private theorem c1980g2OK : p281.wheel.CapTable c1980g2 :=
  recover c1980g2 [(828624,92373),(838672,93260)] [(133,480),(3,481)] (by decide +kernel) (by decide +kernel)
private def c1980g3 := [(847216,95558)]
private theorem c1980g3OK : p281.wheel.CapTable c1980g3 :=
  recover97 c1980g3 [(847216,94575)] [(197,481)] (by decide +kernel) (by decide +kernel)
private def c1980g4 := [(856368,96547),(867312,97566),(873600,98537)]
private theorem c1980g4OK : p281.wheel.CapTable c1980g4 :=
  recover c1980g4 [(856368,95305),(867312,96307),(873600,97270)] [(144,482),(83,483),(186,483)] (by decide +kernel) (by decide +kernel)
def box1980 := ((c1980g0 ++ c1980g1) ++ (c1980g2 ++ (c1980g3 ++ c1980g4)))
theorem paid1980 : PrimeHeightJob row job step1980 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append c1980g0OK c1980g1OK) (PhysicalCap.append c1980g2OK (PhysicalCap.append c1980g3OK c1980g4OK))) row admiss degree 218 rfl .leaf job step1980 rfl (by decide +kernel) (by decide +kernel)
def step1982 := priorityStep (252860526666666666666666997/299520000000000000000000000) (7907966666666666666666677/9360000000000000000000000) 1356854472292000000 242921000000 768534238000000
private def c1982g0 := [(714448,81260),(717824,81813),(720368,82195),(722208,82463),(727504,82715),(731280,83313),(738000,83754),(742704,84521),(749984,85067),(755232,85900),(762864,86478),(768320,87322),(776288,87991)]
private theorem c1982g0OK : p281.wheel.CapTable c1982g0 :=
  recover c1982g0 [(714448,80223),(717824,80770),(720368,81149),(722208,81415),(727504,81659),(731280,82251),(738000,82683),(742704,83441),(749984,83978),(755232,84805),(762864,85371),(768320,86206),(776288,86865)] [(471,624),(140,471),(174,471),(190,471),(91,472),(162,472),(473,624),(161,473),(34,474),(170,474),(97,475),(181,475),(128,476)] (by decide +kernel) (by decide +kernel)
private def c1982g1 := [(782976,88747)]
private theorem c1982g1OK : p281.wheel.CapTable c1982g1 :=
  recover97 c1982g1 [(782976,87830)] [(477,624)] (by decide +kernel) (by decide +kernel)
private def c1982g2 := [(790912,89638),(800512,90483),(811632,91655)]
private theorem c1982g2OK : p281.wheel.CapTable c1982g2 :=
  recover c1982g2 [(790912,88491),(800512,89320),(811632,90478)] [(152,477),(96,478),(479,624)] (by decide +kernel) (by decide +kernel)
def box1982 := (c1982g0 ++ (c1982g1 ++ c1982g2))
theorem paid1982 : PrimeHeightJob row job step1982 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append c1982g0OK (PhysicalCap.append c1982g1OK c1982g2OK)) row admiss degree 218 rfl .leaf job step1982 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid1982
end ClosedCusp.SmallWheel217
