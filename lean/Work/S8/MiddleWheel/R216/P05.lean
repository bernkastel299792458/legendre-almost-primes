import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U8To293
import Wheel.ShortShelves.U4
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2000 := priorityStep (254610186666666666666667/299520000000000000000000) (19600353333333333333333359/23040000000000000000000000) 1320878642494000000 241268000000 763254950000000
private def c2000g0Quotes : List (ℕ×ℕ) := [(30,41296),(32,41324),(35,41353),(34,41384),(22,41420),(19,41433),(8,41453),(36,41463),(37,41494),(18,41521),(27,41538),(10,41561),(25,41569),(19,41592),(40,41606),(0,41647)]
private def c2000g0 := absTableU 8 43348 c2000g0Quotes
private theorem c2000g0OK : p271.wheel.CapTable c2000g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43348 c2000g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g1Quotes : List (ℕ×ℕ) := [(3,41654),(28,41660),(26,41688),(6,41711),(11,41719),(14,41725),(44,41738),(3,41763),(2,41770),(8,41772),(44,41782),(6,41822),(4,41830),(6,41838),(25,41845),(0,41867)]
private def c2000g1 := absTableU 8 43762 c2000g1Quotes
private theorem c2000g1OK : p271.wheel.CapTable c2000g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43762 c2000g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g2Quotes : List (ℕ×ℕ) := [(13,41872),(10,41879),(16,41892),(8,41909),(38,41921),(4,41951),(18,41955),(16,41968),(9,41984),(32,41997),(6,42022),(10,42029),(12,42042),(13,42058),(30,42069),(0,42091)]
private def c2000g2 := absTableU 8 44011 c2000g2Quotes
private theorem c2000g2OK : p271.wheel.CapTable c2000g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44011 c2000g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g3Quotes : List (ℕ×ℕ) := [(27,42098),(3,42124),(3,42132),(10,42138),(9,42146),(6,42153),(10,42158),(6,42169),(3,42175),(10,42181),(15,42195),(15,42210),(10,42224),(9,42234),(12,42242),(0,42246)]
private def c2000g3 := absTableU 8 44266 c2000g3Quotes
private theorem c2000g3OK : p271.wheel.CapTable c2000g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44266 c2000g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g4Quotes : List (ℕ×ℕ) := [(6,42252),(3,42258),(29,42264),(3,42285),(0,42292),(22,42294),(30,42312),(0,42329),(2,42330),(0,42333),(2,42335),(1,42338),(17,42341),(6,42353),(15,42361),(0,42377)]
private def c2000g4 := absTableU 8 44434 c2000g4Quotes
private theorem c2000g4OK : p271.wheel.CapTable c2000g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44434 c2000g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g5Quotes : List (ℕ×ℕ) := [(25,42380),(0,42403),(11,42405),(17,42418),(0,42432),(6,42434),(8,42444),(4,42451),(0,42457),(4,42458),(4,42462),(19,42469),(0,42486),(5,42487),(22,42495),(0,42511)]
private def c2000g5 := absTableU 8 44587 c2000g5Quotes
private theorem c2000g5OK : p271.wheel.CapTable c2000g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44587 c2000g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g6Quotes : List (ℕ×ℕ) := [(21,42512),(0,42529),(2,42531),(1,42536),(2,42538),(3,42541),(6,42545),(19,42555),(3,42568),(6,42575),(0,42581),(9,42582),(11,42588),(0,42598),(15,42600),(0,42616)]
private def c2000g6 := absTableU 8 44728 c2000g6Quotes
private theorem c2000g6OK : p271.wheel.CapTable c2000g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44728 c2000g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g7Quotes : List (ℕ×ℕ) := [(14,42620),(3,42629),(3,42632),(0,42639),(2,42641),(15,42645),(3,42661),(9,42664),(0,42668),(0,42670),(11,42671),(4,42685),(13,42687),(9,42703),(0,42707),(0,42709)]
private def c2000g7 := absTableU 8 44846 c2000g7Quotes
private theorem c2000g7OK : p271.wheel.CapTable c2000g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44846 c2000g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g8Quotes : List (ℕ×ℕ) := [(0,42710),(19,42711),(1,42727),(5,42730),(10,42736),(1,42745),(3,42749),(6,42751),(0,42759),(1,42761),(20,42764),(17,42779),(3,42792),(4,42793),(18,42798),(0,42814)]
private def c2000g8 := absTableU 8 44948 c2000g8Quotes
private theorem c2000g8OK : p271.wheel.CapTable c2000g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44948 c2000g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g9Quotes : List (ℕ×ℕ) := [(2,42825),(6,42826),(2,42829),(15,42833),(0,42844),(2,42846),(0,42850),(14,42852),(23,42865),(3,42875),(5,42879),(11,42885),(6,42898),(6,42906),(3,42912),(0,42918)]
private def c2000g9 := absTableU 8 45082 c2000g9Quotes
private theorem c2000g9OK : p271.wheel.CapTable c2000g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45082 c2000g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g10Quotes : List (ℕ×ℕ) := [(3,42932),(14,42935),(4,42951),(7,42959),(6,42964),(17,42975),(1,42987),(5,42990),(1,42999),(6,43000),(0,43007),(8,43008),(4,43012),(3,43016),(21,43022),(0,43032)]
private def c2000g10 := absTableU 8 45210 c2000g10Quotes
private theorem c2000g10OK : p271.wheel.CapTable c2000g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45210 c2000g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g11Quotes : List (ℕ×ℕ) := [(6,43037),(0,43043),(1,43044),(8,43047),(2,43055),(12,43059),(3,43071),(8,43079),(2,43084),(12,43086),(10,43094),(0,43106),(5,43107),(6,43112),(18,43121),(0,43126)]
private def c2000g11 := absTableU 8 45329 c2000g11Quotes
private theorem c2000g11OK : p271.wheel.CapTable c2000g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45329 c2000g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g12Quotes : List (ℕ×ℕ) := [(1,43129),(9,43132),(17,43136),(4,43159),(9,43160),(1,43171),(18,43173),(5,43182),(3,43185),(2,43190),(5,43195),(7,43199),(4,43212),(4,43216),(3,43223),(0,43226)]
private def c2000g12 := absTableU 8 45442 c2000g12Quotes
private theorem c2000g12OK : p271.wheel.CapTable c2000g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45442 c2000g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g13Quotes : List (ℕ×ℕ) := [(15,43233),(2,43248),(21,43252),(10,43260),(2,43275),(4,43278),(10,43283),(13,43293),(1,43303),(2,43307),(17,43310),(6,43326),(1,43330),(9,43334),(3,43339),(0,43345)]
private def c2000g13 := absTableU 8 45555 c2000g13Quotes
private theorem c2000g13OK : p271.wheel.CapTable c2000g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45555 c2000g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g14Quotes : List (ℕ×ℕ) := [(5,43361),(1,43370),(1,43372),(11,43374),(8,43383),(3,43387),(1,43390),(1,43396),(3,43400),(9,43405),(14,43410),(2,43427),(5,43431),(13,43435),(7,43441),(0,43449)]
private def c2000g14 := absTableU 8 45705 c2000g14Quotes
private theorem c2000g14OK : p271.wheel.CapTable c2000g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45705 c2000g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g15Quotes : List (ℕ×ℕ) := [(4,43451),(3,43456),(5,43461),(0,43468),(20,43469),(3,43483),(11,43486),(8,43494),(2,43502),(5,43506),(5,43515),(9,43523),(15,43529),(1,43541),(10,43542),(0,43553)]
private def c2000g15 := absTableU 8 45806 c2000g15Quotes
private theorem c2000g15OK : p271.wheel.CapTable c2000g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45806 c2000g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g16Quotes : List (ℕ×ℕ) := [(5,43554),(2,43561),(4,43564),(10,43570),(8,43583),(13,43588),(1,43595),(13,43601),(8,43616),(2,43626),(4,43627),(7,43629),(2,43636),(7,43640),(0,43650),(0,43652)]
private def c2000g16 := absTableU 8 45924 c2000g16Quotes
private theorem c2000g16OK : p271.wheel.CapTable c2000g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45924 c2000g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g17Quotes : List (ℕ×ℕ) := [(2,43674),(13,43677),(8,43687),(11,43697),(17,43711),(0,43723),(4,43725),(7,43728),(0,43736),(5,43738),(3,43741),(1,43747),(9,43750),(33,43755),(3,43788),(0,43792)]
private def c2000g17 := absTableU 8 46051 c2000g17Quotes
private theorem c2000g17OK : p271.wheel.CapTable c2000g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46051 c2000g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g18Quotes : List (ℕ×ℕ) := [(0,43803),(17,43804),(3,43828),(4,43832),(18,43837),(1,43848),(5,43849),(0,43854),(12,43855),(5,43865),(1,43869),(5,43872),(11,43879),(3,43885),(14,43887),(0,43904)]
private def c2000g18 := absTableU 8 46194 c2000g18Quotes
private theorem c2000g18OK : p271.wheel.CapTable c2000g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46194 c2000g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g19Quotes : List (ℕ×ℕ) := [(4,43915),(2,43918),(29,43922),(11,43946),(13,43955),(0,43974),(1,43976),(13,43978),(25,43994),(11,44014),(0,44024),(2,44025),(8,44029),(4,44033),(0,44035),(0,44037)]
private def c2000g19 := absTableU 8 46327 c2000g19Quotes
private theorem c2000g19OK : p271.wheel.CapTable c2000g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46327 c2000g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g20Quotes : List (ℕ×ℕ) := [(13,44051),(5,44063),(4,44069),(14,44072),(3,44084),(13,44090),(2,44104),(20,44110),(11,44129),(6,44133),(4,44137),(24,44143),(2,44171),(2,44176),(37,44178),(0,44215)]
private def c2000g20 := absTableU 8 46478 c2000g20Quotes
private theorem c2000g20OK : p271.wheel.CapTable c2000g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46478 c2000g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g21Quotes : List (ℕ×ℕ) := [(0,44218),(5,44220),(9,44229),(2,44239),(10,44241),(18,44250),(18,44264),(10,44279),(9,44285),(18,44294),(7,44320),(3,44324),(7,44328),(13,44335),(11,44346),(0,44359)]
private def c2000g21 := absTableU 8 46673 c2000g21Quotes
private theorem c2000g21OK : p271.wheel.CapTable c2000g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46673 c2000g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g22Quotes : List (ℕ×ℕ) := [(41,44365),(3,44400),(3,44404),(1,44408),(2,44411),(1,44416),(36,44418),(3,44442),(12,44446),(46,44459),(10,44496),(3,44513),(3,44517),(25,44520),(3,44540),(0,44542)]
private def c2000g22 := absTableU 8 46833 c2000g22Quotes
private theorem c2000g22OK : p271.wheel.CapTable c2000g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 46833 c2000g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g23Quotes : List (ℕ×ℕ) := [(26,44545),(7,44569),(0,44577),(25,44579),(12,44592),(0,44602),(28,44604),(3,44632),(28,44635),(17,44662),(2,44681),(7,44689),(0,44701),(35,44704),(23,44724),(0,44750)]
private def c2000g23 := absTableU 8 47042 c2000g23Quotes
private theorem c2000g23OK : p271.wheel.CapTable c2000g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47042 c2000g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g24Quotes : List (ℕ×ℕ) := [(15,44753),(6,44763),(75,44767),(5,44836),(1,44842),(11,44845),(7,44862),(9,44865),(15,44881),(0,44899),(4,44901),(12,44907),(53,44918),(8,44964),(0,44972),(0,44974)]
private def c2000g24 := absTableU 8 47274 c2000g24Quotes
private theorem c2000g24OK : p271.wheel.CapTable c2000g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47274 c2000g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g25Quotes : List (ℕ×ℕ) := [(17,44992),(27,45009),(0,45036),(24,45037),(13,45058),(30,45070),(10,45095),(31,45108),(5,45134),(21,45143),(13,45165),(2,45172),(20,45174),(17,45199),(11,45214),(0,45228)]
private def c2000g25 := absTableU 8 47532 c2000g25Quotes
private theorem c2000g25OK : p271.wheel.CapTable c2000g25 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47532 c2000g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g26Quotes : List (ℕ×ℕ) := [(33,45230),(44,45251),(30,45301),(8,45325),(18,45330),(18,45348),(16,45359),(2,45371),(28,45373),(63,45400),(2,45461),(32,45463),(27,45481),(29,45512),(93,45533),(0,45608)]
private def c2000g26 := absTableU 8 47791 c2000g26Quotes
private theorem c2000g26OK : p271.wheel.CapTable c2000g26 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 47791 c2000g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g27Quotes : List (ℕ×ℕ) := [(35,45611),(19,45646),(4,45667),(10,45673),(7,45680),(64,45685),(124,45747),(6,45853),(2,45860),(1,45866),(128,45869),(1,45977),(94,45981),(9,46068),(26,46080),(0,46090)]
private def c2000g27 := absTableU 8 48252 c2000g27Quotes
private theorem c2000g27OK : p271.wheel.CapTable c2000g27 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48252 c2000g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2000g28Quotes : List (ℕ×ℕ) := [(162,46133),(29,46283),(227,46306),(112,46514),(0,46607)]
private def c2000g28 := absTableU 8 48841 c2000g28Quotes
private theorem c2000g28OK : p271.wheel.CapTable c2000g28 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 48841 c2000g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2000 := ((((c2000g0 ++ (c2000g1 ++ c2000g2)) ++ ((c2000g3 ++ c2000g4) ++ (c2000g5 ++ c2000g6))) ++ ((c2000g7 ++ (c2000g8 ++ c2000g9)) ++ ((c2000g10 ++ c2000g11) ++ (c2000g12 ++ c2000g13)))) ++ (((c2000g14 ++ (c2000g15 ++ c2000g16)) ++ ((c2000g17 ++ c2000g18) ++ (c2000g19 ++ c2000g20))) ++ (((c2000g21 ++ c2000g22) ++ (c2000g23 ++ c2000g24)) ++ ((c2000g25 ++ c2000g26) ++ (c2000g27 ++ c2000g28)))))
theorem paid2000 : PrimeHeightJob row job step2000 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2000g0OK (PhysicalCap.append c2000g1OK c2000g2OK)) (PhysicalCap.append (PhysicalCap.append c2000g3OK c2000g4OK) (PhysicalCap.append c2000g5OK c2000g6OK))) (PhysicalCap.append (PhysicalCap.append c2000g7OK (PhysicalCap.append c2000g8OK c2000g9OK)) (PhysicalCap.append (PhysicalCap.append c2000g10OK c2000g11OK) (PhysicalCap.append c2000g12OK c2000g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2000g14OK (PhysicalCap.append c2000g15OK c2000g16OK)) (PhysicalCap.append (PhysicalCap.append c2000g17OK c2000g18OK) (PhysicalCap.append c2000g19OK c2000g20OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2000g21OK c2000g22OK) (PhysicalCap.append c2000g23OK c2000g24OK)) (PhysicalCap.append (PhysicalCap.append c2000g25OK c2000g26OK) (PhysicalCap.append c2000g27OK c2000g28OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2000 rfl (by decide +kernel) (by decide +kernel)
def step2002 := priorityStep (19600353333333333333333359/23040000000000000000000000) (42499833333333333333333389/49920000000000000000000000) 1319387268560000000 240716000000 762672836000000
private def c2002g0Quotes : List (ℕ×ℕ) := [(62,38603),(76,38658),(13,38719),(80,38730),(0,38794),(61,38795),(14,38858),(9,38874),(40,38885),(26,38922),(22,38949),(21,38970),(44,38985),(20,39023),(8,39044),(0,39055)]
private def c2002g0 := absTableU 8 40332 c2002g0Quotes
private theorem c2002g0OK : p271.wheel.CapTable c2002g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40332 c2002g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g1Quotes : List (ℕ×ℕ) := [(60,39057),(1,39107),(3,39109),(24,39114),(18,39127),(20,39153),(6,39170),(27,39177),(15,39202),(20,39217),(11,39234),(10,39243),(9,39252),(36,39259),(0,39301),(0,39302)]
private def c2002g1 := absTableU 8 40846 c2002g1Quotes
private theorem c2002g1OK : p271.wheel.CapTable c2002g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40846 c2002g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g2Quotes : List (ℕ×ℕ) := [(31,39304),(28,39335),(12,39357),(1,39371),(11,39373),(15,39379),(3,39398),(25,39404),(10,39417),(0,39422),(30,39425),(43,39445),(3,39490),(4,39497),(4,39503),(0,39504)]
private def c2002g2 := absTableU 8 41126 c2002g2Quotes
private theorem c2002g2OK : p271.wheel.CapTable c2002g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41126 c2002g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g3Quotes : List (ℕ×ℕ) := [(0,39513),(26,39515),(31,39545),(1,39561),(24,39564),(28,39584),(6,39613),(11,39622),(0,39631),(2,39633),(7,39636),(0,39643),(31,39645),(8,39681),(12,39693),(0,39704)]
private def c2002g3 := absTableU 8 41370 c2002g3Quotes
private theorem c2002g3OK : p271.wheel.CapTable c2002g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41370 c2002g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g4Quotes : List (ℕ×ℕ) := [(11,39728),(9,39738),(0,39741),(0,39743),(23,39744),(3,39764),(1,39768),(12,39770),(14,39784),(2,39797),(7,39802),(32,39813),(5,39840),(3,39846),(8,39848),(0,39856)]
private def c2002g4 := absTableU 8 41596 c2002g4Quotes
private theorem c2002g4OK : p271.wheel.CapTable c2002g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41596 c2002g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g5Quotes : List (ℕ×ℕ) := [(5,39861),(2,39865),(15,39871),(9,39884),(10,39895),(1,39907),(21,39911),(13,39924),(11,39933),(5,39945),(0,39950),(12,39952),(8,39967),(5,39973),(9,39980),(0,39992)]
private def c2002g5 := absTableU 8 41758 c2002g5Quotes
private theorem c2002g5OK : p271.wheel.CapTable c2002g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41758 c2002g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g6Quotes : List (ℕ×ℕ) := [(14,40002),(2,40012),(6,40015),(8,40024),(31,40033),(6,40061),(6,40074),(0,40079),(4,40080),(7,40082),(12,40089),(3,40102),(18,40105),(3,40120),(38,40124),(0,40157)]
private def c2002g6 := absTableU 8 41915 c2002g6Quotes
private theorem c2002g6OK : p271.wheel.CapTable c2002g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41915 c2002g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g7Quotes : List (ℕ×ℕ) := [(5,40168),(7,40174),(6,40179),(6,40185),(13,40190),(8,40203),(21,40208),(15,40229),(3,40244),(2,40248),(10,40251),(1,40258),(14,40260),(1,40275),(14,40277),(0,40291)]
private def c2002g7 := absTableU 8 42096 c2002g7Quotes
private theorem c2002g7OK : p271.wheel.CapTable c2002g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42096 c2002g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g8Quotes : List (ℕ×ℕ) := [(11,40292),(3,40303),(0,40306),(15,40308),(11,40327),(2,40334),(2,40339),(8,40341),(5,40348),(2,40353),(26,40358),(10,40377),(11,40388),(14,40401),(1,40412),(0,40416)]
private def c2002g8 := absTableU 8 42238 c2002g8Quotes
private theorem c2002g8OK : p271.wheel.CapTable c2002g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42238 c2002g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g9Quotes : List (ℕ×ℕ) := [(3,40422),(0,40427),(7,40428),(7,40433),(15,40437),(12,40458),(2,40474),(8,40477),(6,40484),(0,40492),(0,40494),(2,40495),(0,40500),(1,40502),(6,40503),(0,40508)]
private def c2002g9 := absTableU 8 42379 c2002g9Quotes
private theorem c2002g9OK : p271.wheel.CapTable c2002g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42379 c2002g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g10Quotes : List (ℕ×ℕ) := [(3,40517),(4,40524),(8,40529),(11,40536),(5,40550),(6,40557),(7,40559),(0,40564),(1,40566),(1,40569),(0,40575),(13,40578),(3,40587),(17,40588),(0,40599),(0,40601)]
private def c2002g10 := absTableU 8 42472 c2002g10Quotes
private theorem c2002g10OK : p271.wheel.CapTable c2002g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42472 c2002g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g11Quotes : List (ℕ×ℕ) := [(15,40602),(7,40614),(2,40620),(1,40623),(7,40624),(7,40626),(8,40637),(0,40647),(14,40648),(7,40660),(12,40667),(7,40681),(1,40689),(0,40693),(2,40694),(0,40697)]
private def c2002g11 := absTableU 8 42567 c2002g11Quotes
private theorem c2002g11OK : p271.wheel.CapTable c2002g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42567 c2002g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g12Quotes : List (ℕ×ℕ) := [(24,40702),(6,40721),(0,40724),(15,40726),(1,40736),(21,40742),(0,40755),(13,40757),(28,40773),(1,40801),(1,40802),(0,40805),(16,40807),(1,40823),(0,40826),(0,40827)]
private def c2002g12 := absTableU 8 42677 c2002g12Quotes
private theorem c2002g12OK : p271.wheel.CapTable c2002g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42677 c2002g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g13Quotes : List (ℕ×ℕ) := [(4,40835),(5,40837),(8,40843),(10,40853),(18,40862),(3,40874),(7,40877),(5,40885),(6,40891),(4,40898),(16,40903),(2,40917),(7,40920),(11,40925),(14,40933),(0,40945)]
private def c2002g13 := absTableU 8 42835 c2002g13Quotes
private theorem c2002g13OK : p271.wheel.CapTable c2002g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42835 c2002g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g14Quotes : List (ℕ×ℕ) := [(5,40958),(9,40965),(1,40972),(39,40977),(3,41010),(6,41012),(5,41020),(25,41024),(2,41051),(13,41054),(0,41067),(0,41068),(5,41069),(13,41078),(8,41096),(0,41100)]
private def c2002g14 := absTableU 8 42983 c2002g14Quotes
private theorem c2002g14OK : p271.wheel.CapTable c2002g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 42983 c2002g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g15Quotes : List (ℕ×ℕ) := [(15,41101),(22,41114),(11,41130),(1,41142),(22,41145),(10,41170),(3,41180),(6,41184),(7,41190),(11,41196),(14,41207),(1,41217),(15,41220),(10,41241),(19,41249),(0,41263)]
private def c2002g15 := absTableU 8 43136 c2002g15Quotes
private theorem c2002g15OK : p271.wheel.CapTable c2002g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43136 c2002g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g16Quotes : List (ℕ×ℕ) := [(0,41276),(13,41277),(4,41296),(2,41302),(28,41307),(1,41327),(2,41328),(1,41334),(19,41335),(1,41353),(13,41357),(15,41371),(3,41380),(40,41384),(18,41424),(0,41436)]
private def c2002g16 := absTableU 8 43333 c2002g16Quotes
private theorem c2002g16OK : p271.wheel.CapTable c2002g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43333 c2002g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g17Quotes : List (ℕ×ℕ) := [(3,41443),(21,41447),(9,41468),(12,41476),(14,41490),(20,41504),(7,41514),(11,41522),(5,41530),(6,41538),(0,41546),(10,41548),(21,41554),(13,41572),(37,41579),(0,41616)]
private def c2002g17 := absTableU 8 43518 c2002g17Quotes
private theorem c2002g17OK : p271.wheel.CapTable c2002g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43518 c2002g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g18Quotes : List (ℕ×ℕ) := [(15,41639),(9,41658),(2,41667),(17,41671),(19,41688),(9,41705),(13,41715),(9,41723),(25,41730),(26,41752),(13,41765),(6,41780),(17,41787),(24,41804),(17,41825),(0,41850)]
private def c2002g18 := absTableU 8 43748 c2002g18Quotes
private theorem c2002g18OK : p271.wheel.CapTable c2002g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 43748 c2002g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g19Quotes : List (ℕ×ℕ) := [(3,41863),(8,41865),(44,41874),(6,41918),(10,41926),(16,41933),(5,41946),(19,41949),(18,41962),(24,41981),(31,42007),(9,42031),(2,42046),(20,42050),(67,42069),(0,42132)]
private def c2002g19 := absTableU 8 44001 c2002g19Quotes
private theorem c2002g19OK : p271.wheel.CapTable c2002g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44001 c2002g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g20Quotes : List (ℕ×ℕ) := [(1,42149),(34,42151),(4,42181),(14,42186),(14,42199),(8,42217),(16,42225),(34,42238),(31,42266),(11,42294),(100,42302),(1,42382),(10,42384),(3,42396),(35,42399),(0,42436)]
private def c2002g20 := absTableU 8 44315 c2002g20Quotes
private theorem c2002g20OK : p271.wheel.CapTable c2002g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44315 c2002g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g21Quotes : List (ℕ×ℕ) := [(36,42451),(5,42487),(88,42495),(45,42574),(17,42612),(7,42624),(20,42632),(29,42658),(86,42684),(60,42763),(28,42812),(72,42831),(3,42887),(70,42893),(43,42963),(0,43008)]
private def c2002g21 := absTableU 8 44661 c2002g21Quotes
private theorem c2002g21OK : p271.wheel.CapTable c2002g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 44661 c2002g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2002g22Quotes : List (ℕ×ℕ) := [(87,43074),(64,43135),(24,43190),(15,43220),(163,43238),(94,43382),(69,43465),(0,43526)]
private def c2002g22 := absTableU 8 45365 c2002g22Quotes
private theorem c2002g22OK : p271.wheel.CapTable c2002g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 45365 c2002g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2002 := ((((c2002g0 ++ c2002g1) ++ (c2002g2 ++ (c2002g3 ++ c2002g4))) ++ ((c2002g5 ++ (c2002g6 ++ c2002g7)) ++ (c2002g8 ++ (c2002g9 ++ c2002g10)))) ++ (((c2002g11 ++ (c2002g12 ++ c2002g13)) ++ (c2002g14 ++ (c2002g15 ++ c2002g16))) ++ ((c2002g17 ++ (c2002g18 ++ c2002g19)) ++ (c2002g20 ++ (c2002g21 ++ c2002g22)))))
theorem paid2002 : PrimeHeightJob row job step2002 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2002g0OK c2002g1OK) (PhysicalCap.append c2002g2OK (PhysicalCap.append c2002g3OK c2002g4OK))) (PhysicalCap.append (PhysicalCap.append c2002g5OK (PhysicalCap.append c2002g6OK c2002g7OK)) (PhysicalCap.append c2002g8OK (PhysicalCap.append c2002g9OK c2002g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2002g11OK (PhysicalCap.append c2002g12OK c2002g13OK)) (PhysicalCap.append c2002g14OK (PhysicalCap.append c2002g15OK c2002g16OK))) (PhysicalCap.append (PhysicalCap.append c2002g17OK (PhysicalCap.append c2002g18OK c2002g19OK)) (PhysicalCap.append c2002g20OK (PhysicalCap.append c2002g21OK c2002g22OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2002 rfl (by decide +kernel) (by decide +kernel)
def step2004 := priorityStep (42499833333333333333333389/49920000000000000000000000) (255193406666666666666667001/299520000000000000000000000) 1317152438491000000 240166000000 762091610000000
private def c2004g0Quotes : List (ℕ×ℕ) := [(47,36067),(43,36107),(37,36153),(9,36185),(27,36196),(25,36221),(23,36242),(30,36258),(14,36294),(1,36302),(46,36305),(3,36341),(3,36345),(43,36352),(18,36387),(0,36405)]
private def c2004g0 := absTableU 8 37483 c2004g0Quotes
private theorem c2004g0OK : p271.wheel.CapTable c2004g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37483 c2004g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g1Quotes : List (ℕ×ℕ) := [(15,36413),(11,36422),(33,36438),(15,36466),(3,36483),(27,36489),(26,36511),(12,36530),(9,36540),(0,36557),(25,36558),(27,36584),(0,36604),(0,36605),(16,36606),(0,36621)]
private def c2004g1 := absTableU 8 37873 c2004g1Quotes
private theorem c2004g1OK : p271.wheel.CapTable c2004g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37873 c2004g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g2Quotes : List (ℕ×ℕ) := [(19,36637),(1,36658),(7,36660),(7,36666),(7,36671),(6,36679),(31,36691),(0,36709),(8,36711),(10,36721),(11,36724),(22,36738),(8,36757),(14,36762),(7,36775),(0,36781)]
private def c2004g2 := absTableU 8 38123 c2004g2Quotes
private theorem c2004g2OK : p271.wheel.CapTable c2004g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38123 c2004g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g3Quotes : List (ℕ×ℕ) := [(0,36815),(12,36816),(0,36825),(28,36827),(0,36849),(19,36851),(5,36869),(21,36873),(7,36893),(20,36901),(7,36926),(1,36931),(0,36934),(6,36936),(15,36945),(0,36954)]
private def c2004g3 := absTableU 8 38329 c2004g3Quotes
private theorem c2004g3OK : p271.wheel.CapTable c2004g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38329 c2004g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g4Quotes : List (ℕ×ℕ) := [(7,36968),(8,36976),(17,36982),(4,36993),(15,36998),(4,37017),(3,37022),(1,37026),(14,37030),(15,37043),(5,37050),(2,37060),(6,37062),(5,37067),(25,37074),(0,37087)]
private def c2004g4 := absTableU 8 38500 c2004g4Quotes
private theorem c2004g4OK : p271.wheel.CapTable c2004g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38500 c2004g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g5Quotes : List (ℕ×ℕ) := [(5,37099),(6,37104),(10,37109),(8,37123),(9,37127),(13,37143),(10,37149),(15,37163),(1,37178),(15,37180),(11,37193),(12,37205),(0,37216),(2,37217),(0,37221),(0,37222)]
private def c2004g5 := absTableU 8 38655 c2004g5Quotes
private theorem c2004g5OK : p271.wheel.CapTable c2004g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38655 c2004g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g6Quotes : List (ℕ×ℕ) := [(7,37224),(22,37236),(7,37258),(34,37265),(15,37294),(0,37306),(0,37307),(1,37309),(3,37310),(2,37315),(8,37319),(0,37326),(19,37328),(15,37341),(7,37355),(0,37364)]
private def c2004g6 := absTableU 8 38789 c2004g6Quotes
private theorem c2004g6OK : p271.wheel.CapTable c2004g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38789 c2004g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g7Quotes : List (ℕ×ℕ) := [(23,37368),(7,37387),(5,37401),(1,37406),(9,37410),(7,37416),(8,37425),(2,37434),(0,37439),(7,37440),(11,37450),(3,37458),(0,37462),(3,37463),(0,37468),(0,37470)]
private def c2004g7 := absTableU 8 38951 c2004g7Quotes
private theorem c2004g7OK : p271.wheel.CapTable c2004g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38951 c2004g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g8Quotes : List (ℕ×ℕ) := [(8,37478),(10,37489),(9,37498),(4,37510),(16,37515),(0,37524),(8,37527),(0,37537),(1,37538),(15,37542),(11,37556),(5,37566),(0,37570),(0,37571),(3,37574),(0,37579)]
private def c2004g8 := absTableU 8 39072 c2004g8Quotes
private theorem c2004g8OK : p271.wheel.CapTable c2004g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39072 c2004g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g9Quotes : List (ℕ×ℕ) := [(1,37590),(10,37593),(7,37602),(14,37614),(0,37622),(4,37623),(13,37632),(3,37636),(1,37641),(3,37645),(0,37649),(2,37651),(11,37655),(5,37668),(9,37672),(0,37683)]
private def c2004g9 := absTableU 8 39189 c2004g9Quotes
private theorem c2004g9OK : p271.wheel.CapTable c2004g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39189 c2004g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g10Quotes : List (ℕ×ℕ) := [(7,37687),(5,37694),(5,37699),(3,37706),(1,37709),(1,37712),(7,37715),(7,37723),(0,37728),(7,37730),(14,37734),(4,37743),(2,37748),(4,37751),(8,37756),(0,37763)]
private def c2004g10 := absTableU 8 39289 c2004g10Quotes
private theorem c2004g10OK : p271.wheel.CapTable c2004g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39289 c2004g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g11Quotes : List (ℕ×ℕ) := [(0,37767),(0,37768),(7,37770),(2,37775),(2,37778),(9,37781),(5,37786),(8,37794),(2,37802),(9,37810),(12,37815),(3,37821),(2,37827),(3,37829),(3,37835),(0,37838)]
private def c2004g11 := absTableU 8 39383 c2004g11Quotes
private theorem c2004g11OK : p271.wheel.CapTable c2004g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39383 c2004g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g12Quotes : List (ℕ×ℕ) := [(8,37853),(3,37868),(0,37870),(5,37871),(0,37878),(0,37879),(7,37881),(0,37888),(2,37890),(0,37891),(9,37893),(0,37899),(1,37900),(8,37904),(2,37913),(0,37916)]
private def c2004g12 := absTableU 8 39483 c2004g12Quotes
private theorem c2004g12OK : p271.wheel.CapTable c2004g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39483 c2004g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g13Quotes : List (ℕ×ℕ) := [(16,37924),(4,37935),(1,37940),(3,37941),(14,37947),(3,37953),(6,37959),(5,37966),(2,37973),(18,37977),(3,37990),(4,37992),(8,37997),(1,38004),(1,38005),(0,38008)]
private def c2004g13 := absTableU 8 39553 c2004g13Quotes
private theorem c2004g13OK : p271.wheel.CapTable c2004g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39553 c2004g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g14Quotes : List (ℕ×ℕ) := [(0,38015),(3,38016),(5,38021),(22,38024),(4,38041),(12,38046),(6,38054),(1,38062),(3,38065),(7,38067),(9,38076),(3,38085),(1,38090),(0,38093),(8,38096),(0,38103)]
private def c2004g14 := absTableU 8 39665 c2004g14Quotes
private theorem c2004g14OK : p271.wheel.CapTable c2004g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39665 c2004g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g15Quotes : List (ℕ×ℕ) := [(4,38122),(2,38127),(17,38130),(5,38141),(13,38147),(15,38157),(14,38173),(1,38176),(2,38179),(5,38183),(2,38189),(14,38191),(11,38201),(8,38211),(1,38224),(0,38227)]
private def c2004g15 := absTableU 8 39791 c2004g15Quotes
private theorem c2004g15OK : p271.wheel.CapTable c2004g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39791 c2004g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g16Quotes : List (ℕ×ℕ) := [(0,38229),(16,38230),(8,38252),(14,38261),(2,38273),(11,38278),(9,38287),(21,38298),(2,38316),(8,38318),(1,38328),(13,38330),(3,38348),(0,38354),(5,38357),(0,38359)]
private def c2004g16 := absTableU 8 39926 c2004g16Quotes
private theorem c2004g16OK : p271.wheel.CapTable c2004g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 39926 c2004g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g17Quotes : List (ℕ×ℕ) := [(8,38377),(1,38388),(2,38393),(13,38396),(8,38406),(4,38412),(8,38418),(7,38425),(14,38434),(4,38445),(1,38451),(0,38453),(3,38455),(0,38459),(41,38461),(0,38487)]
private def c2004g17 := absTableU 8 40073 c2004g17Quotes
private theorem c2004g17OK : p271.wheel.CapTable c2004g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40073 c2004g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g18Quotes : List (ℕ×ℕ) := [(3,38514),(0,38518),(3,38519),(1,38524),(20,38526),(4,38539),(9,38545),(1,38555),(0,38558),(9,38560),(2,38568),(22,38573),(0,38593),(27,38595),(12,38612),(0,38627)]
private def c2004g18 := absTableU 8 40234 c2004g18Quotes
private theorem c2004g18OK : p271.wheel.CapTable c2004g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40234 c2004g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g19Quotes : List (ℕ×ℕ) := [(7,38647),(2,38656),(6,38658),(13,38665),(11,38673),(7,38680),(28,38688),(8,38716),(9,38722),(13,38726),(2,38743),(1,38745),(9,38747),(7,38752),(9,38756),(0,38764)]
private def c2004g19 := absTableU 8 40384 c2004g19Quotes
private theorem c2004g19OK : p271.wheel.CapTable c2004g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40384 c2004g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g20Quotes : List (ℕ×ℕ) := [(22,38797),(0,38818),(24,38819),(19,38842),(5,38868),(0,38873),(1,38874),(1,38876),(58,38879),(4,38931),(23,38936),(6,38960),(7,38966),(7,38979),(1,38980),(0,38983)]
private def c2004g20 := absTableU 8 40569 c2004g20Quotes
private theorem c2004g20OK : p271.wheel.CapTable c2004g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40569 c2004g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g21Quotes : List (ℕ×ℕ) := [(32,38996),(32,39021),(20,39055),(31,39073),(30,39096),(3,39117),(6,39122),(1,39127),(1,39131),(8,39135),(32,39146),(7,39175),(7,39184),(43,39195),(16,39225),(0,39242)]
private def c2004g21 := absTableU 8 40777 c2004g21Quotes
private theorem c2004g21OK : p271.wheel.CapTable c2004g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 40777 c2004g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g22Quotes : List (ℕ×ℕ) := [(4,39270),(8,39276),(30,39285),(13,39311),(12,39326),(0,39342),(33,39344),(16,39367),(56,39379),(13,39422),(22,39437),(45,39449),(15,39500),(0,39513),(2,39515),(0,39523)]
private def c2004g22 := absTableU 8 41090 c2004g22Quotes
private theorem c2004g22OK : p271.wheel.CapTable c2004g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41090 c2004g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g23Quotes : List (ℕ×ℕ) := [(35,39561),(23,39596),(58,39620),(5,39680),(22,39688),(2,39710),(36,39714),(43,39741),(31,39782),(39,39818),(76,39851),(20,39915),(45,39925),(4,39970),(47,39973),(0,40013)]
private def c2004g23 := absTableU 8 41430 c2004g23Quotes
private theorem c2004g23OK : p271.wheel.CapTable c2004g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41430 c2004g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2004g24Quotes : List (ℕ×ℕ) := [(115,40029),(43,40137),(67,40178),(5,40232),(11,40240),(158,40251),(60,40397),(82,40451),(151,40544),(0,40671)]
private def c2004g24 := absTableU 8 41946 c2004g24Quotes
private theorem c2004g24OK : p271.wheel.CapTable c2004g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 41946 c2004g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2004 := ((((c2004g0 ++ (c2004g1 ++ c2004g2)) ++ (c2004g3 ++ (c2004g4 ++ c2004g5))) ++ ((c2004g6 ++ (c2004g7 ++ c2004g8)) ++ (c2004g9 ++ (c2004g10 ++ c2004g11)))) ++ (((c2004g12 ++ (c2004g13 ++ c2004g14)) ++ (c2004g15 ++ (c2004g16 ++ c2004g17))) ++ ((c2004g18 ++ (c2004g19 ++ c2004g20)) ++ ((c2004g21 ++ c2004g22) ++ (c2004g23 ++ c2004g24)))))
theorem paid2004 : PrimeHeightJob row job step2004 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2004g0OK (PhysicalCap.append c2004g1OK c2004g2OK)) (PhysicalCap.append c2004g3OK (PhysicalCap.append c2004g4OK c2004g5OK))) (PhysicalCap.append (PhysicalCap.append c2004g6OK (PhysicalCap.append c2004g7OK c2004g8OK)) (PhysicalCap.append c2004g9OK (PhysicalCap.append c2004g10OK c2004g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2004g12OK (PhysicalCap.append c2004g13OK c2004g14OK)) (PhysicalCap.append c2004g15OK (PhysicalCap.append c2004g16OK c2004g17OK))) (PhysicalCap.append (PhysicalCap.append c2004g18OK (PhysicalCap.append c2004g19OK c2004g20OK)) (PhysicalCap.append (PhysicalCap.append c2004g21OK c2004g22OK) (PhysicalCap.append c2004g23OK c2004g24OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2004 rfl (by decide +kernel) (by decide +kernel)
def step2006 := priorityStep (255193406666666666666667001/299520000000000000000000000) (63846953333333333333333417/74880000000000000000000000) 1314761732102000000 239617000000 761511268000000
private def c2006g0Quotes : List (ℕ×ℕ) := [(34,33694),(32,33720),(35,33754),(14,33784),(20,33804),(10,33821),(28,33826),(2,33856),(30,33857),(9,33887),(22,33895),(1,33914),(13,33918),(3,33936),(20,33940),(0,33952)]
private def c2006g0 := absTableU 8 34835 c2006g0Quotes
private theorem c2006g0OK : p271.wheel.CapTable c2006g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34835 c2006g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g1Quotes : List (ℕ×ℕ) := [(15,33958),(12,33975),(2,33984),(25,33988),(6,34011),(3,34018),(16,34024),(3,34040),(19,34041),(9,34061),(1,34067),(18,34068),(15,34081),(7,34101),(10,34111),(0,34119)]
private def c2006g1 := absTableU 8 35128 c2006g1Quotes
private theorem c2006g1OK : p271.wheel.CapTable c2006g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35128 c2006g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g2Quotes : List (ℕ×ℕ) := [(0,34132),(11,34136),(0,34146),(7,34147),(7,34154),(7,34162),(6,34169),(1,34173),(1,34176),(13,34180),(3,34191),(16,34193),(0,34205),(9,34206),(16,34213),(0,34231)]
private def c2006g2 := absTableU 8 35318 c2006g2Quotes
private theorem c2006g2OK : p271.wheel.CapTable c2006g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35318 c2006g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g3Quotes : List (ℕ×ℕ) := [(6,34239),(2,34246),(25,34249),(1,34268),(12,34274),(20,34284),(1,34296),(4,34298),(10,34304),(22,34311),(4,34333),(19,34336),(4,34358),(7,34361),(4,34370),(0,34378)]
private def c2006g3 := absTableU 8 35448 c2006g3Quotes
private theorem c2006g3OK : p271.wheel.CapTable c2006g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35448 c2006g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g4Quotes : List (ℕ×ℕ) := [(0,34380),(6,34382),(4,34388),(27,34392),(2,34411),(1,34415),(23,34417),(21,34439),(0,34452),(4,34454),(6,34460),(0,34469),(32,34470),(3,34500),(17,34502),(0,34515)]
private def c2006g4 := absTableU 8 35609 c2006g4Quotes
private theorem c2006g4OK : p271.wheel.CapTable c2006g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35609 c2006g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g5Quotes : List (ℕ×ℕ) := [(19,34517),(1,34529),(6,34531),(7,34537),(12,34544),(10,34554),(3,34570),(10,34575),(0,34581),(19,34583),(4,34602),(0,34605),(6,34607),(2,34616),(10,34620),(0,34630)]
private def c2006g5 := absTableU 8 35771 c2006g5Quotes
private theorem c2006g5OK : p271.wheel.CapTable c2006g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35771 c2006g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g6Quotes : List (ℕ×ℕ) := [(19,34639),(2,34656),(13,34660),(8,34665),(15,34676),(4,34684),(5,34690),(2,34694),(3,34700),(0,34703),(9,34705),(11,34713),(4,34726),(3,34731),(29,34736),(0,34765)]
private def c2006g6 := absTableU 8 35900 c2006g6Quotes
private theorem c2006g6OK : p271.wheel.CapTable c2006g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35900 c2006g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g7Quotes : List (ℕ×ℕ) := [(6,34770),(0,34775),(3,34776),(0,34779),(21,34781),(1,34797),(9,34799),(0,34808),(10,34811),(15,34825),(0,34836),(1,34837),(4,34838),(5,34845),(3,34850),(0,34853)]
private def c2006g7 := absTableU 8 36047 c2006g7Quotes
private theorem c2006g7OK : p271.wheel.CapTable c2006g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36047 c2006g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g8Quotes : List (ℕ×ℕ) := [(0,34867),(9,34870),(17,34876),(9,34891),(1,34896),(12,34899),(4,34912),(2,34918),(0,34920),(8,34921),(7,34929),(4,34937),(9,34940),(2,34943),(20,34946),(0,34967)]
private def c2006g8 := absTableU 8 36157 c2006g8Quotes
private theorem c2006g8OK : p271.wheel.CapTable c2006g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36157 c2006g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g9Quotes : List (ℕ×ℕ) := [(5,34968),(1,34975),(4,34978),(8,34984),(17,34992),(4,35009),(0,35018),(1,35019),(9,35022),(4,35027),(7,35035),(5,35044),(12,35051),(4,35057),(16,35062),(0,35079)]
private def c2006g9 := absTableU 8 36279 c2006g9Quotes
private theorem c2006g9OK : p271.wheel.CapTable c2006g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36279 c2006g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g10Quotes : List (ℕ×ℕ) := [(0,35080),(0,35082),(33,35084),(1,35105),(1,35108),(1,35109),(1,35112),(8,35116),(13,35125),(13,35136),(6,35141),(1,35149),(4,35151),(0,35158),(5,35159),(0,35165)]
private def c2006g10 := absTableU 8 36392 c2006g10Quotes
private theorem c2006g10OK : p271.wheel.CapTable c2006g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36392 c2006g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g11Quotes : List (ℕ×ℕ) := [(17,35166),(10,35180),(12,35184),(0,35199),(6,35201),(6,35207),(4,35211),(3,35217),(2,35224),(2,35229),(21,35232),(0,35248),(6,35250),(5,35261),(5,35266),(0,35273)]
private def c2006g11 := absTableU 8 36495 c2006g11Quotes
private theorem c2006g11OK : p271.wheel.CapTable c2006g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36495 c2006g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g12Quotes : List (ℕ×ℕ) := [(7,35275),(2,35282),(1,35285),(5,35288),(4,35296),(1,35300),(9,35304),(0,35314),(4,35316),(19,35322),(7,35336),(0,35342),(9,35344),(0,35348),(2,35349),(0,35353)]
private def c2006g12 := absTableU 8 36611 c2006g12Quotes
private theorem c2006g12OK : p271.wheel.CapTable c2006g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36611 c2006g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g13Quotes : List (ℕ×ℕ) := [(5,35354),(5,35362),(2,35370),(1,35373),(1,35378),(14,35379),(0,35386),(11,35388),(3,35393),(0,35397),(1,35399),(0,35401),(20,35403),(6,35416),(3,35421),(0,35426)]
private def c2006g13 := absTableU 8 36697 c2006g13Quotes
private theorem c2006g13OK : p271.wheel.CapTable c2006g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36697 c2006g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g14Quotes : List (ℕ×ℕ) := [(9,35428),(2,35440),(6,35443),(0,35448),(1,35450),(5,35453),(10,35463),(14,35472),(6,35483),(4,35486),(0,35491),(2,35493),(12,35494),(7,35505),(4,35515),(0,35520)]
private def c2006g14 := absTableU 8 36785 c2006g14Quotes
private theorem c2006g14OK : p271.wheel.CapTable c2006g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36785 c2006g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g15Quotes : List (ℕ×ℕ) := [(10,35525),(1,35529),(1,35530),(12,35532),(24,35548),(0,35566),(8,35567),(3,35570),(0,35574),(1,35576),(4,35578),(2,35584),(4,35589),(11,35596),(14,35603),(0,35618)]
private def c2006g15 := absTableU 8 36885 c2006g15Quotes
private theorem c2006g15OK : p271.wheel.CapTable c2006g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36885 c2006g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g16Quotes : List (ℕ×ℕ) := [(1,35620),(5,35622),(11,35632),(15,35643),(8,35657),(3,35665),(2,35670),(5,35673),(13,35676),(0,35692),(0,35696),(3,35698),(9,35704),(9,35707),(2,35715),(0,35719)]
private def c2006g16 := absTableU 8 36996 c2006g16Quotes
private theorem c2006g16OK : p271.wheel.CapTable c2006g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36996 c2006g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g17Quotes : List (ℕ×ℕ) := [(3,35727),(25,35731),(1,35748),(1,35751),(0,35755),(1,35758),(0,35761),(0,35762),(4,35763),(25,35769),(0,35794),(6,35796),(15,35801),(2,35807),(13,35810),(0,35824)]
private def c2006g17 := absTableU 8 37103 c2006g17Quotes
private theorem c2006g17OK : p271.wheel.CapTable c2006g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37103 c2006g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g18Quotes : List (ℕ×ℕ) := [(1,35826),(1,35829),(6,35831),(13,35837),(0,35843),(0,35844),(9,35845),(1,35858),(17,35862),(3,35871),(20,35874),(4,35890),(13,35897),(3,35917),(12,35922),(0,35933)]
private def c2006g18 := absTableU 8 37215 c2006g18Quotes
private theorem c2006g18OK : p271.wheel.CapTable c2006g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37215 c2006g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g19Quotes : List (ℕ×ℕ) := [(8,35935),(6,35944),(0,35948),(1,35950),(22,35952),(6,35970),(4,35976),(1,35981),(0,35983),(1,35984),(10,35987),(15,35997),(0,36008),(10,36010),(5,36023),(0,36028)]
private def c2006g19 := absTableU 8 37338 c2006g19Quotes
private theorem c2006g19OK : p271.wheel.CapTable c2006g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37338 c2006g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g20Quotes : List (ℕ×ℕ) := [(1,36045),(32,36048),(1,36073),(4,36075),(19,36086),(15,36100),(7,36114),(7,36118),(5,36129),(2,36133),(2,36138),(12,36144),(0,36156),(13,36158),(5,36169),(0,36173)]
private def c2006g20 := absTableU 8 37459 c2006g20Quotes
private theorem c2006g20OK : p271.wheel.CapTable c2006g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37459 c2006g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g21Quotes : List (ℕ×ℕ) := [(2,36180),(0,36184),(2,36185),(14,36189),(10,36206),(13,36212),(5,36228),(41,36236),(0,36262),(1,36264),(1,36266),(1,36270),(25,36272),(38,36297),(8,36322),(0,36334)]
private def c2006g21 := absTableU 8 37609 c2006g21Quotes
private theorem c2006g21OK : p271.wheel.CapTable c2006g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37609 c2006g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g22Quotes : List (ℕ×ℕ) := [(1,36341),(1,36343),(3,36345),(21,36352),(0,36368),(4,36370),(3,36373),(25,36377),(1,36399),(31,36402),(17,36431),(20,36447),(2,36466),(6,36470),(10,36479),(0,36490)]
private def c2006g22 := absTableU 8 37796 c2006g22Quotes
private theorem c2006g22OK : p271.wheel.CapTable c2006g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37796 c2006g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g23Quotes : List (ℕ×ℕ) := [(20,36510),(11,36525),(0,36533),(9,36535),(3,36544),(0,36551),(1,36553),(40,36557),(17,36592),(6,36608),(16,36613),(26,36628),(9,36658),(17,36666),(29,36682),(0,36703)]
private def c2006g23 := absTableU 8 37982 c2006g23Quotes
private theorem c2006g23OK : p271.wheel.CapTable c2006g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 37982 c2006g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g24Quotes : List (ℕ×ℕ) := [(1,36717),(23,36720),(0,36737),(8,36738),(5,36746),(6,36750),(34,36755),(77,36783),(5,36853),(5,36857),(8,36864),(28,36872),(4,36897),(16,36904),(0,36921),(0,36923)]
private def c2006g24 := absTableU 8 38214 c2006g24Quotes
private theorem c2006g24OK : p271.wheel.CapTable c2006g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38214 c2006g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g25Quotes : List (ℕ×ℕ) := [(66,36943),(11,36993),(56,37008),(10,37060),(3,37069),(0,37072),(34,37074),(41,37099),(37,37141),(56,37174),(22,37228),(8,37254),(39,37261),(1,37296),(69,37299),(0,37355)]
private def c2006g25 := absTableU 8 38468 c2006g25Quotes
private theorem c2006g25OK : p271.wheel.CapTable c2006g25 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38468 c2006g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2006g26Quotes : List (ℕ×ℕ) := [(40,37398),(18,37442),(32,37458),(71,37484),(33,37549),(47,37582),(124,37628),(37,37737),(34,37773),(67,37810),(140,37869),(0,37991)]
private def c2006g26 := absTableU 8 38982 c2006g26Quotes
private theorem c2006g26OK : p271.wheel.CapTable c2006g26 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 38982 c2006g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2006 := ((((c2006g0 ++ (c2006g1 ++ c2006g2)) ++ (c2006g3 ++ (c2006g4 ++ c2006g5))) ++ ((c2006g6 ++ (c2006g7 ++ c2006g8)) ++ ((c2006g9 ++ c2006g10) ++ (c2006g11 ++ c2006g12)))) ++ (((c2006g13 ++ (c2006g14 ++ c2006g15)) ++ ((c2006g16 ++ c2006g17) ++ (c2006g18 ++ c2006g19))) ++ ((c2006g20 ++ (c2006g21 ++ c2006g22)) ++ ((c2006g23 ++ c2006g24) ++ (c2006g25 ++ c2006g26)))))
theorem paid2006 : PrimeHeightJob row job step2006 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2006g0OK (PhysicalCap.append c2006g1OK c2006g2OK)) (PhysicalCap.append c2006g3OK (PhysicalCap.append c2006g4OK c2006g5OK))) (PhysicalCap.append (PhysicalCap.append c2006g6OK (PhysicalCap.append c2006g7OK c2006g8OK)) (PhysicalCap.append (PhysicalCap.append c2006g9OK c2006g10OK) (PhysicalCap.append c2006g11OK c2006g12OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2006g13OK (PhysicalCap.append c2006g14OK c2006g15OK)) (PhysicalCap.append (PhysicalCap.append c2006g16OK c2006g17OK) (PhysicalCap.append c2006g18OK c2006g19OK))) (PhysicalCap.append (PhysicalCap.append c2006g20OK (PhysicalCap.append c2006g21OK c2006g22OK)) (PhysicalCap.append (PhysicalCap.append c2006g23OK c2006g24OK) (PhysicalCap.append c2006g25OK c2006g26OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2006 rfl (by decide +kernel) (by decide +kernel)
def step2008 := priorityStep (63846953333333333333333417/74880000000000000000000000) (17038814666666666666666689/19968000000000000000000000) 1312662896469000000 239070000000 760931810000000
private def c2008g0Quotes : List (ℕ×ℕ) := [(49,31487),(48,31540),(39,31590),(10,31626),(39,31637),(23,31667),(6,31687),(22,31691),(17,31717),(11,31738),(23,31750),(7,31770),(13,31778),(12,31793),(20,31808),(0,31821)]
private def c2008g0 := absTableU 8 32417 c2008g0Quotes
private theorem c2008g0OK : p271.wheel.CapTable c2008g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32417 c2008g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g1Quotes : List (ℕ×ℕ) := [(5,31822),(42,31825),(0,31864),(12,31866),(21,31877),(12,31896),(12,31907),(19,31917),(4,31933),(11,31939),(28,31954),(23,31976),(1,31999),(10,32002),(1,32010),(0,32013)]
private def c2008g1 := absTableU 8 32772 c2008g1Quotes
private theorem c2008g1OK : p271.wheel.CapTable c2008g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32772 c2008g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g2Quotes : List (ℕ×ℕ) := [(21,32022),(20,32040),(12,32056),(2,32067),(20,32072),(9,32085),(2,32096),(5,32106),(1,32117),(14,32121),(18,32137),(13,32153),(13,32164),(1,32172),(11,32175),(0,32190)]
private def c2008g2 := absTableU 8 32995 c2008g2Quotes
private theorem c2008g2OK : p271.wheel.CapTable c2008g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32995 c2008g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g3Quotes : List (ℕ×ℕ) := [(2,32207),(8,32210),(10,32218),(4,32228),(12,32233),(6,32245),(3,32253),(3,32259),(7,32264),(0,32274),(10,32276),(5,32284),(11,32289),(10,32296),(9,32306),(0,32314)]
private def c2008g3 := absTableU 8 33195 c2008g3Quotes
private theorem c2008g3OK : p271.wheel.CapTable c2008g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33195 c2008g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g4Quotes : List (ℕ×ℕ) := [(0,32315),(15,32317),(1,32334),(31,32336),(0,32359),(0,32360),(15,32363),(0,32373),(24,32375),(2,32393),(9,32396),(3,32404),(8,32405),(6,32416),(11,32420),(0,32433)]
private def c2008g4 := absTableU 8 33311 c2008g4Quotes
private theorem c2008g4OK : p271.wheel.CapTable c2008g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33311 c2008g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g5Quotes : List (ℕ×ℕ) := [(20,32441),(0,32462),(8,32464),(12,32471),(0,32481),(3,32482),(7,32485),(10,32490),(13,32501),(0,32518),(1,32520),(0,32524),(12,32526),(8,32537),(11,32546),(0,32553)]
private def c2008g5 := absTableU 8 33460 c2008g5Quotes
private theorem c2008g5OK : p271.wheel.CapTable c2008g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33460 c2008g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g6Quotes : List (ℕ×ℕ) := [(1,32563),(9,32566),(1,32577),(5,32579),(9,32584),(0,32594),(1,32596),(1,32598),(2,32602),(15,32607),(6,32617),(1,32624),(2,32626),(8,32630),(1,32634),(0,32636)]
private def c2008g6 := absTableU 8 33586 c2008g6Quotes
private theorem c2008g6OK : p271.wheel.CapTable c2008g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33586 c2008g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g7Quotes : List (ℕ×ℕ) := [(6,32642),(3,32647),(7,32652),(0,32659),(22,32660),(2,32673),(0,32678),(0,32679),(2,32681),(0,32684),(2,32686),(7,32690),(0,32692),(3,32693),(15,32696),(0,32710)]
private def c2008g7 := absTableU 8 33668 c2008g7Quotes
private theorem c2008g7OK : p271.wheel.CapTable c2008g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33668 c2008g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g8Quotes : List (ℕ×ℕ) := [(1,32720),(2,32722),(5,32728),(13,32733),(9,32746),(1,32750),(6,32753),(5,32762),(1,32767),(8,32769),(3,32773),(0,32780),(0,32782),(2,32784),(6,32785),(0,32789)]
private def c2008g8 := absTableU 8 33766 c2008g8Quotes
private theorem c2008g8OK : p271.wheel.CapTable c2008g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33766 c2008g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g9Quotes : List (ℕ×ℕ) := [(2,32812),(2,32814),(3,32819),(8,32822),(8,32835),(0,32842),(5,32843),(4,32846),(1,32852),(9,32855),(5,32859),(4,32866),(3,32868),(15,32875),(1,32888),(0,32891)]
private def c2008g9 := absTableU 8 33870 c2008g9Quotes
private theorem c2008g9OK : p271.wheel.CapTable c2008g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33870 c2008g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g10Quotes : List (ℕ×ℕ) := [(1,32898),(0,32902),(0,32903),(20,32905),(7,32914),(8,32921),(1,32928),(0,32930),(0,32932),(15,32933),(18,32942),(9,32954),(1,32964),(0,32968),(3,32969),(0,32974)]
private def c2008g10 := absTableU 8 33959 c2008g10Quotes
private theorem c2008g10OK : p271.wheel.CapTable c2008g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33959 c2008g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g11Quotes : List (ℕ×ℕ) := [(0,32978),(3,32980),(25,32985),(4,33000),(10,33007),(1,33014),(1,33018),(3,33024),(5,33028),(8,33035),(6,33043),(6,33049),(5,33057),(7,33069),(8,33072),(0,33082)]
private def c2008g11 := absTableU 8 34059 c2008g11Quotes
private theorem c2008g11OK : p271.wheel.CapTable c2008g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34059 c2008g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g12Quotes : List (ℕ×ℕ) := [(5,33083),(4,33087),(0,33092),(1,33094),(1,33096),(10,33100),(9,33111),(0,33116),(1,33118),(6,33120),(3,33132),(3,33134),(9,33135),(0,33143),(0,33145),(0,33146)]
private def c2008g12 := absTableU 8 34167 c2008g12Quotes
private theorem c2008g12OK : p271.wheel.CapTable c2008g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34167 c2008g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g13Quotes : List (ℕ×ℕ) := [(5,33148),(1,33154),(0,33157),(4,33159),(1,33165),(5,33169),(0,33173),(0,33174),(13,33175),(9,33189),(3,33195),(7,33200),(0,33204),(2,33206),(10,33209),(0,33217)]
private def c2008g13 := absTableU 8 34236 c2008g13Quotes
private theorem c2008g13OK : p271.wheel.CapTable c2008g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34236 c2008g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g14Quotes : List (ℕ×ℕ) := [(1,33224),(0,33227),(0,33229),(2,33231),(2,33236),(18,33240),(1,33252),(4,33253),(3,33258),(2,33263),(11,33265),(0,33277),(0,33278),(1,33280),(20,33283),(0,33300)]
private def c2008g14 := absTableU 8 34323 c2008g14Quotes
private theorem c2008g14OK : p271.wheel.CapTable c2008g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34323 c2008g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g15Quotes : List (ℕ×ℕ) := [(5,33305),(1,33307),(2,33309),(1,33313),(9,33315),(0,33322),(4,33323),(2,33332),(5,33337),(14,33339),(0,33346),(7,33348),(3,33358),(9,33363),(0,33373),(0,33376)]
private def c2008g15 := absTableU 8 34406 c2008g15Quotes
private theorem c2008g15OK : p271.wheel.CapTable c2008g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34406 c2008g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g16Quotes : List (ℕ×ℕ) := [(18,33379),(3,33396),(0,33398),(24,33400),(3,33416),(3,33421),(1,33422),(3,33424),(1,33431),(2,33433),(12,33436),(11,33444),(5,33453),(1,33460),(10,33463),(0,33469)]
private def c2008g16 := absTableU 8 34489 c2008g16Quotes
private theorem c2008g16OK : p271.wheel.CapTable c2008g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34489 c2008g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g17Quotes : List (ℕ×ℕ) := [(2,33489),(11,33492),(16,33503),(13,33520),(1,33530),(21,33534),(0,33557),(10,33558),(5,33569),(5,33575),(10,33579),(9,33593),(6,33598),(16,33607),(6,33618),(0,33625)]
private def c2008g17 := absTableU 8 34619 c2008g17Quotes
private theorem c2008g17OK : p271.wheel.CapTable c2008g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34619 c2008g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g18Quotes : List (ℕ×ℕ) := [(4,33636),(0,33644),(0,33646),(0,33647),(2,33650),(0,33653),(3,33654),(12,33658),(21,33672),(9,33699),(18,33708),(6,33720),(2,33727),(14,33732),(1,33743),(0,33746)]
private def c2008g18 := absTableU 8 34790 c2008g18Quotes
private theorem c2008g18OK : p271.wheel.CapTable c2008g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34790 c2008g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g19Quotes : List (ℕ×ℕ) := [(10,33748),(15,33764),(12,33773),(6,33783),(19,33791),(15,33815),(9,33822),(4,33830),(10,33837),(4,33847),(11,33854),(1,33864),(2,33866),(12,33868),(15,33879),(0,33893)]
private def c2008g19 := absTableU 8 34898 c2008g19Quotes
private theorem c2008g19OK : p271.wheel.CapTable c2008g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 34898 c2008g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g20Quotes : List (ℕ×ℕ) := [(2,33914),(4,33919),(4,33924),(5,33933),(0,33939),(13,33940),(7,33948),(25,33953),(6,33981),(2,33984),(25,33988),(4,34011),(5,34016),(3,34024),(19,34029),(0,34046)]
private def c2008g20 := absTableU 8 35082 c2008g20Quotes
private theorem c2008g20OK : p271.wheel.CapTable c2008g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35082 c2008g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g21Quotes : List (ℕ×ℕ) := [(2,34051),(7,34055),(9,34061),(18,34067),(17,34079),(4,34101),(4,34109),(7,34112),(14,34118),(4,34132),(20,34138),(10,34160),(19,34166),(9,34185),(6,34193),(0,34199)]
private def c2008g21 := absTableU 8 35227 c2008g21Quotes
private theorem c2008g21OK : p271.wheel.CapTable c2008g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35227 c2008g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g22Quotes : List (ℕ×ℕ) := [(1,34216),(3,34220),(23,34225),(6,34237),(54,34245),(27,34290),(1,34309),(15,34313),(5,34330),(23,34333),(16,34356),(16,34376),(17,34390),(9,34401),(16,34410),(0,34430)]
private def c2008g22 := absTableU 8 35417 c2008g22Quotes
private theorem c2008g22OK : p271.wheel.CapTable c2008g22 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35417 c2008g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g23Quotes : List (ℕ×ℕ) := [(27,34441),(4,34466),(56,34470),(11,34518),(23,34525),(3,34544),(6,34550),(3,34551),(60,34557),(13,34620),(63,34635),(13,34684),(55,34700),(31,34754),(35,34783),(0,34818)]
private def c2008g23 := absTableU 8 35682 c2008g23Quotes
private theorem c2008g23OK : p271.wheel.CapTable c2008g23 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 35682 c2008g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2008g24Quotes : List (ℕ×ℕ) := [(10,34853),(6,34863),(32,34870),(73,34894),(54,34956),(20,35011),(30,35033),(110,35060),(41,35153),(31,35186),(19,35217),(128,35238),(20,35367),(109,35383),(0,35482)]
private def c2008g24 := absTableU 8 36140 c2008g24Quotes
private theorem c2008g24OK : p271.wheel.CapTable c2008g24 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 36140 c2008g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2008 := ((((c2008g0 ++ (c2008g1 ++ c2008g2)) ++ (c2008g3 ++ (c2008g4 ++ c2008g5))) ++ ((c2008g6 ++ (c2008g7 ++ c2008g8)) ++ (c2008g9 ++ (c2008g10 ++ c2008g11)))) ++ (((c2008g12 ++ (c2008g13 ++ c2008g14)) ++ (c2008g15 ++ (c2008g16 ++ c2008g17))) ++ ((c2008g18 ++ (c2008g19 ++ c2008g20)) ++ ((c2008g21 ++ c2008g22) ++ (c2008g23 ++ c2008g24)))))
theorem paid2008 : PrimeHeightJob row job step2008 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2008g0OK (PhysicalCap.append c2008g1OK c2008g2OK)) (PhysicalCap.append c2008g3OK (PhysicalCap.append c2008g4OK c2008g5OK))) (PhysicalCap.append (PhysicalCap.append c2008g6OK (PhysicalCap.append c2008g7OK c2008g8OK)) (PhysicalCap.append c2008g9OK (PhysicalCap.append c2008g10OK c2008g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2008g12OK (PhysicalCap.append c2008g13OK c2008g14OK)) (PhysicalCap.append c2008g15OK (PhysicalCap.append c2008g16OK c2008g17OK))) (PhysicalCap.append (PhysicalCap.append c2008g18OK (PhysicalCap.append c2008g19OK c2008g20OK)) (PhysicalCap.append (PhysicalCap.append c2008g21OK c2008g22OK) (PhysicalCap.append c2008g23OK c2008g24OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2008 rfl (by decide +kernel) (by decide +kernel)
def step2010 := priorityStep (17038814666666666666666689/19968000000000000000000000) (127888313333333333333333501/149760000000000000000000000) 1310427541491000000 238525000000 760353233000000
private def c2010g0Quotes : List (ℕ×ℕ) := [(57,29421),(41,29474),(12,29516),(31,29530),(24,29563),(23,29584),(3,29606),(33,29611),(16,29640),(45,29654),(4,29694),(14,29701),(45,29709),(7,29745),(11,29754),(0,29766)]
private def c2010g0 := absTableU 8 30139 c2010g0Quotes
private theorem c2010g0OK : p271.wheel.CapTable c2010g0 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 30139 c2010g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g1Quotes : List (ℕ×ℕ) := [(32,29772),(10,29802),(1,29809),(31,29810),(1,29843),(3,29847),(20,29849),(12,29868),(16,29879),(17,29899),(15,29918),(0,29928),(3,29929),(15,29936),(31,29949),(0,29978)]
private def c2010g1 := absTableU 8 30525 c2010g1Quotes
private theorem c2010g1OK : p271.wheel.CapTable c2010g1 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 30525 c2010g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g2Quotes : List (ℕ×ℕ) := [(1,29991),(7,29994),(19,30002),(0,30017),(7,30019),(5,30025),(26,30031),(16,30057),(1,30075),(14,30078),(11,30089),(13,30096),(2,30113),(1,30116),(3,30119),(0,30125)]
private def c2010g2 := absTableU 8 30762 c2010g2Quotes
private theorem c2010g2OK : p271.wheel.CapTable c2010g2 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 30762 c2010g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g3Quotes : List (ℕ×ℕ) := [(0,30128),(37,30129),(0,30162),(16,30163),(1,30181),(0,30182),(15,30185),(0,30199),(13,30200),(2,30212),(22,30214),(9,30239),(3,30248),(11,30253),(0,30260),(0,30263)]
private def c2010g3 := absTableU 8 30907 c2010g3Quotes
private theorem c2010g3OK : p271.wheel.CapTable c2010g3 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 30907 c2010g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g4Quotes : List (ℕ×ℕ) := [(4,30272),(4,30278),(17,30284),(10,30296),(1,30309),(1,30312),(1,30314),(21,30318),(8,30333),(4,30344),(9,30348),(5,30358),(0,30362),(19,30363),(5,30383),(0,30390)]
private def c2010g4 := absTableU 8 31061 c2010g4Quotes
private theorem c2010g4OK : p271.wheel.CapTable c2010g4 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31061 c2010g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g5Quotes : List (ℕ×ℕ) := [(0,30400),(22,30402),(0,30418),(0,30419),(3,30421),(22,30428),(3,30436),(0,30441),(3,30443),(5,30445),(3,30451),(1,30455),(18,30458),(2,30478),(10,30479),(0,30488)]
private def c2010g5 := absTableU 8 31195 c2010g5Quotes
private theorem c2010g5OK : p271.wheel.CapTable c2010g5 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31195 c2010g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g6Quotes : List (ℕ×ℕ) := [(11,30494),(0,30505),(17,30507),(5,30530),(1,30535),(0,30538),(3,30543),(0,30545),(3,30547),(16,30554),(5,30567),(5,30573),(0,30577),(3,30579),(0,30581),(0,30583)]
private def c2010g6 := absTableU 8 31314 c2010g6Quotes
private theorem c2010g6OK : p271.wheel.CapTable c2010g6 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31314 c2010g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g7Quotes : List (ℕ×ℕ) := [(20,30592),(0,30609),(1,30611),(15,30615),(6,30626),(1,30628),(3,30633),(6,30637),(1,30643),(6,30644),(4,30653),(4,30661),(6,30665),(3,30670),(1,30676),(0,30679)]
private def c2010g7 := absTableU 8 31405 c2010g7Quotes
private theorem c2010g7OK : p271.wheel.CapTable c2010g7 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31405 c2010g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g8Quotes : List (ℕ×ℕ) := [(0,30684),(21,30686),(13,30695),(4,30706),(3,30714),(9,30716),(3,30723),(3,30725),(22,30727),(5,30749),(11,30754),(3,30766),(1,30772),(1,30776),(1,30777),(0,30778)]
private def c2010g8 := absTableU 8 31507 c2010g8Quotes
private theorem c2010g8OK : p271.wheel.CapTable c2010g8 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31507 c2010g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g9Quotes : List (ℕ×ℕ) := [(11,30787),(6,30795),(1,30805),(10,30808),(9,30820),(12,30826),(2,30835),(6,30837),(0,30841),(1,30843),(7,30846),(2,30854),(6,30856),(10,30866),(2,30871),(0,30874)]
private def c2010g9 := absTableU 8 31631 c2010g9Quotes
private theorem c2010g9OK : p271.wheel.CapTable c2010g9 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31631 c2010g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g10Quotes : List (ℕ×ℕ) := [(4,30885),(4,30892),(2,30894),(7,30898),(1,30908),(6,30911),(0,30915),(3,30916),(7,30924),(6,30928),(6,30938),(5,30944),(2,30945),(8,30948),(7,30953),(0,30958)]
private def c2010g10 := absTableU 8 31747 c2010g10Quotes
private theorem c2010g10OK : p271.wheel.CapTable c2010g10 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31747 c2010g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g11Quotes : List (ℕ×ℕ) := [(5,30969),(22,30973),(0,30993),(1,30995),(12,30996),(1,31008),(19,31010),(0,31028),(5,31030),(1,31037),(5,31039),(0,31044),(1,31045),(7,31047),(2,31048),(0,31053)]
private def c2010g11 := absTableU 8 31839 c2010g11Quotes
private theorem c2010g11OK : p271.wheel.CapTable c2010g11 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31839 c2010g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g12Quotes : List (ℕ×ℕ) := [(1,31058),(5,31059),(24,31066),(0,31080),(0,31082),(0,31085),(23,31087),(18,31109),(0,31125),(1,31126),(5,31129),(6,31132),(33,31140),(6,31163),(0,31171),(0,31173)]
private def c2010g12 := absTableU 8 31939 c2010g12Quotes
private theorem c2010g12OK : p271.wheel.CapTable c2010g12 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 31939 c2010g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g13Quotes : List (ℕ×ℕ) := [(3,31184),(6,31187),(4,31192),(1,31200),(16,31203),(12,31214),(1,31224),(17,31227),(21,31244),(2,31267),(3,31270),(15,31273),(6,31289),(2,31291),(8,31296),(0,31303)]
private def c2010g13 := absTableU 8 32089 c2010g13Quotes
private theorem c2010g13OK : p271.wheel.CapTable c2010g13 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32089 c2010g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g14Quotes : List (ℕ×ℕ) := [(2,31312),(8,31313),(12,31322),(6,31336),(18,31345),(1,31354),(4,31358),(11,31363),(7,31375),(1,31381),(0,31385),(5,31387),(26,31397),(3,31420),(1,31425),(0,31428)]
private def c2010g14 := absTableU 8 32232 c2010g14Quotes
private theorem c2010g14OK : p271.wheel.CapTable c2010g14 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32232 c2010g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g15Quotes : List (ℕ×ℕ) := [(14,31438),(13,31454),(7,31463),(18,31469),(0,31487),(21,31488),(1,31506),(7,31509),(13,31516),(1,31531),(1,31538),(11,31542),(1,31556),(14,31558),(3,31568),(0,31573)]
private def c2010g15 := absTableU 8 32361 c2010g15Quotes
private theorem c2010g15OK : p271.wheel.CapTable c2010g15 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32361 c2010g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g16Quotes : List (ℕ×ℕ) := [(22,31582),(2,31593),(9,31598),(10,31613),(1,31621),(2,31624),(4,31628),(19,31633),(16,31655),(19,31661),(2,31681),(7,31685),(0,31687),(14,31688),(5,31699),(0,31711)]
private def c2010g16 := absTableU 8 32506 c2010g16Quotes
private theorem c2010g16OK : p271.wheel.CapTable c2010g16 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32506 c2010g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g17Quotes : List (ℕ×ℕ) := [(9,31725),(10,31735),(8,31747),(7,31755),(10,31762),(4,31772),(5,31775),(21,31784),(18,31805),(0,31816),(0,31817),(8,31819),(27,31826),(5,31855),(6,31856),(0,31864)]
private def c2010g17 := absTableU 8 32667 c2010g17Quotes
private theorem c2010g17OK : p271.wheel.CapTable c2010g17 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32667 c2010g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g18Quotes : List (ℕ×ℕ) := [(11,31870),(17,31882),(45,31896),(1,31933),(11,31936),(0,31947),(0,31950),(0,31952),(15,31954),(5,31963),(9,31971),(20,31981),(57,31999),(4,32050),(2,32053),(0,32058)]
private def c2010g18 := absTableU 8 32827 c2010g18Quotes
private theorem c2010g18OK : p271.wheel.CapTable c2010g18 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 32827 c2010g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g19Quotes : List (ℕ×ℕ) := [(2,32065),(22,32068),(11,32085),(6,32101),(6,32117),(0,32123),(5,32125),(38,32134),(23,32168),(24,32188),(7,32208),(20,32215),(25,32237),(3,32264),(4,32267),(0,32276)]
private def c2010g19 := absTableU 8 33049 c2010g19Quotes
private theorem c2010g19OK : p271.wheel.CapTable c2010g19 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33049 c2010g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g20Quotes : List (ℕ×ℕ) := [(2,32288),(7,32289),(26,32294),(27,32317),(10,32340),(45,32350),(4,32386),(31,32390),(5,32418),(32,32421),(18,32455),(27,32473),(7,32495),(13,32501),(72,32518),(0,32592)]
private def c2010g20 := absTableU 8 33274 c2010g20Quotes
private theorem c2010g20OK : p271.wheel.CapTable c2010g20 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33274 c2010g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
private def c2010g21Quotes : List (ℕ×ℕ) := [(11,32607),(8,32612),(42,32620),(23,32660),(105,32675),(3,32769),(37,32771),(15,32802),(141,32819),(34,32938),(61,32969),(119,33029),(0,33147)]
private def c2010g21 := absTableU 8 33624 c2010g21Quotes
private theorem c2010g21OK : p271.wheel.CapTable c2010g21 :=
  QuotientTable.certify_fast p271 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book271 33624 c2010g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered271 (by decide +kernel)
def box2010 := ((((c2010g0 ++ c2010g1) ++ (c2010g2 ++ (c2010g3 ++ c2010g4))) ++ ((c2010g5 ++ (c2010g6 ++ c2010g7)) ++ (c2010g8 ++ (c2010g9 ++ c2010g10)))) ++ (((c2010g11 ++ c2010g12) ++ (c2010g13 ++ (c2010g14 ++ c2010g15))) ++ ((c2010g16 ++ (c2010g17 ++ c2010g18)) ++ (c2010g19 ++ (c2010g20 ++ c2010g21)))))
theorem paid2010 : PrimeHeightJob row job step2010 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2010g0OK c2010g1OK) (PhysicalCap.append c2010g2OK (PhysicalCap.append c2010g3OK c2010g4OK))) (PhysicalCap.append (PhysicalCap.append c2010g5OK (PhysicalCap.append c2010g6OK c2010g7OK)) (PhysicalCap.append c2010g8OK (PhysicalCap.append c2010g9OK c2010g10OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2010g11OK c2010g12OK) (PhysicalCap.append c2010g13OK (PhysicalCap.append c2010g14OK c2010g15OK))) (PhysicalCap.append (PhysicalCap.append c2010g16OK (PhysicalCap.append c2010g17OK c2010g18OK)) (PhysicalCap.append c2010g19OK (PhysicalCap.append c2010g20OK c2010g21OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2010 rfl (by decide +kernel) (by decide +kernel)
def step2012 := priorityStep (127888313333333333333333501/149760000000000000000000000) (255971033333333333333333669/299520000000000000000000000) 1295920713565000000 237982000000 759775535000000
private def c2012g0Quotes : List (ℕ×ℕ) := [(100,27236),(87,27278),(4,27323),(87,27327),(21,27362),(65,27373),(6,27408),(31,27410),(52,27426),(4,27446),(43,27450),(27,27477),(17,27487),(9,27497),(71,27498),(0,27525)]
private def c2012g0 := absTableU 4 56028 c2012g0Quotes
private theorem c2012g0OK : p271.wheel.CapTable c2012g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56028 c2012g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g1Quotes : List (ℕ×ℕ) := [(33,27527),(52,27546),(15,27565),(16,27573),(10,27584),(18,27591),(20,27599),(11,27609),(12,27617),(40,27625),(1,27648),(10,27650),(10,27654),(38,27656),(8,27670),(0,27673)]
private def c2012g1 := absTableU 4 56670 c2012g1Quotes
private theorem c2012g1OK : p271.wheel.CapTable c2012g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56670 c2012g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g2Quotes : List (ℕ×ℕ) := [(22,27674),(31,27683),(23,27701),(3,27710),(10,27712),(21,27719),(43,27729),(20,27747),(13,27758),(16,27761),(3,27772),(8,27773),(25,27775),(9,27783),(0,27788),(0,27789)]
private def c2012g2 := absTableU 4 56981 c2012g2Quotes
private theorem c2012g2OK : p271.wheel.CapTable c2012g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56981 c2012g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g3Quotes : List (ℕ×ℕ) := [(78,27790),(10,27821),(0,27828),(1,27829),(13,27830),(0,27837),(19,27839),(20,27849),(6,27860),(36,27864),(1,27875),(40,27876),(3,27890),(7,27894),(23,27898),(0,27909)]
private def c2012g3 := absTableU 4 57244 c2012g3Quotes
private theorem c2012g3OK : p271.wheel.CapTable c2012g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 57244 c2012g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g4Quotes : List (ℕ×ℕ) := [(10,27915),(31,27924),(11,27938),(23,27946),(18,27953),(41,27961),(7,27971),(8,27975),(8,27980),(2,27985),(32,27988),(21,28007),(5,28019),(15,28021),(16,28028),(0,28039)]
private def c2012g4 := absTableU 4 57542 c2012g4Quotes
private theorem c2012g4OK : p271.wheel.CapTable c2012g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 57542 c2012g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g5Quotes : List (ℕ×ℕ) := [(19,28042),(2,28049),(17,28051),(3,28059),(18,28062),(23,28071),(16,28085),(3,28095),(6,28098),(26,28105),(14,28111),(1,28118),(26,28119),(11,28129),(9,28136),(0,28141)]
private def c2012g5 := absTableU 4 57818 c2012g5Quotes
private theorem c2012g5OK : p271.wheel.CapTable c2012g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 57818 c2012g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g6Quotes : List (ℕ×ℕ) := [(14,28145),(34,28150),(0,28165),(0,28167),(3,28168),(45,28170),(3,28186),(22,28189),(1,28198),(8,28199),(1,28202),(22,28204),(49,28207),(16,28230),(4,28235),(0,28237)]
private def c2012g6 := absTableU 4 58030 c2012g6Quotes
private theorem c2012g6OK : p271.wheel.CapTable c2012g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58030 c2012g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g7Quotes : List (ℕ×ℕ) := [(0,28243),(1,28244),(0,28247),(34,28248),(0,28260),(0,28261),(30,28262),(0,28284),(14,28285),(0,28296),(26,28297),(5,28303),(0,28307),(30,28308),(3,28319),(0,28320)]
private def c2012g7 := absTableU 4 58281 c2012g7Quotes
private theorem c2012g7OK : p271.wheel.CapTable c2012g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58281 c2012g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g8Quotes : List (ℕ×ℕ) := [(23,28328),(14,28343),(10,28354),(4,28358),(15,28362),(17,28366),(1,28377),(0,28378),(12,28379),(1,28386),(11,28387),(5,28393),(14,28395),(0,28404),(5,28405),(0,28409)]
private def c2012g8 := absTableU 4 58453 c2012g8Quotes
private theorem c2012g8OK : p271.wheel.CapTable c2012g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58453 c2012g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g9Quotes : List (ℕ×ℕ) := [(11,28419),(6,28426),(10,28428),(4,28435),(0,28437),(29,28438),(14,28450),(2,28453),(10,28456),(2,28459),(5,28461),(26,28467),(6,28478),(7,28483),(0,28485),(0,28487)]
private def c2012g9 := absTableU 4 58624 c2012g9Quotes
private theorem c2012g9OK : p271.wheel.CapTable c2012g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58624 c2012g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g10Quotes : List (ℕ×ℕ) := [(12,28490),(12,28492),(7,28499),(6,28503),(17,28506),(8,28509),(0,28516),(4,28518),(11,28520),(9,28527),(18,28531),(0,28539),(16,28540),(2,28547),(25,28548),(0,28556)]
private def c2012g10 := absTableU 4 58781 c2012g10Quotes
private theorem c2012g10OK : p271.wheel.CapTable c2012g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58781 c2012g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g11Quotes : List (ℕ×ℕ) := [(0,28558),(19,28559),(11,28569),(23,28573),(0,28583),(0,28584),(7,28585),(15,28591),(5,28597),(2,28600),(12,28602),(13,28607),(10,28610),(6,28615),(4,28617),(0,28619)]
private def c2012g11 := absTableU 4 58945 c2012g11Quotes
private theorem c2012g11OK : p271.wheel.CapTable c2012g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58945 c2012g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g12Quotes : List (ℕ×ℕ) := [(3,28623),(3,28625),(0,28627),(15,28628),(18,28635),(3,28640),(38,28643),(13,28652),(3,28664),(2,28667),(10,28668),(0,28676),(1,28677),(21,28678),(8,28691),(0,28692)]
private def c2012g12 := absTableU 4 59095 c2012g12Quotes
private theorem c2012g12OK : p271.wheel.CapTable c2012g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 59095 c2012g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g13Quotes : List (ℕ×ℕ) := [(23,28699),(1,28713),(2,28714),(1,28715),(0,28717),(9,28718),(3,28722),(3,28723),(10,28726),(47,28730),(5,28742),(0,28747),(2,28748),(4,28750),(66,28754),(0,28780)]
private def c2012g13 := absTableU 4 59258 c2012g13Quotes
private theorem c2012g13OK : p271.wheel.CapTable c2012g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 59258 c2012g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g14Quotes : List (ℕ×ℕ) := [(0,28783),(14,28784),(0,28790),(20,28791),(26,28802),(6,28814),(3,28819),(5,28821),(23,28823),(20,28837),(3,28840),(30,28844),(1,28854),(2,28856),(43,28857),(0,28870)]
private def c2012g14 := absTableU 4 59453 c2012g14Quotes
private theorem c2012g14OK : p271.wheel.CapTable c2012g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 59453 c2012g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g15Quotes : List (ℕ×ℕ) := [(1,28878),(10,28880),(0,28887),(43,28888),(11,28902),(15,28909),(29,28916),(12,28935),(9,28940),(37,28944),(15,28959),(0,28969),(10,28970),(6,28977),(0,28981),(0,28982)]
private def c2012g15 := absTableU 4 59680 c2012g15Quotes
private theorem c2012g15OK : p271.wheel.CapTable c2012g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 59680 c2012g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g16Quotes : List (ℕ×ℕ) := [(0,28989),(19,28990),(1,29000),(1,29002),(15,29004),(18,29008),(0,29015),(100,29016),(8,29058),(10,29062),(3,29068),(29,29070),(2,29082),(27,29084),(8,29094),(0,29101)]
private def c2012g16 := absTableU 4 59910 c2012g16Quotes
private theorem c2012g16OK : p271.wheel.CapTable c2012g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 59910 c2012g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g17Quotes : List (ℕ×ℕ) := [(21,29121),(4,29131),(2,29133),(0,29135),(12,29137),(17,29142),(18,29153),(17,29156),(14,29164),(56,29171),(2,29198),(5,29200),(10,29203),(17,29212),(3,29222),(0,29225)]
private def c2012g17 := absTableU 4 60216 c2012g17Quotes
private theorem c2012g17OK : p271.wheel.CapTable c2012g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 60216 c2012g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g18Quotes : List (ℕ×ℕ) := [(38,29231),(3,29254),(7,29255),(30,29258),(39,29275),(32,29292),(10,29305),(25,29309),(4,29320),(12,29324),(21,29331),(11,29343),(13,29349),(1,29351),(8,29353),(0,29356)]
private def c2012g18 := absTableU 4 60448 c2012g18Quotes
private theorem c2012g18OK : p271.wheel.CapTable c2012g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 60448 c2012g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g19Quotes : List (ℕ×ℕ) := [(27,29371),(16,29388),(7,29394),(43,29400),(54,29415),(13,29438),(1,29447),(18,29448),(23,29459),(33,29465),(19,29480),(6,29488),(6,29494),(10,29498),(90,29505),(0,29540)]
private def c2012g19 := absTableU 4 60753 c2012g19Quotes
private theorem c2012g19OK : p271.wheel.CapTable c2012g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 60753 c2012g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g20Quotes : List (ℕ×ℕ) := [(16,29550),(18,29557),(38,29567),(7,29583),(2,29586),(22,29587),(94,29600),(34,29639),(36,29653),(14,29668),(8,29678),(41,29684),(22,29704),(12,29714),(27,29720),(0,29732)]
private def c2012g20 := absTableU 4 61152 c2012g20Quotes
private theorem c2012g20OK : p271.wheel.CapTable c2012g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 61152 c2012g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g21Quotes : List (ℕ×ℕ) := [(38,29769),(34,29790),(6,29803),(64,29811),(28,29838),(35,29853),(21,29862),(31,29878),(0,29892),(20,29893),(101,29902),(49,29949),(9,29972),(68,29980),(26,30012),(0,30021)]
private def c2012g21 := absTableU 4 61646 c2012g21Quotes
private theorem c2012g21OK : p271.wheel.CapTable c2012g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 61646 c2012g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g22Quotes : List (ℕ×ℕ) := [(72,30023),(77,30063),(36,30098),(89,30114),(26,30148),(33,30157),(6,30178),(139,30183),(23,30248),(68,30257),(51,30283),(146,30305),(114,30369),(26,30413),(83,30429),(0,30463)]
private def c2012g22 := absTableU 4 62192 c2012g22Quotes
private theorem c2012g22OK : p271.wheel.CapTable c2012g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 62192 c2012g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2012g23Quotes : List (ℕ×ℕ) := [(164,30594),(0,30665)]
private def c2012g23 := absTableU 4 63469 c2012g23Quotes
private theorem c2012g23OK : p271.wheel.CapTable c2012g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 63469 c2012g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2012 := ((((c2012g0 ++ (c2012g1 ++ c2012g2)) ++ (c2012g3 ++ (c2012g4 ++ c2012g5))) ++ ((c2012g6 ++ (c2012g7 ++ c2012g8)) ++ (c2012g9 ++ (c2012g10 ++ c2012g11)))) ++ (((c2012g12 ++ (c2012g13 ++ c2012g14)) ++ (c2012g15 ++ (c2012g16 ++ c2012g17))) ++ ((c2012g18 ++ (c2012g19 ++ c2012g20)) ++ (c2012g21 ++ (c2012g22 ++ c2012g23)))))
theorem paid2012 : PrimeHeightJob row job step2012 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2012g0OK (PhysicalCap.append c2012g1OK c2012g2OK)) (PhysicalCap.append c2012g3OK (PhysicalCap.append c2012g4OK c2012g5OK))) (PhysicalCap.append (PhysicalCap.append c2012g6OK (PhysicalCap.append c2012g7OK c2012g8OK)) (PhysicalCap.append c2012g9OK (PhysicalCap.append c2012g10OK c2012g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2012g12OK (PhysicalCap.append c2012g13OK c2012g14OK)) (PhysicalCap.append c2012g15OK (PhysicalCap.append c2012g16OK c2012g17OK))) (PhysicalCap.append (PhysicalCap.append c2012g18OK (PhysicalCap.append c2012g19OK c2012g20OK)) (PhysicalCap.append c2012g21OK (PhysicalCap.append c2012g22OK c2012g23OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2012 rfl (by decide +kernel) (by decide +kernel)
def step2014 := priorityStep (255971033333333333333333669/299520000000000000000000000) (1778926666666666666666669/2080000000000000000000000) 1293340511507000000 237440000000 759198715000000
private def c2014g0Quotes : List (ℕ×ℕ) := [(90,25445),(99,25484),(74,25528),(20,25564),(61,25577),(33,25607),(28,25624),(14,25638),(70,25646),(30,25671),(2,25685),(72,25687),(17,25713),(8,25722),(25,25728),(0,25735)]
private def c2014g0 := absTableU 4 52088 c2014g0Quotes
private theorem c2014g0OK : p271.wheel.CapTable c2014g0 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52088 c2014g0Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g1Quotes : List (ℕ×ℕ) := [(6,25765),(52,25769),(16,25793),(17,25798),(10,25805),(10,25813),(66,25818),(18,25851),(1,25862),(28,25863),(22,25875),(21,25884),(45,25891),(26,25910),(12,25921),(0,25926)]
private def c2014g1 := absTableU 4 52801 c2014g1Quotes
private theorem c2014g1OK : p271.wheel.CapTable c2014g1 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 52801 c2014g1Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g2Quotes : List (ℕ×ℕ) := [(2,25932),(6,25933),(54,25938),(6,25969),(44,25972),(21,25991),(7,26001),(4,26004),(0,26006),(5,26008),(1,26014),(21,26016),(42,26025),(3,26043),(14,26045),(0,26053)]
private def c2014g2 := absTableU 4 53175 c2014g2Quotes
private theorem c2014g2OK : p271.wheel.CapTable c2014g2 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53175 c2014g2Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g3Quotes : List (ℕ×ℕ) := [(9,26069),(17,26071),(5,26080),(26,26083),(4,26094),(3,26096),(5,26097),(38,26102),(6,26121),(19,26124),(17,26135),(11,26144),(3,26147),(4,26148),(6,26152),(0,26156)]
private def c2014g3 := absTableU 4 53450 c2014g3Quotes
private theorem c2014g3OK : p271.wheel.CapTable c2014g3 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53450 c2014g3Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g4Quotes : List (ℕ×ℕ) := [(11,26161),(37,26167),(41,26180),(4,26197),(1,26199),(5,26201),(2,26203),(4,26205),(42,26209),(10,26230),(15,26235),(27,26241),(15,26250),(0,26254),(18,26255),(0,26263)]
private def c2014g4 := absTableU 4 53647 c2014g4Quotes
private theorem c2014g4OK : p271.wheel.CapTable c2014g4 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53647 c2014g4Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g5Quotes : List (ℕ×ℕ) := [(2,26271),(2,26272),(1,26274),(11,26277),(3,26283),(10,26284),(2,26290),(26,26291),(17,26304),(9,26318),(3,26320),(3,26321),(19,26324),(23,26333),(21,26347),(0,26356)]
private def c2014g5 := absTableU 4 53912 c2014g5Quotes
private theorem c2014g5OK : p271.wheel.CapTable c2014g5 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 53912 c2014g5Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g6Quotes : List (ℕ×ℕ) := [(8,26357),(16,26362),(6,26368),(1,26373),(15,26376),(5,26382),(11,26384),(8,26390),(2,26395),(53,26397),(3,26415),(5,26417),(9,26421),(15,26424),(7,26430),(0,26436)]
private def c2014g6 := absTableU 4 54081 c2014g6Quotes
private theorem c2014g6OK : p271.wheel.CapTable c2014g6 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54081 c2014g6Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g7Quotes : List (ℕ×ℕ) := [(5,26437),(26,26440),(10,26449),(21,26453),(7,26460),(26,26466),(9,26476),(10,26481),(1,26485),(0,26489),(4,26492),(6,26496),(9,26499),(19,26502),(1,26514),(0,26516)]
private def c2014g7 := absTableU 4 54261 c2014g7Quotes
private theorem c2014g7OK : p271.wheel.CapTable c2014g7 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54261 c2014g7Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g8Quotes : List (ℕ×ℕ) := [(1,26524),(2,26525),(3,26527),(1,26530),(44,26531),(4,26545),(18,26546),(3,26554),(0,26555),(13,26556),(8,26560),(13,26564),(17,26573),(0,26580),(21,26581),(0,26593)]
private def c2014g8 := absTableU 4 54442 c2014g8Quotes
private theorem c2014g8OK : p271.wheel.CapTable c2014g8 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54442 c2014g8Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g9Quotes : List (ℕ×ℕ) := [(2,26595),(9,26598),(2,26601),(1,26603),(7,26605),(3,26611),(10,26612),(18,26615),(0,26621),(14,26622),(5,26629),(0,26630),(11,26631),(48,26636),(10,26656),(0,26665)]
private def c2014g9 := absTableU 4 54615 c2014g9Quotes
private theorem c2014g9OK : p271.wheel.CapTable c2014g9 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54615 c2014g9Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g10Quotes : List (ℕ×ℕ) := [(4,26671),(3,26674),(2,26676),(6,26678),(7,26683),(1,26690),(16,26692),(4,26696),(22,26698),(12,26709),(0,26712),(14,26714),(0,26719),(23,26720),(4,26730),(0,26734)]
private def c2014g10 := absTableU 4 54777 c2014g10Quotes
private theorem c2014g10OK : p271.wheel.CapTable c2014g10 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54777 c2014g10Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g11Quotes : List (ℕ×ℕ) := [(5,26742),(5,26743),(22,26749),(3,26756),(10,26760),(2,26765),(6,26767),(4,26769),(9,26770),(8,26773),(1,26779),(9,26780),(16,26784),(9,26791),(7,26795),(0,26801)]
private def c2014g11 := absTableU 4 54922 c2014g11Quotes
private theorem c2014g11OK : p271.wheel.CapTable c2014g11 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 54922 c2014g11Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g12Quotes : List (ℕ×ℕ) := [(23,26803),(2,26809),(9,26810),(2,26817),(27,26819),(12,26829),(0,26833),(12,26834),(14,26842),(7,26849),(18,26856),(2,26861),(0,26862),(0,26863),(3,26864),(0,26866)]
private def c2014g12 := absTableU 4 55060 c2014g12Quotes
private theorem c2014g12OK : p271.wheel.CapTable c2014g12 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 55060 c2014g12Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g13Quotes : List (ℕ×ℕ) := [(14,26869),(2,26876),(0,26877),(9,26878),(5,26884),(30,26888),(10,26898),(23,26902),(3,26914),(23,26916),(2,26923),(0,26924),(4,26926),(7,26930),(5,26934),(0,26939)]
private def c2014g13 := absTableU 4 55219 c2014g13Quotes
private theorem c2014g13OK : p271.wheel.CapTable c2014g13 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 55219 c2014g13Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g14Quotes : List (ℕ×ℕ) := [(8,26947),(17,26950),(20,26961),(10,26968),(6,26972),(2,26976),(1,26979),(3,26982),(33,26985),(2,26992),(14,26994),(23,26999),(6,27011),(6,27013),(2,27017),(0,27019)]
private def c2014g14 := absTableU 4 55381 c2014g14Quotes
private theorem c2014g14OK : p271.wheel.CapTable c2014g14 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 55381 c2014g14Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g15Quotes : List (ℕ×ℕ) := [(5,27025),(2,27029),(14,27030),(13,27038),(18,27046),(17,27055),(8,27064),(23,27068),(2,27079),(2,27081),(29,27083),(3,27093),(0,27096),(1,27098),(28,27100),(0,27114)]
private def c2014g15 := absTableU 4 55560 c2014g15Quotes
private theorem c2014g15OK : p271.wheel.CapTable c2014g15 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 55560 c2014g15Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g16Quotes : List (ℕ×ℕ) := [(3,27131),(2,27133),(14,27135),(20,27138),(0,27148),(32,27149),(2,27159),(26,27161),(3,27176),(11,27179),(11,27185),(4,27191),(7,27195),(36,27196),(32,27209),(0,27222)]
private def c2014g16 := absTableU 4 55787 c2014g16Quotes
private theorem c2014g16OK : p271.wheel.CapTable c2014g16 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 55787 c2014g16Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g17Quotes : List (ℕ×ℕ) := [(10,27225),(15,27230),(1,27237),(1,27239),(46,27241),(16,27260),(35,27267),(6,27283),(3,27288),(7,27290),(29,27297),(5,27307),(12,27312),(15,27320),(6,27327),(0,27331)]
private def c2014g17 := absTableU 4 56007 c2014g17Quotes
private theorem c2014g17OK : p271.wheel.CapTable c2014g17 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56007 c2014g17Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g18Quotes : List (ℕ×ℕ) := [(11,27337),(12,27342),(19,27350),(11,27352),(17,27360),(40,27369),(8,27388),(19,27394),(13,27404),(5,27413),(54,27417),(14,27437),(32,27444),(20,27467),(14,27477),(0,27479)]
private def c2014g18 := absTableU 4 56250 c2014g18Quotes
private theorem c2014g18OK : p271.wheel.CapTable c2014g18 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56250 c2014g18Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g19Quotes : List (ℕ×ℕ) := [(6,27489),(6,27492),(10,27496),(2,27498),(32,27502),(9,27510),(25,27516),(40,27525),(16,27549),(62,27555),(1,27582),(4,27584),(2,27587),(0,27588),(20,27589),(0,27599)]
private def c2014g19 := absTableU 4 56570 c2014g19Quotes
private theorem c2014g19OK : p271.wheel.CapTable c2014g19 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56570 c2014g19Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g20Quotes : List (ℕ×ℕ) := [(8,27605),(18,27611),(21,27624),(38,27635),(73,27655),(13,27680),(4,27687),(14,27691),(5,27698),(8,27701),(77,27703),(1,27739),(36,27741),(17,27758),(39,27763),(0,27780)]
private def c2014g20 := absTableU 4 56833 c2014g20Quotes
private theorem c2014g20OK : p271.wheel.CapTable c2014g20 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 56833 c2014g20Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g21Quotes : List (ℕ×ℕ) := [(32,27781),(49,27798),(7,27816),(15,27819),(113,27829),(8,27878),(8,27882),(16,27884),(62,27894),(58,27918),(74,27950),(26,27970),(10,27985),(13,27993),(32,27998),(0,28019)]
private def c2014g21 := absTableU 4 57228 c2014g21Quotes
private theorem c2014g21OK : p271.wheel.CapTable c2014g21 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 57228 c2014g21Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g22Quotes : List (ℕ×ℕ) := [(11,28051),(68,28057),(38,28094),(47,28111),(14,28132),(35,28139),(134,28156),(66,28207),(22,28235),(43,28248),(44,28266),(152,28299),(18,28368),(79,28380),(76,28422),(0,28452)]
private def c2014g22 := absTableU 4 57841 c2014g22Quotes
private theorem c2014g22OK : p271.wheel.CapTable c2014g22 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 57841 c2014g22Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
private def c2014g23Quotes : List (ℕ×ℕ) := [(79,28520),(204,28555),(0,28642)]
private def c2014g23 := absTableU 4 58855 c2014g23Quotes
private theorem c2014g23OK : p271.wheel.CapTable c2014g23 :=
  QuotientTable.certify_fast p271 4 QuotientTable.ShortU4.book19 QuotientTable.ShortU4.book271 58855 c2014g23Quotes QuotientTable.ShortU4.registered19 QuotientTable.ShortU4.registered271 (by decide +kernel)
def box2014 := ((((c2014g0 ++ (c2014g1 ++ c2014g2)) ++ (c2014g3 ++ (c2014g4 ++ c2014g5))) ++ ((c2014g6 ++ (c2014g7 ++ c2014g8)) ++ (c2014g9 ++ (c2014g10 ++ c2014g11)))) ++ (((c2014g12 ++ (c2014g13 ++ c2014g14)) ++ (c2014g15 ++ (c2014g16 ++ c2014g17))) ++ ((c2014g18 ++ (c2014g19 ++ c2014g20)) ++ (c2014g21 ++ (c2014g22 ++ c2014g23)))))
theorem paid2014 : PrimeHeightJob row job step2014 :=
  RowWheel.cap_paid (domain:=p271.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2014g0OK (PhysicalCap.append c2014g1OK c2014g2OK)) (PhysicalCap.append c2014g3OK (PhysicalCap.append c2014g4OK c2014g5OK))) (PhysicalCap.append (PhysicalCap.append c2014g6OK (PhysicalCap.append c2014g7OK c2014g8OK)) (PhysicalCap.append c2014g9OK (PhysicalCap.append c2014g10OK c2014g11OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2014g12OK (PhysicalCap.append c2014g13OK c2014g14OK)) (PhysicalCap.append c2014g15OK (PhysicalCap.append c2014g16OK c2014g17OK))) (PhysicalCap.append (PhysicalCap.append c2014g18OK (PhysicalCap.append c2014g19OK c2014g20OK)) (PhysicalCap.append c2014g21OK (PhysicalCap.append c2014g22OK c2014g23OK))))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) job step2014 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2014
end ClosedCusp.SmallWheel216
