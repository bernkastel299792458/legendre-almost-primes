import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2128 := priorityStep (33381526666666666666666711/37440000000000000000000000) (17816441333333333333333357/19968000000000000000000000) 1075938648834000000 206215000000 727707654000000
private def c2128g0Quotes : List (ℕ×ℕ) := [(2,564),(4,565),(2,566),(2,567),(2,568),(4,569),(2,570),(0,571),(4,572),(0,573),(1,574),(18,575),(1,576),(2,577),(2,578),(0,580)]
private def c2128g0 := absTableU 2 1697 c2128g0Quotes
private theorem c2128g0OK : p67.wheel.CapTable c2128g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1697 c2128g0Quotes (by decide +kernel)
private def c2128g1Quotes : List (ℕ×ℕ) := [(2,581),(2,582),(3,583),(2,584),(5,586),(5,587),(0,588),(1,589),(0,590),(11,591),(1,592),(5,593),(0,594),(4,595),(5,596),(0,599)]
private def c2128g1 := absTableU 2 1760 c2128g1Quotes
private theorem c2128g1OK : p67.wheel.CapTable c2128g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1760 c2128g1Quotes (by decide +kernel)
private def c2128g2Quotes : List (ℕ×ℕ) := [(1,601),(2,602),(3,603),(2,605),(2,606),(6,607),(1,608),(2,609),(1,610),(7,611),(8,612),(1,615),(10,616),(0,618)]
private def c2128g2 := absTableU 2 1828 c2128g2Quotes
private theorem c2128g2OK : p67.wheel.CapTable c2128g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1828 c2128g2Quotes (by decide +kernel)
def box2128 := (c2128g0 ++ (c2128g1 ++ c2128g2))
theorem paid2128 : PrimeHeightJob row job step2128 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2128g0OK (PhysicalCap.append c2128g1OK c2128g2OK)) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2128 rfl (by decide +kernel) (by decide +kernel)
def step2130 := priorityStep (17816441333333333333333357/19968000000000000000000000) (10286193333333333333333347/11520000000000000000000000) 1070348268023000000 205765000000 727178481000000
private def c2130g0Quotes : List (ℕ×ℕ) := [(1,527),(3,528),(2,529),(1,530),(0,531),(1,532),(8,533),(2,534),(0,535),(1,536),(3,537),(5,538),(1,539),(6,540),(2,541),(0,542)]
private def c2130g0 := absTableU 2 1579 c2130g0Quotes
private theorem c2130g0OK : p67.wheel.CapTable c2130g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1579 c2130g0Quotes (by decide +kernel)
private def c2130g1Quotes : List (ℕ×ℕ) := [(2,543),(0,544),(1,545),(3,546),(10,548),(3,549),(1,550),(3,551),(4,552),(1,554),(0,555),(5,557),(3,559),(1,560),(1,561),(0,562)]
private def c2130g1 := absTableU 2 1635 c2130g1Quotes
private theorem c2130g1OK : p67.wheel.CapTable c2130g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1635 c2130g1Quotes (by decide +kernel)
private def c2130g2Quotes : List (ℕ×ℕ) := [(1,563),(2,564),(4,565),(2,566),(2,567),(2,568),(4,569),(2,570),(0,571),(2,572),(2,573),(19,574),(3,576),(0,578)]
private def c2130g2 := absTableU 2 1695 c2130g2Quotes
private theorem c2130g2OK : p67.wheel.CapTable c2130g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1695 c2130g2Quotes (by decide +kernel)
def box2130 := (c2130g0 ++ (c2130g1 ++ c2130g2))
theorem paid2130 : PrimeHeightJob row job step2130 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2130g0OK (PhysicalCap.append c2130g1OK c2130g2OK)) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2130 rfl (by decide +kernel) (by decide +kernel)
def step2132 := priorityStep (10286193333333333333333347/11520000000000000000000000) (267635433333333333333333689/299520000000000000000000000) 1060827767171000000 205317000000 726650077000000
private def c2132g0Quotes : List (ℕ×ℕ) := [(12,491),(8,495),(1,498),(2,499),(0,500),(3,502),(3,503),(5,504),(3,505),(4,506),(2,507),(0,508),(4,509),(8,510),(5,512),(0,514)]
private def c2132g0 := absTableU 2 1473 c2132g0Quotes
private theorem c2132g0OK : p67.wheel.CapTable c2132g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1473 c2132g0Quotes (by decide +kernel)
private def c2132g1Quotes : List (ℕ×ℕ) := [(3,515),(2,517),(6,518),(2,520),(1,522),(5,523),(1,525),(0,526),(1,527),(3,528),(2,529),(2,530),(1,532),(8,533),(2,534),(0,535)]
private def c2132g1 := absTableU 2 1551 c2132g1Quotes
private theorem c2132g1OK : p67.wheel.CapTable c2132g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1551 c2132g1Quotes (by decide +kernel)
private def c2132g2Quotes : List (ℕ×ℕ) := [(9,537),(10,539),(0,542)]
private def c2132g2 := absTableU 2 1608 c2132g2Quotes
private theorem c2132g2OK : p67.wheel.CapTable c2132g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1608 c2132g2Quotes (by decide +kernel)
def box2132 := (c2132g0 ++ (c2132g1 ++ c2132g2))
theorem paid2132 : PrimeHeightJob row job step2132 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2132g0OK (PhysicalCap.append c2132g1OK c2132g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2132 rfl (by decide +kernel) (by decide +kernel)
def step2134 := priorityStep (267635433333333333333333689/299520000000000000000000000) (22319153333333333333333363/24960000000000000000000000) 1055157994862000000 204870000000 726122440000000
private def c2134g0Quotes : List (ℕ×ℕ) := [(2,459),(6,460),(4,461),(1,463),(5,464),(4,465),(0,466),(2,467),(5,468),(2,469),(1,470),(2,471),(3,472),(1,473),(2,474),(0,475)]
private def c2134g0 := absTableU 2 1358 c2134g0Quotes
private theorem c2134g0OK : p67.wheel.CapTable c2134g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1358 c2134g0Quotes (by decide +kernel)
private def c2134g1Quotes : List (ℕ×ℕ) := [(4,476),(0,477),(2,478),(11,479),(1,480),(8,481),(6,484),(5,485),(2,486),(1,487),(8,488),(2,491),(3,493),(12,494),(1,497),(0,498)]
private def c2134g1 := absTableU 2 1414 c2134g1Quotes
private theorem c2134g1OK : p67.wheel.CapTable c2134g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1414 c2134g1Quotes (by decide +kernel)
private def c2134g2Quotes : List (ℕ×ℕ) := [(11,499),(3,504),(0,505)]
private def c2134g2 := absTableU 2 1497 c2134g2Quotes
private theorem c2134g2OK : p67.wheel.CapTable c2134g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1497 c2134g2Quotes (by decide +kernel)
def box2134 := (c2134g0 ++ (c2134g1 ++ c2134g2))
theorem paid2134 : PrimeHeightJob row job step2134 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2134g0OK (PhysicalCap.append c2134g1OK c2134g2OK)) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2134 rfl (by decide +kernel) (by decide +kernel)
def step2136 := priorityStep (22319153333333333333333363/24960000000000000000000000) (268024246666666666666667023/299520000000000000000000000) 1052064535518000000 204424000000 725595569000000
private def c2136g0Quotes : List (ℕ×ℕ) := [(7,431),(1,432),(2,433),(2,434),(6,435),(1,436),(1,437),(1,438),(1,439),(2,440),(4,441),(1,442),(1,443),(3,444),(2,445),(0,446)]
private def c2136g0 := absTableU 2 1268 c2136g0Quotes
private theorem c2136g0OK : p67.wheel.CapTable c2136g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1268 c2136g0Quotes (by decide +kernel)
private def c2136g1Quotes : List (ℕ×ℕ) := [(2,447),(6,448),(4,449),(6,450),(0,453),(1,454),(1,455),(5,456),(2,457),(1,458),(2,459),(6,460),(1,461),(2,462),(12,463),(0,466)]
private def c2136g1 := absTableU 2 1320 c2136g1Quotes
private theorem c2136g1OK : p67.wheel.CapTable c2136g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1320 c2136g1Quotes (by decide +kernel)
private def c2136g2Quotes : List (ℕ×ℕ) := [(0,467),(14,468),(2,472),(0,473)]
private def c2136g2 := absTableU 2 1387 c2136g2Quotes
private theorem c2136g2OK : p67.wheel.CapTable c2136g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1387 c2136g2Quotes (by decide +kernel)
def box2136 := (c2136g0 ++ (c2136g1 ++ c2136g2))
theorem paid2136 : PrimeHeightJob row job step2136 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2136g0OK (PhysicalCap.append c2136g1OK c2136g2OK)) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2136 rfl (by decide +kernel) (by decide +kernel)
def step2138 := priorityStep (268024246666666666666667023/299520000000000000000000000) (26821865333333333333333369/29952000000000000000000000) 1043213564207000000 203979000000 725069461000000
private def c2138g0Quotes : List (ℕ×ℕ) := [(2,402),(4,403),(7,405),(1,406),(1,407),(9,408),(4,409),(1,411),(5,412),(4,415),(4,417),(2,418),(0,420),(2,422),(0,423),(0,424)]
private def c2138g0 := absTableU 2 1185 c2138g0Quotes
private theorem c2138g0OK : p67.wheel.CapTable c2138g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1185 c2138g0Quotes (by decide +kernel)
private def c2138g1Quotes : List (ℕ×ℕ) := [(2,425),(4,426),(6,427),(0,428),(1,429),(1,430),(7,431),(1,432),(2,433),(9,434),(0,436),(9,437),(3,441),(0,442)]
private def c2138g1 := absTableU 2 1248 c2138g1Quotes
private theorem c2138g1OK : p67.wheel.CapTable c2138g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1248 c2138g1Quotes (by decide +kernel)
def box2138 := (c2138g0 ++ c2138g1)
theorem paid2138 : PrimeHeightJob row job step2138 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2138g0OK c2138g1OK) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2138 rfl (by decide +kernel) (by decide +kernel)
def step2140 := priorityStep (26821865333333333333333369/29952000000000000000000000) (29823673333333333333333373/33280000000000000000000000) 1038301040163000000 203536000000 724544117000000
private def c2140g0Quotes : List (ℕ×ℕ) := [(3,376),(8,378),(4,379),(5,381),(3,382),(2,383),(8,384),(1,386),(17,387),(2,391),(9,392),(2,397),(4,398),(8,399),(2,402),(0,403)]
private def c2140g0 := absTableU 2 1095 c2140g0Quotes
private theorem c2140g0OK : p67.wheel.CapTable c2140g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1095 c2140g0Quotes (by decide +kernel)
private def c2140g1Quotes : List (ℕ×ℕ) := [(1,406),(1,407),(8,408),(0,409)]
private def c2140g1 := absTableU 2 1201 c2140g1Quotes
private theorem c2140g1OK : p67.wheel.CapTable c2140g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1201 c2140g1Quotes (by decide +kernel)
def box2140 := (c2140g0 ++ c2140g1)
theorem paid2140 : PrimeHeightJob row job step2140 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2140g0OK c2140g1OK) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2140 rfl (by decide +kernel) (by decide +kernel)
def step2142 := priorityStep (29823673333333333333333373/33280000000000000000000000) (16787966666666666666666689/18720000000000000000000000) 1038407959340000000 203094000000 724019532000000
private def c2142g0Quotes : List (ℕ×ℕ) := [(0,354),(9,355),(1,356),(1,357),(3,358),(1,359),(6,360),(4,361),(0,362),(6,363),(6,364),(0,366),(1,367),(5,368),(6,369),(0,371)]
private def c2142g0 := absTableU 2 1017 c2142g0Quotes
private theorem c2142g0OK : p67.wheel.CapTable c2142g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1017 c2142g0Quotes (by decide +kernel)
private def c2142g1Quotes : List (ℕ×ℕ) := [(1,372),(2,373),(3,374),(1,375),(1,376),(1,377),(8,378),(0,379),(3,380),(5,381),(3,382),(1,383),(2,384),(0,385)]
private def c2142g1 := absTableU 2 1084 c2142g1Quotes
private theorem c2142g1OK : p67.wheel.CapTable c2142g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1084 c2142g1Quotes (by decide +kernel)
def box2142 := (c2142g0 ++ c2142g1)
theorem paid2142 : PrimeHeightJob row job step2142 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2142g0OK c2142g1OK) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2142 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2142
end ClosedCusp.SmallWheel217
