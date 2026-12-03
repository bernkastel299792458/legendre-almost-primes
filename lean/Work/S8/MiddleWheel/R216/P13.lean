import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2128 := priorityStep (33381526666666666666666711/37440000000000000000000000) (17816441333333333333333357/19968000000000000000000000) 1075701248062000000 209092000000 727707654000000
private def c2128g0Quotes : List (ℕ×ℕ) := [(14,546),(3,549),(10,550),(1,554),(3,555),(2,558),(3,559),(3,560),(6,562),(1,563),(2,564),(7,565),(5,567),(4,569),(2,570),(0,571)]
private def c2128g0 := absTableU 2 1641 c2128g0Quotes
private theorem c2128g0OK : p67.wheel.CapTable c2128g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1641 c2128g0Quotes (by decide +kernel)
private def c2128g1Quotes : List (ℕ×ℕ) := [(0,573),(20,574),(1,576),(3,577),(13,579),(0,584),(11,585),(4,588),(0,590),(11,591),(13,592),(0,596),(3,597),(0,599)]
private def c2128g1 := absTableU 2 1728 c2128g1Quotes
private theorem c2128g1OK : p67.wheel.CapTable c2128g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1728 c2128g1Quotes (by decide +kernel)
def box2128 := (c2128g0 ++ c2128g1)
theorem paid2128 : PrimeHeightJob row job step2128 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2128g0OK c2128g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2128 rfl (by decide +kernel) (by decide +kernel)
def step2130 := priorityStep (17816441333333333333333357/19968000000000000000000000) (10286193333333333333333347/11520000000000000000000000) 1068240200844000000 208636000000 727178481000000
private def c2130g0Quotes : List (ℕ×ℕ) := [(14,510),(2,514),(6,515),(6,518),(2,520),(7,522),(1,525),(2,526),(3,528),(2,529),(2,530),(1,532),(8,533),(5,534),(3,537),(0,538)]
private def c2130g0 := absTableU 2 1533 c2130g0Quotes
private theorem c2130g0OK : p67.wheel.CapTable c2130g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1533 c2130g0Quotes (by decide +kernel)
private def c2130g1Quotes : List (ℕ×ℕ) := [(8,539),(2,541),(4,542),(2,543),(2,544),(3,546),(14,548),(1,550),(3,551),(6,552),(6,555),(3,559),(6,560),(0,563)]
private def c2130g1 := absTableU 2 1618 c2130g1Quotes
private theorem c2130g1OK : p67.wheel.CapTable c2130g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1618 c2130g1Quotes (by decide +kernel)
def box2130 := (c2130g0 ++ c2130g1)
theorem paid2130 : PrimeHeightJob row job step2130 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2130g0OK c2130g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2130 rfl (by decide +kernel) (by decide +kernel)
def step2132 := priorityStep (10286193333333333333333347/11520000000000000000000000) (267635433333333333333333689/299520000000000000000000000) 1059161876011000000 208182000000 726650077000000
private def c2132g0Quotes : List (ℕ×ℕ) := [(4,476),(0,477),(2,478),(11,479),(1,480),(2,481),(0,482),(4,483),(6,484),(5,485),(2,486),(1,487),(2,488),(2,489),(2,490),(0,491)]
private def c2132g0 := absTableU 2 1414 c2132g0Quotes
private theorem c2132g0OK : p67.wheel.CapTable c2132g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1414 c2132g0Quotes (by decide +kernel)
private def c2132g1Quotes : List (ℕ×ℕ) := [(1,492),(3,493),(5,494),(4,495),(1,496),(1,497),(1,498),(2,499),(0,500),(3,502),(3,503),(5,504),(3,505),(4,506),(3,507),(0,509)]
private def c2132g1 := absTableU 2 1474 c2132g1Quotes
private theorem c2132g1OK : p67.wheel.CapTable c2132g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1474 c2132g1Quotes (by decide +kernel)
private def c2132g2Quotes : List (ℕ×ℕ) := [(2,510),(5,511),(0,512),(3,513),(3,514),(2,515),(3,516),(2,518),(3,519),(4,520),(1,523),(0,524)]
private def c2132g2 := absTableU 2 1533 c2132g2Quotes
private theorem c2132g2OK : p67.wheel.CapTable c2132g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1533 c2132g2Quotes (by decide +kernel)
def box2132 := (c2132g0 ++ (c2132g1 ++ c2132g2))
theorem paid2132 : PrimeHeightJob row job step2132 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2132g0OK (PhysicalCap.append c2132g1OK c2132g2OK)) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2132 rfl (by decide +kernel) (by decide +kernel)
def step2134 := priorityStep (267635433333333333333333689/299520000000000000000000000) (22319153333333333333333363/24960000000000000000000000) 1056653524973000000 207728000000 726122440000000
private def c2134g0Quotes : List (ℕ×ℕ) := [(4,446),(6,448),(4,449),(4,450),(1,452),(0,453),(1,454),(1,455),(5,456),(4,457),(2,459),(6,460),(1,461),(2,462),(1,463),(0,464)]
private def c2134g0 := absTableU 2 1318 c2134g0Quotes
private theorem c2134g0OK : p67.wheel.CapTable c2134g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1318 c2134g0Quotes (by decide +kernel)
private def c2134g1Quotes : List (ℕ×ℕ) := [(5,465),(2,467),(10,468),(2,471),(8,472),(0,475),(5,476),(2,478),(11,479),(5,480),(19,483),(0,487)]
private def c2134g1 := absTableU 2 1381 c2134g1Quotes
private theorem c2134g1OK : p67.wheel.CapTable c2134g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1381 c2134g1Quotes (by decide +kernel)
def box2134 := (c2134g0 ++ c2134g1)
theorem paid2134 : PrimeHeightJob row job step2134 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2134g0OK c2134g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2134 rfl (by decide +kernel) (by decide +kernel)
def step2136 := priorityStep (22319153333333333333333363/24960000000000000000000000) (268024246666666666666667023/299520000000000000000000000) 1050200942270000000 207276000000 725595569000000
private def c2136g0Quotes : List (ℕ×ℕ) := [(7,417),(0,420),(2,422),(0,423),(1,424),(2,425),(4,426),(6,427),(0,428),(1,429),(1,430),(7,431),(1,432),(5,433),(6,435),(0,436)]
private def c2136g0 := absTableU 2 1233 c2136g0Quotes
private theorem c2136g0OK : p67.wheel.CapTable c2136g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1233 c2136g0Quotes (by decide +kernel)
private def c2136g1Quotes : List (ℕ×ℕ) := [(1,437),(6,438),(4,441),(7,442),(2,445),(1,446),(9,447),(9,449),(2,452),(1,454),(10,455),(1,458),(0,459)]
private def c2136g1 := absTableU 2 1293 c2136g1Quotes
private theorem c2136g1OK : p67.wheel.CapTable c2136g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1293 c2136g1Quotes (by decide +kernel)
def box2136 := (c2136g0 ++ c2136g1)
theorem paid2136 : PrimeHeightJob row job step2136 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2136g0OK c2136g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2136 rfl (by decide +kernel) (by decide +kernel)
def step2138 := priorityStep (268024246666666666666667023/299520000000000000000000000) (26821865333333333333333369/29952000000000000000000000) 1038428185472000000 206826000000 725069461000000
private def c2138g0Quotes : List (ℕ×ℕ) := [(12,388),(5,391),(1,394),(4,395),(2,397),(4,398),(3,399),(2,400),(1,401),(4,402),(2,404),(7,405),(1,406),(1,407),(12,408),(0,410)]
private def c2138g0 := absTableU 2 1142 c2138g0Quotes
private theorem c2138g0OK : p67.wheel.CapTable c2138g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1142 c2138g0Quotes (by decide +kernel)
private def c2138g1Quotes : List (ℕ×ℕ) := [(1,411),(2,412),(5,413),(1,416),(6,417),(0,419),(3,420),(0,423),(1,424),(2,425),(4,426),(5,427),(0,428)]
private def c2138g1 := absTableU 2 1220 c2138g1Quotes
private theorem c2138g1OK : p67.wheel.CapTable c2138g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1220 c2138g1Quotes (by decide +kernel)
def box2138 := (c2138g0 ++ c2138g1)
theorem paid2138 : PrimeHeightJob row job step2138 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2138g0OK c2138g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2138 rfl (by decide +kernel) (by decide +kernel)
def step2140 := priorityStep (26821865333333333333333369/29952000000000000000000000) (29823673333333333333333373/33280000000000000000000000) 1036610987467000000 206376000000 724544117000000
private def c2140g0Quotes : List (ℕ×ℕ) := [(4,365),(0,366),(1,367),(5,368),(2,369),(3,370),(2,371),(1,372),(2,373),(3,374),(1,375),(1,376),(1,377),(8,378),(1,379),(0,380)]
private def c2140g0 := absTableU 2 1060 c2140g0Quotes
private theorem c2140g0OK : p67.wheel.CapTable c2140g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1060 c2140g0Quotes (by decide +kernel)
private def c2140g1Quotes : List (ℕ×ℕ) := [(5,381),(3,382),(2,383),(1,384),(6,385),(6,386),(1,388),(3,389),(6,390),(2,391),(1,392),(2,394),(7,395),(1,398),(0,399)]
private def c2140g1 := absTableU 2 1113 c2140g1Quotes
private theorem c2140g1OK : p67.wheel.CapTable c2140g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1113 c2140g1Quotes (by decide +kernel)
def box2140 := (c2140g0 ++ c2140g1)
theorem paid2140 : PrimeHeightJob row job step2140 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2140g0OK c2140g1OK) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2140 rfl (by decide +kernel) (by decide +kernel)
def step2142 := priorityStep (29823673333333333333333373/33280000000000000000000000) (16787966666666666666666689/18720000000000000000000000) 1037799472675000000 205928000000 724019532000000
private def c2142g0Quotes : List (ℕ×ℕ) := [(0,344),(1,345),(3,346),(1,347),(2,348),(0,349),(1,350),(1,351),(1,352),(4,353),(0,354),(9,355),(1,356),(5,357),(1,359),(0,360)]
private def c2142g0 := absTableU 2 993 c2142g0Quotes
private theorem c2142g0OK : p67.wheel.CapTable c2142g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 993 c2142g0Quotes (by decide +kernel)
private def c2142g1Quotes : List (ℕ×ℕ) := [(4,361),(0,362),(6,363),(6,364),(0,366),(1,367),(12,368),(2,371),(1,372),(1,373),(1,374),(0,375)]
private def c2142g1 := absTableU 2 1045 c2142g1Quotes
private theorem c2142g1OK : p67.wheel.CapTable c2142g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1045 c2142g1Quotes (by decide +kernel)
def box2142 := (c2142g0 ++ c2142g1)
theorem paid2142 : PrimeHeightJob row job step2142 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2142g0OK c2142g1OK) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2142 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2142
end ClosedCusp.SmallWheel216
