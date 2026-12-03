import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U4To149
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2144 := priorityStep (16787966666666666666666689/18720000000000000000000000) (268801873333333333333333691/299520000000000000000000000) 1029672463403000000 205481000000 723495707000000
private def c2144g0Quotes : List (ℕ×ℕ) := [(12,321),(3,323),(4,325),(2,327),(3,328),(0,329),(1,330),(0,331),(10,332),(9,333),(1,337),(8,338),(1,340),(3,341),(5,342),(0,344)]
private def c2144g0 := absTableU 2 916 c2144g0Quotes
private theorem c2144g0OK : p67.wheel.CapTable c2144g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 916 c2144g0Quotes (by decide +kernel)
private def c2144g1Quotes : List (ℕ×ℕ) := [(5,345),(1,347),(2,348),(6,349),(0,353),(0,354)]
private def c2144g1 := absTableU 2 994 c2144g1Quotes
private theorem c2144g1OK : p67.wheel.CapTable c2144g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 994 c2144g1Quotes (by decide +kernel)
def box2144 := (c2144g0 ++ c2144g1)
theorem paid2144 : PrimeHeightJob row job step2144 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2144g0OK c2144g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2144 rfl (by decide +kernel) (by decide +kernel)
def step2146 := priorityStep (268801873333333333333333691/299520000000000000000000000) (44832713333333333333333393/49920000000000000000000000) 1020328046076000000 205036000000 722972640000000
private def c2146g0Quotes : List (ℕ×ℕ) := [(9,299),(6,301),(4,303),(2,305),(6,306),(5,309),(9,312),(6,314),(1,317),(4,318),(0,320),(8,321),(3,322),(6,323),(5,326),(0,329)]
private def c2146g0 := absTableU 2 853 c2146g0Quotes
private theorem c2146g0OK : p67.wheel.CapTable c2146g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 853 c2146g0Quotes (by decide +kernel)
def box2146 := c2146g0
theorem paid2146 : PrimeHeightJob row job step2146 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2146g0OK row admiss degree 217 rfl (.slab .leaf .leaf) job step2146 rfl (by decide +kernel) (by decide +kernel)
def step2148 := priorityStep (44832713333333333333333393/49920000000000000000000000) (10767627466666666666666681/11980800000000000000000000) 1014067685634000000 204592000000 722450328000000
private def c2148g0Quotes : List (ℕ×ℕ) := [(1,280),(2,281),(5,282),(1,283),(3,284),(5,285),(1,286),(6,287),(2,288),(0,289),(4,290),(4,291),(3,292),(0,293),(2,294),(0,295)]
private def c2148g0 := absTableU 2 790 c2148g0Quotes
private theorem c2148g0OK : p67.wheel.CapTable c2148g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 790 c2148g0Quotes (by decide +kernel)
private def c2148g1Quotes : List (ℕ×ℕ) := [(1,296),(1,297),(2,298),(7,299),(1,300),(1,301),(4,302),(4,303),(0,305)]
private def c2148g1 := absTableU 2 846 c2148g1Quotes
private theorem c2148g1OK : p67.wheel.CapTable c2148g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 846 c2148g1Quotes (by decide +kernel)
def box2148 := (c2148g0 ++ c2148g1)
theorem paid2148 : PrimeHeightJob row job step2148 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2148g0OK c2148g1OK) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2148 rfl (by decide +kernel) (by decide +kernel)
def step2150 := priorityStep (10767627466666666666666681/11980800000000000000000000) (67346273333333333333333423/74880000000000000000000000) 1004689588084000000 204149000000 721928770000000
private def c2150g0Quotes : List (ℕ×ℕ) := [(7,261),(10,264),(3,267),(1,273),(2,274),(4,275),(1,276),(0,277),(1,278),(3,279),(1,280),(2,281),(5,282),(5,283),(5,285),(0,286)]
private def c2150g0 := absTableU 2 748 c2150g0Quotes
private theorem c2150g0OK : p67.wheel.CapTable c2150g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 748 c2150g0Quotes (by decide +kernel)
def box2150 := c2150g0
theorem paid2150 : PrimeHeightJob row job step2150 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2150g0OK row admiss degree 217 rfl (.slab .leaf .leaf) job step2150 rfl (by decide +kernel) (by decide +kernel)
def step2152 := priorityStep (67346273333333333333333423/74880000000000000000000000) (89859833333333333333333453/99840000000000000000000000) 978550593703000000 203707000000 721407965000000
private def c2152g0Quotes : List (ℕ×ℕ) := [(4,240),(1,241),(0,242),(2,243),(2,244),(2,245),(0,246),(4,247),(3,248),(2,249),(2,250),(2,251),(3,252),(1,253),(5,254),(0,255)]
private def c2152g0 := absTableU 2 688 c2152g0Quotes
private theorem c2152g0OK : p67.wheel.CapTable c2152g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 688 c2152g0Quotes (by decide +kernel)
private def c2152g1Quotes : List (ℕ×ℕ) := [(4,256),(0,258),(0,259),(2,260),(1,261),(0,262),(4,263),(0,264)]
private def c2152g1 := absTableU 2 738 c2152g1Quotes
private theorem c2152g1OK : p67.wheel.CapTable c2152g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 738 c2152g1Quotes (by decide +kernel)
def box2152 := (c2152g0 ++ c2152g1)
theorem paid2152 : PrimeHeightJob row job step2152 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2152g0OK c2152g1OK) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2152 rfl (by decide +kernel) (by decide +kernel)
def step2154 := priorityStep (89859833333333333333333453/99840000000000000000000000) (134886953333333333333333513/149760000000000000000000000) 967844034710000000 203267000000 720887911000000
private def c2154g0Quotes : List (ℕ×ℕ) := [(4,223),(2,224),(3,225),(4,226),(0,227),(4,228),(2,229),(0,230),(5,231),(2,232),(2,233),(4,235),(2,236),(3,237),(7,239),(0,241)]
private def c2154g0 := absTableU 2 634 c2154g0Quotes
private theorem c2154g0OK : p67.wheel.CapTable c2154g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 634 c2154g0Quotes (by decide +kernel)
private def c2154g1Quotes : List (ℕ×ℕ) := [(3,242),(3,244),(0,246)]
private def c2154g1 := absTableU 2 695 c2154g1Quotes
private theorem c2154g1OK : p67.wheel.CapTable c2154g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 695 c2154g1Quotes (by decide +kernel)
def box2154 := (c2154g0 ++ c2154g1)
theorem paid2154 : PrimeHeightJob row job step2154 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2154g0OK c2154g1OK) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2154 rfl (by decide +kernel) (by decide +kernel)
def step2156 := priorityStep (134886953333333333333333513/149760000000000000000000000) (20766793333333333333333361/23040000000000000000000000) 959757130057000000 202827000000 720368606000000
private def c2156g0Quotes : List (ℕ×ℕ) := [(1,209),(2,210),(0,211),(4,212),(2,213),(0,214),(4,215),(0,216),(2,217),(4,218),(2,219),(3,220),(1,221),(0,222),(4,223),(0,224)]
private def c2156g0 := absTableU 2 595 c2156g0Quotes
private theorem c2156g0OK : p67.wheel.CapTable c2156g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 595 c2156g0Quotes (by decide +kernel)
private def c2156g1Quotes : List (ℕ×ℕ) := [(3,225),(3,226),(1,227),(0,228),(0,229)]
private def c2156g1 := absTableU 2 642 c2156g1Quotes
private theorem c2156g1OK : p67.wheel.CapTable c2156g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 642 c2156g1Quotes (by decide +kernel)
def box2156 := (c2156g0 ++ c2156g1)
theorem paid2156 : PrimeHeightJob row job step2156 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2156g0OK c2156g1OK) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2156 rfl (by decide +kernel) (by decide +kernel)
def step2158 := priorityStep (20766793333333333333333361/23040000000000000000000000) (750452000000000000000001/832000000000000000000000) 955600296006000000 202390000000 719850048000000
private def c2158g0Quotes : List (ℕ×ℕ) := [(1,196),(0,197),(0,198),(0,199),(0,200),(0,201),(2,202),(2,203),(0,205),(1,206),(1,207),(0,208),(0,209),(0,210),(1,211),(0,212)]
private def c2158g0 := absTableU 4 277 c2158g0Quotes
private theorem c2158g0OK : p67.wheel.CapTable c2158g0 :=
  QuotientTable.certify_fast p67 4 QuotientTable.ShelfU4.book19 QuotientTable.ShelfU4.book67 277 c2158g0Quotes QuotientTable.ShelfU4.registered19 QuotientTable.ShelfU4.registered67 (by decide +kernel)
private def c2158g1Quotes : List (ℕ×ℕ) := [(0,214),(0,215)]
private def c2158g1 := absTableU 4 303 c2158g1Quotes
private theorem c2158g1OK : p67.wheel.CapTable c2158g1 :=
  QuotientTable.certify_fast p67 4 QuotientTable.ShelfU4.book19 QuotientTable.ShelfU4.book67 303 c2158g1Quotes QuotientTable.ShelfU4.registered19 QuotientTable.ShelfU4.registered67 (by decide +kernel)
def box2158 := (c2158g0 ++ c2158g1)
theorem paid2158 : PrimeHeightJob row job step2158 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2158g0OK c2158g1OK) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2158 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2158
end ClosedCusp.SmallWheel216
