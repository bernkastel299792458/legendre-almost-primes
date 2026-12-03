import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2144 := priorityStep (16787966666666666666666689/18720000000000000000000000) (268801873333333333333333691/299520000000000000000000000) 1030887985398000000 202654000000 723495707000000
private def c2144g0Quotes : List (ℕ×ℕ) := [(0,331),(10,332),(3,333),(1,334),(1,335),(1,336),(1,337),(6,338),(1,339),(1,340),(6,341),(2,343),(0,344),(1,345),(3,346),(0,347)]
private def c2144g0 := absTableU 2 948 c2144g0Quotes
private theorem c2144g0OK : p67.wheel.CapTable c2144g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 948 c2144g0Quotes (by decide +kernel)
private def c2144g1Quotes : List (ℕ×ℕ) := [(2,348),(0,349),(1,350),(1,351),(1,352),(4,353),(0,354),(9,355),(1,356),(7,357),(6,360),(2,361),(0,362)]
private def c2144g1 := absTableU 2 1002 c2144g1Quotes
private theorem c2144g1OK : p67.wheel.CapTable c2144g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1002 c2144g1Quotes (by decide +kernel)
def box2144 := (c2144g0 ++ c2144g1)
theorem paid2144 : PrimeHeightJob row job step2144 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2144g0OK c2144g1OK) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2144 rfl (by decide +kernel) (by decide +kernel)
def step2146 := priorityStep (268801873333333333333333691/299520000000000000000000000) (44832713333333333333333393/49920000000000000000000000) 1025030014030000000 202214000000 722972640000000
private def c2146g0Quotes : List (ℕ×ℕ) := [(5,309),(8,312),(0,313),(6,314),(1,317),(4,318),(0,320),(8,321),(3,322),(6,323),(4,326),(4,328),(2,330),(10,332),(4,333),(0,335)]
private def c2146g0 := absTableU 2 885 c2146g0Quotes
private theorem c2146g0OK : p67.wheel.CapTable c2146g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 885 c2146g0Quotes (by decide +kernel)
private def c2146g1Quotes : List (ℕ×ℕ) := [(0,338),(0,339)]
private def c2146g1 := absTableU 2 972 c2146g1Quotes
private theorem c2146g1OK : p67.wheel.CapTable c2146g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 972 c2146g1Quotes (by decide +kernel)
def box2146 := (c2146g0 ++ c2146g1)
theorem paid2146 : PrimeHeightJob row job step2146 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2146g0OK c2146g1OK) row admiss degree 218 rfl (.slab .leaf .leaf) job step2146 rfl (by decide +kernel) (by decide +kernel)
def step2148 := priorityStep (44832713333333333333333393/49920000000000000000000000) (10767627466666666666666681/11980800000000000000000000) 1010519926074000000 201776000000 722450328000000
private def c2148g0Quotes : List (ℕ×ℕ) := [(6,287),(2,288),(0,289),(4,290),(4,291),(3,292),(0,293),(2,294),(1,295),(1,296),(1,297),(2,298),(7,299),(8,300),(0,303),(0,304)]
private def c2148g0 := absTableU 2 815 c2148g0Quotes
private theorem c2148g0OK : p67.wheel.CapTable c2148g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 815 c2148g0Quotes (by decide +kernel)
private def c2148g1Quotes : List (ℕ×ℕ) := [(1,306),(4,307),(0,309),(1,310),(2,311),(8,312),(0,313),(2,314),(0,316)]
private def c2148g1 := absTableU 2 878 c2148g1Quotes
private theorem c2148g1OK : p67.wheel.CapTable c2148g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 878 c2148g1Quotes (by decide +kernel)
def box2148 := (c2148g0 ++ c2148g1)
theorem paid2148 : PrimeHeightJob row job step2148 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2148g0OK c2148g1OK) row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2148 rfl (by decide +kernel) (by decide +kernel)
def step2150 := priorityStep (10767627466666666666666681/11980800000000000000000000) (67346273333333333333333423/74880000000000000000000000) 1009319489411000000 201339000000 721928770000000
private def c2150g0Quotes : List (ℕ×ℕ) := [(3,267),(1,273),(2,274),(4,275),(2,276),(1,278),(3,279),(1,280),(2,281),(5,282),(5,283),(7,285),(10,287),(13,290),(0,293)]
private def c2150g0 := absTableU 2 767 c2150g0Quotes
private theorem c2150g0OK : p67.wheel.CapTable c2150g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 767 c2150g0Quotes (by decide +kernel)
def box2150 := c2150g0
theorem paid2150 : PrimeHeightJob row job step2150 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2150g0OK row admiss degree 218 rfl .leaf job step2150 rfl (by decide +kernel) (by decide +kernel)
def step2152 := priorityStep (67346273333333333333333423/74880000000000000000000000) (89859833333333333333333453/99840000000000000000000000) 994876671309000000 200904000000 721407965000000
private def c2152g0Quotes : List (ℕ×ℕ) := [(9,250),(9,253),(5,256),(6,259),(4,263),(10,264),(1,267),(1,272),(1,273),(2,274),(4,275),(0,276)]
private def c2152g0 := absTableU 2 718 c2152g0Quotes
private theorem c2152g0OK : p67.wheel.CapTable c2152g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 718 c2152g0Quotes (by decide +kernel)
def box2152 := c2152g0
theorem paid2152 : PrimeHeightJob row job step2152 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2152g0OK row admiss degree 218 rfl (.slab .leaf .leaf) job step2152 rfl (by decide +kernel) (by decide +kernel)
def step2154 := priorityStep (89859833333333333333333453/99840000000000000000000000) (134886953333333333333333513/149760000000000000000000000) 971159574597000000 200469000000 720887911000000
private def c2154g0Quotes : List (ℕ×ℕ) := [(6,230),(2,232),(2,233),(4,235),(2,236),(0,237),(5,238),(6,240),(3,242),(2,244),(2,245),(0,246),(4,247),(3,248),(2,249),(0,250)]
private def c2154g0 := absTableU 2 660 c2154g0Quotes
private theorem c2154g0OK : p67.wheel.CapTable c2154g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 660 c2154g0Quotes (by decide +kernel)
private def c2154g1Quotes : List (ℕ×ℕ) := [(0,252),(0,253)]
private def c2154g1 := absTableU 2 724 c2154g1Quotes
private theorem c2154g1OK : p67.wheel.CapTable c2154g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 724 c2154g1Quotes (by decide +kernel)
def box2154 := (c2154g0 ++ c2154g1)
theorem paid2154 : PrimeHeightJob row job step2154 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2154g0OK c2154g1OK) row admiss degree 218 rfl (.slab .leaf .leaf) job step2154 rfl (by decide +kernel) (by decide +kernel)
def step2156 := priorityStep (134886953333333333333333513/149760000000000000000000000) (20766793333333333333333361/23040000000000000000000000) 962039602452000000 200036000000 720368606000000
private def c2156g0Quotes : List (ℕ×ℕ) := [(4,215),(0,216),(2,217),(4,218),(2,219),(3,220),(1,221),(0,222),(4,223),(2,224),(3,225),(4,226),(0,227),(4,228),(2,229),(0,230)]
private def c2156g0 := absTableU 2 610 c2156g0Quotes
private theorem c2156g0OK : p67.wheel.CapTable c2156g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 610 c2156g0Quotes (by decide +kernel)
private def c2156g1Quotes : List (ℕ×ℕ) := [(5,231),(2,232),(0,233),(2,234),(0,236)]
private def c2156g1 := absTableU 2 661 c2156g1Quotes
private theorem c2156g1OK : p67.wheel.CapTable c2156g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 661 c2156g1Quotes (by decide +kernel)
def box2156 := (c2156g0 ++ c2156g1)
theorem paid2156 : PrimeHeightJob row job step2156 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2156g0OK c2156g1OK) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2156 rfl (by decide +kernel) (by decide +kernel)
def step2158 := priorityStep (20766793333333333333333361/23040000000000000000000000) (750452000000000000000001/832000000000000000000000) 956976447066000000 199604000000 719850048000000
private def c2158g0Quotes : List (ℕ×ℕ) := [(0,201),(5,202),(1,203),(5,204),(3,205),(3,206),(2,207),(3,208),(2,210),(0,211),(4,212),(2,213),(0,214),(4,215),(0,216),(0,217)]
private def c2158g0 := absTableU 2 567 c2158g0Quotes
private theorem c2158g0OK : p67.wheel.CapTable c2158g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 567 c2158g0Quotes (by decide +kernel)
private def c2158g1Quotes : List (ℕ×ℕ) := [(1,219),(0,220)]
private def c2158g1 := absTableU 2 624 c2158g1Quotes
private theorem c2158g1OK : p67.wheel.CapTable c2158g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 624 c2158g1Quotes (by decide +kernel)
def box2158 := (c2158g0 ++ c2158g1)
theorem paid2158 : PrimeHeightJob row job step2158 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2158g0OK c2158g1OK) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2158 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2158
end ClosedCusp.SmallWheel217
