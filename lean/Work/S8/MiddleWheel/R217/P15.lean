import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2160 := priorityStep (750452000000000000000001/832000000000000000000000) (270357126666666666666667027/299520000000000000000000000) 946853253653000000 199174000000 719332237000000
private def c2160g0Quotes : List (ℕ×ℕ) := [(4,188),(0,189),(4,190),(1,191),(3,192),(6,193),(1,195),(2,196),(2,197),(0,198),(2,199),(1,200),(0,201),(5,202),(7,203),(0,205)]
private def c2160g0 := absTableU 2 529 c2160g0Quotes
private theorem c2160g0OK : p67.wheel.CapTable c2160g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 529 c2160g0Quotes (by decide +kernel)
def box2160 := c2160g0
theorem paid2160 : PrimeHeightJob row job step2160 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2160g0OK row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2160 rfl (by decide +kernel) (by decide +kernel)
def step2162 := priorityStep (270357126666666666666667027/299520000000000000000000000) (135275766666666666666666847/149760000000000000000000000) 942139454878000000 198745000000 718815170000000
private def c2162g0Quotes : List (ℕ×ℕ) := [(1,176),(1,177),(4,178),(0,179),(2,180),(1,181),(0,182),(1,183),(4,184),(4,185),(1,186),(3,187),(4,188),(0,189),(5,190),(0,192)]
private def c2162g0 := absTableU 2 495 c2162g0Quotes
private theorem c2162g0OK : p67.wheel.CapTable c2162g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 495 c2162g0Quotes (by decide +kernel)
def box2162 := c2162g0
theorem paid2162 : PrimeHeightJob row job step2162 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2162g0OK row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2162 rfl (by decide +kernel) (by decide +kernel)
def step2164 := priorityStep (135275766666666666666666847/149760000000000000000000000) (90248646666666666666666787/99840000000000000000000000) 934699441118000000 198316000000 718298846000000
private def c2164g0Quotes : List (ℕ×ℕ) := [(1,164),(8,165),(0,166),(1,167),(2,168),(4,169),(3,170),(2,171),(4,172),(1,174),(6,175),(1,177),(2,178),(0,179)]
private def c2164g0 := absTableU 2 454 c2164g0Quotes
private theorem c2164g0OK : p67.wheel.CapTable c2164g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 454 c2164g0Quotes (by decide +kernel)
def box2164 := c2164g0
theorem paid2164 : PrimeHeightJob row job step2164 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2164g0OK row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2164 rfl (by decide +kernel) (by decide +kernel)
def step2166 := priorityStep (90248646666666666666666787/99840000000000000000000000) (67735086666666666666666757/74880000000000000000000000) 927618378251000000 197890000000 717783263000000
private def c2166g0Quotes : List (ℕ×ℕ) := [(1,154),(3,155),(2,156),(2,157),(1,158),(4,159),(1,160),(4,161),(3,162),(1,164),(8,165),(1,166),(0,168)]
private def c2166g0 := absTableU 2 424 c2166g0Quotes
private theorem c2166g0OK : p67.wheel.CapTable c2166g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 424 c2166g0Quotes (by decide +kernel)
def box2166 := c2166g0
theorem paid2166 : PrimeHeightJob row job step2166 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2166g0OK row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2166 rfl (by decide +kernel) (by decide +kernel)
def step2168 := priorityStep (67735086666666666666666757/74880000000000000000000000) (54226950666666666666666739/59904000000000000000000000) 923772523823000000 197464000000 717268420000000
private def c2168g0Quotes : List (ℕ×ℕ) := [(6,144),(2,146),(1,148),(0,149),(4,150),(4,151),(4,152),(5,154),(3,156),(0,158)]
private def c2168g0 := absTableU 2 396 c2168g0Quotes
private theorem c2168g0OK : p67.wheel.CapTable c2168g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 396 c2168g0Quotes (by decide +kernel)
def box2168 := c2168g0
theorem paid2168 : PrimeHeightJob row job step2168 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2168g0OK row admiss degree 218 rfl .leaf job step2168 rfl (by decide +kernel) (by decide +kernel)
def step2170 := priorityStep (54226950666666666666666739/59904000000000000000000000) (45221526666666666666666727/49920000000000000000000000) 909295231874000000 197039000000 716754314000000
private def c2170g0Quotes : List (ℕ×ℕ) := [(2,134),(2,135),(2,136),(2,137),(2,138),(2,139),(0,140),(2,141),(5,142),(5,143),(2,145),(0,146)]
private def c2170g0 := absTableU 2 366 c2170g0Quotes
private theorem c2170g0OK : p67.wheel.CapTable c2170g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 366 c2170g0Quotes (by decide +kernel)
def box2170 := c2170g0
theorem paid2170 : PrimeHeightJob row job step2170 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2170g0OK row admiss degree 218 rfl (.slab .leaf .leaf) job step2170 rfl (by decide +kernel) (by decide +kernel)
def step2172 := priorityStep (45221526666666666666666727/49920000000000000000000000) (271523566666666666666667029/299520000000000000000000000) 905004265775000000 196616000000 716240946000000
private def c2172g0Quotes : List (ℕ×ℕ) := [(2,126),(2,127),(4,128),(2,129),(2,130),(2,131),(2,132),(2,133),(2,134),(2,135),(1,136),(0,137)]
private def c2172g0 := absTableU 2 340 c2172g0Quotes
private theorem c2172g0OK : p67.wheel.CapTable c2172g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 340 c2172g0Quotes (by decide +kernel)
def box2172 := c2172g0
theorem paid2172 : PrimeHeightJob row job step2172 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2172g0OK row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2172 rfl (by decide +kernel) (by decide +kernel)
def step2174 := priorityStep (271523566666666666666667029/299520000000000000000000000) (4245593333333333333333339/4680000000000000000000000) 896003180577000000 196194000000 715728312000000
private def c2174g0Quotes : List (ℕ×ℕ) := [(2,118),(0,119),(2,120),(1,121),(0,122),(4,123),(2,124),(0,125),(2,126),(2,127),(1,128),(0,129)]
private def c2174g0 := absTableU 2 321 c2174g0Quotes
private theorem c2174g0OK : p67.wheel.CapTable c2174g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 321 c2174g0Quotes (by decide +kernel)
def box2174 := c2174g0
theorem paid2174 : PrimeHeightJob row job step2174 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2174g0OK row admiss degree 218 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2174 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2174
end ClosedCusp.SmallWheel217
