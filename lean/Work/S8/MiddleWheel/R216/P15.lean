import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2160 := priorityStep (750452000000000000000001/832000000000000000000000) (270357126666666666666667027/299520000000000000000000000) 948287276557000000 201953000000 719332237000000
private def c2160g0Quotes : List (ℕ×ℕ) := [(1,183),(4,184),(4,185),(1,186),(3,187),(4,188),(0,189),(6,190),(3,192),(2,193),(3,194),(4,195),(3,197),(1,199),(0,200)]
private def c2160g0 := absTableU 2 511 c2160g0Quotes
private theorem c2160g0OK : p67.wheel.CapTable c2160g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 511 c2160g0Quotes (by decide +kernel)
def box2160 := c2160g0
theorem paid2160 : PrimeHeightJob row job step2160 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2160g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2160 rfl (by decide +kernel) (by decide +kernel)
def step2162 := priorityStep (270357126666666666666667027/299520000000000000000000000) (135275766666666666666666847/149760000000000000000000000) 937817718846000000 201518000000 718815170000000
private def c2162g0Quotes : List (ℕ×ℕ) := [(2,171),(0,172),(3,173),(1,174),(4,175),(1,176),(1,177),(4,178),(0,179),(2,180),(1,181),(0,182),(1,183),(4,184),(4,185),(0,186)]
private def c2162g0 := absTableU 2 480 c2162g0Quotes
private theorem c2162g0OK : p67.wheel.CapTable c2162g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 480 c2162g0Quotes (by decide +kernel)
private def c2162g1Quotes : List (ℕ×ℕ) := [(0,187)]
private def c2162g1 := absTableU 2 524 c2162g1Quotes
private theorem c2162g1OK : p67.wheel.CapTable c2162g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 524 c2162g1Quotes (by decide +kernel)
def box2162 := (c2162g0 ++ c2162g1)
theorem paid2162 : PrimeHeightJob row job step2162 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2162g0OK c2162g1OK) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2162 rfl (by decide +kernel) (by decide +kernel)
def step2164 := priorityStep (135275766666666666666666847/149760000000000000000000000) (90248646666666666666666787/99840000000000000000000000) 933355324866000000 201084000000 718298846000000
private def c2164g0Quotes : List (ℕ×ℕ) := [(1,160),(4,161),(0,162),(2,163),(1,164),(8,165),(5,166),(8,169),(6,171),(0,174)]
private def c2164g0 := absTableU 2 443 c2164g0Quotes
private theorem c2164g0OK : p67.wheel.CapTable c2164g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 443 c2164g0Quotes (by decide +kernel)
def box2164 := c2164g0
theorem paid2164 : PrimeHeightJob row job step2164 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2164g0OK row admiss degree 217 rfl (.slab .leaf .leaf) job step2164 rfl (by decide +kernel) (by decide +kernel)
def step2166 := priorityStep (90248646666666666666666787/99840000000000000000000000) (67735086666666666666666757/74880000000000000000000000) 929295274180000000 200651000000 717783263000000
private def c2166g0Quotes : List (ℕ×ℕ) := [(4,150),(4,151),(1,152),(2,153),(1,154),(3,155),(5,156),(6,158),(1,160),(4,161),(0,162),(1,163),(0,164)]
private def c2166g0 := absTableU 2 409 c2166g0Quotes
private theorem c2166g0OK : p67.wheel.CapTable c2166g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 409 c2166g0Quotes (by decide +kernel)
def box2166 := c2166g0
theorem paid2166 : PrimeHeightJob row job step2166 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2166g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2166 rfl (by decide +kernel) (by decide +kernel)
def step2168 := priorityStep (67735086666666666666666757/74880000000000000000000000) (54226950666666666666666739/59904000000000000000000000) 919535039769000000 200219000000 717268420000000
private def c2168g0Quotes : List (ℕ×ℕ) := [(0,140),(2,141),(5,142),(5,143),(4,145),(2,147),(0,149),(4,150),(4,151),(1,152),(0,153)]
private def c2168g0 := absTableU 2 384 c2168g0Quotes
private theorem c2168g0OK : p67.wheel.CapTable c2168g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 384 c2168g0Quotes (by decide +kernel)
def box2168 := c2168g0
theorem paid2168 : PrimeHeightJob row job step2168 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2168g0OK row admiss degree 217 rfl .leaf job step2168 rfl (by decide +kernel) (by decide +kernel)
def step2170 := priorityStep (54226950666666666666666739/59904000000000000000000000) (45221526666666666666666727/49920000000000000000000000) 905896776415000000 199789000000 716754314000000
private def c2170g0Quotes : List (ℕ×ℕ) := [(2,130),(2,131),(2,132),(2,133),(2,134),(2,135),(2,136),(2,137),(2,138),(2,139),(0,140),(2,141),(2,142),(0,143)]
private def c2170g0 := absTableU 2 354 c2170g0Quotes
private theorem c2170g0OK : p67.wheel.CapTable c2170g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 354 c2170g0Quotes (by decide +kernel)
def box2170 := c2170g0
theorem paid2170 : PrimeHeightJob row job step2170 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2170g0OK row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2170 rfl (by decide +kernel) (by decide +kernel)
def step2172 := priorityStep (45221526666666666666666727/49920000000000000000000000) (271523566666666666666667029/299520000000000000000000000) 903006161628000000 199360000000 716240946000000
private def c2172g0Quotes : List (ℕ×ℕ) := [(4,123),(2,124),(0,125),(2,126),(2,127),(4,128),(5,129),(5,131),(0,133),(0,134)]
private def c2172g0 := absTableU 2 331 c2172g0Quotes
private theorem c2172g0OK : p67.wheel.CapTable c2172g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 331 c2172g0Quotes (by decide +kernel)
def box2172 := c2172g0
theorem paid2172 : PrimeHeightJob row job step2172 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2172g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2172 rfl (by decide +kernel) (by decide +kernel)
def step2174 := priorityStep (271523566666666666666667029/299520000000000000000000000) (4245593333333333333333339/4680000000000000000000000) 891893078831000000 198932000000 715728312000000
private def c2174g0Quotes : List (ℕ×ℕ) := [(3,114),(4,115),(5,116),(3,118),(2,120),(1,121),(0,122),(4,123),(1,124),(0,125)]
private def c2174g0 := absTableU 2 306 c2174g0Quotes
private theorem c2174g0OK : p67.wheel.CapTable c2174g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 306 c2174g0Quotes (by decide +kernel)
def box2174 := c2174g0
theorem paid2174 : PrimeHeightJob row job step2174 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2174g0OK row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2174 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2174
end ClosedCusp.SmallWheel216
