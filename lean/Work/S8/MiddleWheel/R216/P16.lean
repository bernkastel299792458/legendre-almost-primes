import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2176 := priorityStep (4245593333333333333333339/4680000000000000000000000) (30212486666666666666666707/33280000000000000000000000) 889167344974000000 198505000000 715216411000000
private def c2176g0Quotes : List (ℕ×ℕ) := [(4,108),(3,109),(0,110),(1,111),(3,112),(5,113),(3,115),(0,116)]
private def c2176g0 := absTableU 2 288 c2176g0Quotes
private theorem c2176g0OK : p67.wheel.CapTable c2176g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 288 c2176g0Quotes (by decide +kernel)
def box2176 := c2176g0
theorem paid2176 : PrimeHeightJob row job step2176 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2176g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2176 rfl (by decide +kernel) (by decide +kernel)
def step2178 := priorityStep (30212486666666666666666707/33280000000000000000000000) (27210678666666666666666703/29952000000000000000000000) 880610017240000000 198080000000 714705242000000
private def c2178g0Quotes : List (ℕ×ℕ) := [(2,101),(2,102),(0,103),(2,104),(1,105),(0,106),(4,107),(3,108),(0,109)]
private def c2178g0 := absTableU 2 270 c2178g0Quotes
private theorem c2178g0OK : p67.wheel.CapTable c2178g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 270 c2178g0Quotes (by decide +kernel)
def box2178 := c2178g0
theorem paid2178 : PrimeHeightJob row job step2178 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2178g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2178 rfl (by decide +kernel) (by decide +kernel)
def step2180 := priorityStep (27210678666666666666666703/29952000000000000000000000) (272301193333333333333333697/299520000000000000000000000) 868026290502000000 197655000000 714194803000000
private def c2180g0Quotes : List (ℕ×ℕ) := [(0,94),(1,95),(2,96),(0,97),(2,98),(4,99),(3,100),(0,102)]
private def c2180g0 := absTableU 2 252 c2180g0Quotes
private theorem c2180g0OK : p67.wheel.CapTable c2180g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 252 c2180g0Quotes (by decide +kernel)
def box2180 := c2180g0
theorem paid2180 : PrimeHeightJob row job step2180 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2180g0OK row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2180 rfl (by decide +kernel) (by decide +kernel)
def step2182 := priorityStep (272301193333333333333333697/299520000000000000000000000) (1746766666666666666666669/1920000000000000000000000) 862187065928000000 197232000000 713685093000000
private def c2182g0Quotes : List (ℕ×ℕ) := [(7,88),(5,89),(3,90),(1,91),(9,92),(11,93),(0,94)]
private def c2182g0 := absTableU 1 462 c2182g0Quotes
private theorem c2182g0OK : p67.wheel.CapTable c2182g0 :=
  DirectGrid.certified p67 1 505 462 (by decide) c2182g0Quotes (by decide +kernel)
def box2182 := c2182g0
theorem paid2182 : PrimeHeightJob row job step2182 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2182g0OK row admiss degree 217 rfl (.slab .leaf .leaf) job step2182 rfl (by decide +kernel) (by decide +kernel)
def step2184 := priorityStep (1746766666666666666666669/1920000000000000000000000) (272690006666666666666667031/299520000000000000000000000) 855719147265000000 196810000000 713176110000000
private def c2184g0Quotes : List (ℕ×ℕ) := [(7,82),(5,84),(3,85),(1,86),(9,87),(6,88),(0,89)]
private def c2184g0 := absTableU 1 432 c2184g0Quotes
private theorem c2184g0OK : p67.wheel.CapTable c2184g0 :=
  DirectGrid.certified p67 1 470 432 (by decide) c2184g0Quotes (by decide +kernel)
def box2184 := c2184g0
theorem paid2184 : PrimeHeightJob row job step2184 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2184g0OK row admiss degree 217 rfl .leaf job step2184 rfl (by decide +kernel) (by decide +kernel)
def step2186 := priorityStep (272690006666666666666667031/299520000000000000000000000) (136442206666666666666666849/149760000000000000000000000) 844835366166000000 196390000000 712667852000000
private def c2186g0Quotes : List (ℕ×ℕ) := [(11,77),(11,78),(9,80),(2,82),(0,83)]
private def c2186g0 := absTableU 1 398 c2186g0Quotes
private theorem c2186g0OK : p67.wheel.CapTable c2186g0 :=
  DirectGrid.certified p67 1 436 398 (by decide) c2186g0Quotes (by decide +kernel)
def box2186 := c2186g0
theorem paid2186 : PrimeHeightJob row job step2186 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2186g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2186 rfl (by decide +kernel) (by decide +kernel)
def step2188 := priorityStep (136442206666666666666666849/149760000000000000000000000) (18205254666666666666666691/19968000000000000000000000) 832674567648000000 195970000000 712160318000000
private def c2188g0Quotes : List (ℕ×ℕ) := [(1,72),(9,73),(5,74),(1,76),(6,77),(0,78)]
private def c2188g0 := absTableU 1 378 c2188g0Quotes
private theorem c2188g0OK : p67.wheel.CapTable c2188g0 :=
  DirectGrid.certified p67 1 406 378 (by decide) c2188g0Quotes (by decide +kernel)
def box2188 := c2188g0
theorem paid2188 : PrimeHeightJob row job step2188 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2188g0OK row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2188 rfl (by decide +kernel) (by decide +kernel)
def step2190 := priorityStep (18205254666666666666666691/19968000000000000000000000) (34159153333333333333333379/37440000000000000000000000) 813872683938000000 195552000000 711653507000000
private def c2190g0Quotes : List (ℕ×ℕ) := [(3,66),(3,67),(7,68),(3,69),(5,70),(3,71),(0,72)]
private def c2190g0 := absTableU 1 346 c2190g0Quotes
private theorem c2190g0OK : p67.wheel.CapTable c2190g0 :=
  DirectGrid.certified p67 1 377 346 (by decide) c2190g0Quotes (by decide +kernel)
def box2190 := c2190g0
theorem paid2190 : PrimeHeightJob row job step2190 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2190g0OK row admiss degree 217 rfl .leaf job step2190 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2190
end ClosedCusp.SmallWheel216
