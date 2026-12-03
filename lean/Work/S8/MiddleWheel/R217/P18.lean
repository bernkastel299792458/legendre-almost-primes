import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2208 := priorityStep (5725593333333333333333341/6240000000000000000000000) (4231121333333333333333339/4608000000000000000000000) 770370817387000000 189201000000 707124458000000
private def c2208g0Quotes : List (ℕ×ℕ) := [(1,39),(7,40),(2,41),(0,42)]
private def c2208g0 := absTableU 1 186 c2208g0Quotes
private theorem c2208g0OK : p67.wheel.CapTable c2208g0 :=
  DirectGrid.certified p67 1 200 186 (by decide) c2208g0Quotes (by decide +kernel)
def box2208 := c2208g0
theorem paid2208 : PrimeHeightJob row job step2208 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2208g0OK row admiss degree 218 rfl .leaf job step2208 rfl (by decide +kernel) (by decide +kernel)
def step2210 := priorityStep (4231121333333333333333339/4608000000000000000000000) (137608646666666666666666851/149760000000000000000000000) 758492331127000000 188800000000 706624787000000
private def c2210g0Quotes : List (ℕ×ℕ) := [(7,36),(5,37),(2,38),(0,39)]
private def c2210g0 := absTableU 1 168 c2210g0Quotes
private theorem c2210g0OK : p67.wheel.CapTable c2210g0 :=
  DirectGrid.certified p67 1 186 168 (by decide) c2210g0Quotes (by decide +kernel)
def box2210 := c2210g0
theorem paid2210 : PrimeHeightJob row job step2210 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2210g0OK row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2210 rfl (by decide +kernel) (by decide +kernel)
def step2212 := priorityStep (137608646666666666666666851/149760000000000000000000000) (30601300000000000000000041/33280000000000000000000000) 752277217340000000 188400000000 706125821000000
private def c2212g0Quotes : List (ℕ×ℕ) := [(3,34),(5,35),(3,36),(0,37)]
private def c2212g0 := absTableU 1 158 c2212g0Quotes
private theorem c2212g0OK : p67.wheel.CapTable c2212g0 :=
  DirectGrid.certified p67 1 173 158 (by decide) c2212g0Quotes (by decide +kernel)
def box2212 := c2212g0
theorem paid2212 : PrimeHeightJob row job step2212 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2212g0OK row admiss degree 218 rfl .leaf job step2212 rfl (by decide +kernel) (by decide +kernel)
def step2214 := priorityStep (30601300000000000000000041/33280000000000000000000000) (68901526666666666666666759/74880000000000000000000000) 733594518216000000 188002000000 705627559000000
private def c2214g0Quotes : List (ℕ×ℕ) := [(3,32),(1,33),(1,34),(0,35)]
private def c2214g0 := absTableU 1 152 c2214g0Quotes
private theorem c2214g0OK : p67.wheel.CapTable c2214g0 :=
  DirectGrid.certified p67 1 161 152 (by decide) c2214g0Quotes (by decide +kernel)
def box2214 := c2214g0
theorem paid2214 : PrimeHeightJob row job step2214 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2214g0OK row admiss degree 218 rfl .leaf job step2214 rfl (by decide +kernel) (by decide +kernel)
def step2216 := priorityStep (68901526666666666666666759/74880000000000000000000000) (275800513333333333333333703/299520000000000000000000000) 716999668018000000 187604000000 705130000000000
private def c2216g0Quotes : List (ℕ×ℕ) := [(3,29),(5,30),(2,31),(0,32)]
private def c2216g0 := absTableU 1 136 c2216g0Quotes
private theorem c2216g0OK : p67.wheel.CapTable c2216g0 :=
  DirectGrid.certified p67 1 150 136 (by decide) c2216g0Quotes (by decide +kernel)
def box2216 := c2216g0
theorem paid2216 : PrimeHeightJob row job step2216 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2216g0OK row admiss degree 218 rfl .leaf job step2216 rfl (by decide +kernel) (by decide +kernel)
def step2218 := priorityStep (275800513333333333333333703/299520000000000000000000000) (9199830666666666666666679/9984000000000000000000000) 705920396924000000 187208000000 704633142000000
private def c2218g0Quotes : List (ℕ×ℕ) := [(5,28),(1,29),(0,30)]
private def c2218g0 := absTableU 1 130 c2218g0Quotes
private theorem c2218g0OK : p67.wheel.CapTable c2218g0 :=
  DirectGrid.certified p67 1 139 130 (by decide) c2218g0Quotes (by decide +kernel)
def box2218 := c2218g0
theorem paid2218 : PrimeHeightJob row job step2218 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2218g0OK row admiss degree 218 rfl (.slab .leaf .leaf) job step2218 rfl (by decide +kernel) (by decide +kernel)
def step2220 := priorityStep (9199830666666666666666679/9984000000000000000000000) (276189326666666666666667037/299520000000000000000000000) 695447655269000000 186812000000 704136983000000
private def c2220g0Quotes : List (ℕ×ℕ) := [(5,26),(1,27),(0,28)]
private def c2220g0 := absTableU 1 120 c2220g0Quotes
private theorem c2220g0OK : p67.wheel.CapTable c2220g0 :=
  DirectGrid.certified p67 1 129 120 (by decide) c2220g0Quotes (by decide +kernel)
def box2220 := c2220g0
theorem paid2220 : PrimeHeightJob row job step2220 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2220g0OK row admiss degree 218 rfl .leaf job step2220 rfl (by decide +kernel) (by decide +kernel)
def step2222 := priorityStep (276189326666666666666667037/299520000000000000000000000) (34547966666666666666666713/37440000000000000000000000) 688152985999000000 186418000000 703641523000000
private def c2222g0Quotes : List (ℕ×ℕ) := [(3,24),(4,25),(0,26)]
private def c2222g0 := absTableU 1 110 c2222g0Quotes
private theorem c2222g0OK : p67.wheel.CapTable c2222g0 :=
  DirectGrid.certified p67 1 120 110 (by decide) c2222g0Quotes (by decide +kernel)
def box2222 := c2222g0
theorem paid2222 : PrimeHeightJob row job step2222 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2222g0OK row admiss degree 218 rfl .leaf job step2222 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2222
end ClosedCusp.SmallWheel217
