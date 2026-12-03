import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2256 := priorityStep (11645593333333333333333349/12480000000000000000000000) (279688646666666666666667043/299520000000000000000000000) 549410946823000000 182393000000 695324121000000
private def c2256g0Quotes : List (ℕ×ℕ) := [(1,9),(0,10)]
private def c2256g0 := absTableU 1 32 c2256g0Quotes
private theorem c2256g0OK : p67.wheel.CapTable c2256g0 :=
  DirectGrid.certified p67 1 35 32 (by decide) c2256g0Quotes (by decide +kernel)
def box2256 := c2256g0
theorem paid2256 : PrimeHeightJob row job step2256 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2256g0OK row admiss degree 217 rfl .leaf job step2256 rfl (by decide +kernel) (by decide +kernel)
def step2258 := priorityStep (279688646666666666666667043/299520000000000000000000000) (27988305333333333333333371/29952000000000000000000000) 505458151078000000 182013000000 694840982000000
private def c2258g0Quotes : List (ℕ×ℕ) := [(1,8),(0,9)]
private def c2258g0 := absTableU 1 30 c2258g0Quotes
private theorem c2258g0OK : p67.wheel.CapTable c2258g0 :=
  DirectGrid.certified p67 1 33 30 (by decide) c2258g0Quotes (by decide +kernel)
def box2258 := c2258g0
theorem paid2258 : PrimeHeightJob row job step2258 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2258g0OK row admiss degree 217 rfl .leaf job step2258 rfl (by decide +kernel) (by decide +kernel)
def step2260 := priorityStep (27988305333333333333333371/29952000000000000000000000) (7181473333333333333333343/7680000000000000000000000) 483794913396000000 181634000000 694358513000000
private def c2260g0Quotes : List (ℕ×ℕ) := [(0,8)]
private def c2260g0 := absTableU 1 29 c2260g0Quotes
private theorem c2260g0OK : p67.wheel.CapTable c2260g0 :=
  DirectGrid.certified p67 1 30 29 (by decide) c2260g0Quotes (by decide +kernel)
def box2260 := c2260g0
theorem paid2260 : PrimeHeightJob row job step2260 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2260g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2260 rfl (by decide +kernel) (by decide +kernel)
def step2262 := priorityStep (7181473333333333333333343/7680000000000000000000000) (70067966666666666666666761/74880000000000000000000000) 473338800340000000 181256000000 693876714000000
private def c2262g0Quotes : List (ℕ×ℕ) := [(0,7),(0,8)]
private def c2262g0 := absTableU 1 26 c2262g0Quotes
private theorem c2262g0OK : p67.wheel.CapTable c2262g0 :=
  DirectGrid.certified p67 1 28 26 (by decide) c2262g0Quotes (by decide +kernel)
def box2262 := c2262g0
theorem paid2262 : PrimeHeightJob row job step2262 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2262g0OK row admiss degree 217 rfl .leaf job step2262 rfl (by decide +kernel) (by decide +kernel)
def step2264 := priorityStep (70067966666666666666666761/74880000000000000000000000) (280466273333333333333333711/299520000000000000000000000) 445244999260000000 180879000000 693395583000000
private def c2264g0Quotes : List (ℕ×ℕ) := [(0,7)]
private def c2264g0 := absTableU 1 26 c2264g0Quotes
private theorem c2264g0OK : p67.wheel.CapTable c2264g0 :=
  DirectGrid.certified p67 1 27 26 (by decide) c2264g0Quotes (by decide +kernel)
def box2264 := c2264g0
theorem paid2264 : PrimeHeightJob row job step2264 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2264g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2264 rfl (by decide +kernel) (by decide +kernel)
def step2266 := priorityStep (280466273333333333333333711/299520000000000000000000000) (15592260000000000000000021/16640000000000000000000000) 454971076318000000 180503000000 692915118000000
private def c2266g0Quotes : List (ℕ×ℕ) := [(0,7)]
private def c2266g0 := absTableU 1 24 c2266g0Quotes
private theorem c2266g0OK : p67.wheel.CapTable c2266g0 :=
  DirectGrid.certified p67 1 25 24 (by decide) c2266g0Quotes (by decide +kernel)
def box2266 := c2266g0
theorem paid2266 : PrimeHeightJob row job step2266 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2266g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2266 rfl (by decide +kernel) (by decide +kernel)
def step2268 := priorityStep (15592260000000000000000021/16640000000000000000000000) (56171017333333333333333409/59904000000000000000000000) 460973668286000000 180128000000 692435319000000
private def c2268g0Quotes : List (ℕ×ℕ) := [(1,6),(0,7)]
private def c2268g0 := absTableU 1 20 c2268g0Quotes
private theorem c2268g0OK : p67.wheel.CapTable c2268g0 :=
  DirectGrid.certified p67 1 23 20 (by decide) c2268g0Quotes (by decide +kernel)
def box2268 := c2268g0
theorem paid2268 : PrimeHeightJob row job step2268 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2268g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2268 rfl (by decide +kernel) (by decide +kernel)
def step2270 := priorityStep (56171017333333333333333409/59904000000000000000000000) (17565593333333333333333357/18720000000000000000000000) 435866224480000000 179755000000 691956184000000
private def c2270g0Quotes : List (ℕ×ℕ) := [(0,6),(0,7)]
private def c2270g0 := absTableU 1 20 c2270g0Quotes
private theorem c2270g0OK : p67.wheel.CapTable c2270g0 :=
  DirectGrid.certified p67 1 22 20 (by decide) c2270g0Quotes (by decide +kernel)
def box2270 := c2270g0
theorem paid2270 : PrimeHeightJob row job step2270 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2270g0OK row admiss degree 217 rfl .leaf job step2270 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2270
end ClosedCusp.SmallWheel216
