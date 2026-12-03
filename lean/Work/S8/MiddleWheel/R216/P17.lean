import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2192 := priorityStep (34159153333333333333333379/37440000000000000000000000) (273467633333333333333333699/299520000000000000000000000) 810298522253000000 195135000000 711147416000000
private def c2192g0Quotes : List (ℕ×ℕ) := [(5,62),(5,63),(5,64),(9,65),(3,66),(0,67)]
private def c2192g0 := absTableU 1 318 c2192g0Quotes
private theorem c2192g0OK : p67.wheel.CapTable c2192g0 :=
  DirectGrid.certified p67 1 351 318 (by decide) c2192g0Quotes (by decide +kernel)
def box2192 := c2192g0
theorem paid2192 : PrimeHeightJob row job step2192 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2192g0OK row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2192 rfl (by decide +kernel) (by decide +kernel)
def step2194 := priorityStep (273467633333333333333333699/299520000000000000000000000) (15203446666666666666666687/16640000000000000000000000) 808452917365000000 194719000000 710642045000000
private def c2194g0Quotes : List (ℕ×ℕ) := [(3,59),(5,60),(7,61),(5,62),(0,63),(0,64)]
private def c2194g0 := absTableU 1 300 c2194g0Quotes
private theorem c2194g0OK : p67.wheel.CapTable c2194g0 :=
  DirectGrid.certified p67 1 326 300 (by decide) c2194g0Quotes (by decide +kernel)
def box2194 := c2194g0
theorem paid2194 : PrimeHeightJob row job step2194 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2194g0OK row admiss degree 217 rfl .leaf job step2194 rfl (by decide +kernel) (by decide +kernel)
def step2196 := priorityStep (15203446666666666666666687/16640000000000000000000000) (273856446666666666666667033/299520000000000000000000000) 809904357202000000 194305000000 710137392000000
private def c2196g0Quotes : List (ℕ×ℕ) := [(9,56),(7,57),(3,58),(1,59),(0,60)]
private def c2196g0 := absTableU 1 278 c2196g0Quotes
private theorem c2196g0OK : p67.wheel.CapTable c2196g0 :=
  DirectGrid.certified p67 1 303 278 (by decide) c2196g0Quotes (by decide +kernel)
def box2196 := c2196g0
theorem paid2196 : PrimeHeightJob row job step2196 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2196g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2196 rfl (by decide +kernel) (by decide +kernel)
def step2198 := priorityStep (273856446666666666666667033/299520000000000000000000000) (2740508533333333333333337/2995200000000000000000000) 799338608908000000 193891000000 709633454000000
private def c2198g0Quotes : List (ℕ×ℕ) := [(5,52),(3,53),(1,54),(5,55),(2,56),(0,57)]
private def c2198g0 := absTableU 1 260 c2198g0Quotes
private theorem c2198g0OK : p67.wheel.CapTable c2198g0 :=
  DirectGrid.certified p67 1 282 260 (by decide) c2198g0Quotes (by decide +kernel)
def box2198 := c2198g0
theorem paid2198 : PrimeHeightJob row job step2198 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2198g0OK row admiss degree 217 rfl .leaf job step2198 rfl (by decide +kernel) (by decide +kernel)
def step2200 := priorityStep (2740508533333333333333337/2995200000000000000000000) (91415086666666666666666789/99840000000000000000000000) 789721964214000000 193479000000 709130232000000
private def c2200g0Quotes : List (ℕ×ℕ) := [(3,49),(5,50),(7,51),(0,52),(0,53)]
private def c2200g0 := absTableU 1 242 c2200g0Quotes
private theorem c2200g0OK : p67.wheel.CapTable c2200g0 :=
  DirectGrid.certified p67 1 262 242 (by decide) c2200g0Quotes (by decide +kernel)
def box2200 := c2200g0
theorem paid2200 : PrimeHeightJob row job step2200 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2200g0OK row admiss degree 217 rfl .leaf job step2200 rfl (by decide +kernel) (by decide +kernel)
def step2202 := priorityStep (91415086666666666666666789/99840000000000000000000000) (137219833333333333333333517/149760000000000000000000000) 795504905031000000 193068000000 708627722000000
private def c2202g0Quotes : List (ℕ×ℕ) := [(9,47),(1,48),(0,49),(0,50)]
private def c2202g0 := absTableU 1 230 c2202g0Quotes
private theorem c2202g0OK : p67.wheel.CapTable c2202g0 :=
  DirectGrid.certified p67 1 244 230 (by decide) c2202g0Quotes (by decide +kernel)
def box2202 := c2202g0
theorem paid2202 : PrimeHeightJob row job step2202 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2202g0OK row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2202 rfl (by decide +kernel) (by decide +kernel)
def step2204 := priorityStep (137219833333333333333333517/149760000000000000000000000) (274634073333333333333333701/299520000000000000000000000) 789672789012000000 192658000000 708125925000000
private def c2204g0Quotes : List (ℕ×ℕ) := [(3,44),(1,45),(7,46),(0,47)]
private def c2204g0 := absTableU 1 212 c2204g0Quotes
private theorem c2204g0OK : p67.wheel.CapTable c2204g0 :=
  DirectGrid.certified p67 1 227 212 (by decide) c2204g0Quotes (by decide +kernel)
def box2204 := c2204g0
theorem paid2204 : PrimeHeightJob row job step2204 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2204g0OK row admiss degree 217 rfl .leaf job step2204 rfl (by decide +kernel) (by decide +kernel)
def step2206 := priorityStep (274634073333333333333333701/299520000000000000000000000) (5725593333333333333333341/6240000000000000000000000) 771738838638000000 192249000000 707624837000000
private def c2206g0Quotes : List (ℕ×ℕ) := [(3,41),(9,42),(0,43)]
private def c2206g0 := absTableU 1 196 c2206g0Quotes
private theorem c2206g0OK : p67.wheel.CapTable c2206g0 :=
  DirectGrid.certified p67 1 211 196 (by decide) c2206g0Quotes (by decide +kernel)
def box2206 := c2206g0
theorem paid2206 : PrimeHeightJob row job step2206 :=
  RowWheel.cap_paid (domain:=p67.wheel) c2206g0OK row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2206 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2206
end ClosedCusp.SmallWheel216
