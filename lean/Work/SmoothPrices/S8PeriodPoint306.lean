import SmoothPrices.S8Period306
import S8.RealRows.Wheel306At0
import CapsGroup113
namespace K1Next.SmoothPrices.S8Row306.Point16
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open Q4 Q7 G28
open H25 H25.WheelDomain H25.WheelTables
def s125_0 := job125.block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_0 :=
  pointPaid context.row job125 s125_0 ⟨(359/10400),(3/4),(2240844535169032447/1000000000000000000),(514),(1)⟩ ⟨(359/10400),(197/100),(317857427011937733/100000000000000000),(21656255005606279033/1000000000000000000),(241138808185272697/25000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s125_1 := job125.block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_1 :=
  pointPaid context.row job125 s125_1 ⟨(11073335000000000000000023549/320830293333333333333333888000),(3/4),(2240844535169032447/1000000000000000000),(513),(1)⟩ ⟨(11073335000000000000000023549/320830293333333333333333888000),(197/100),(198922374753222829/62500000000000000),(2165841860516294697/100000000000000000),(4830074108148105231/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job125.block.steps, PrimeHeightJob r job125 s := by
  intro s hs
  change s∈[s125_0,s125_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
#print axioms paid125
def s126_0 := job126.block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_0 :=
  pointPaid context.row job126 s126_0 ⟨(130241578333333333333333611463/3849963520000000000000006656000),(7/8),(2877301338002865257/1000000000000000000),(522),(1)⟩ ⟨(130241578333333333333333611463/3849963520000000000000006656000),(419/200),(2593241716198608907/500000000000000000),(270412044334717803/12500000000000000),(1567466405805484783/100000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job126.block.steps, PrimeHeightJob r job126 s := by
  intro s hs
  change s∈[s126_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s126_0_paid pe
#print axioms paid126
def s127_0 := job127.block.steps[0]'(by decide +kernel)
theorem s127_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_0 := first127
def s127_1 := job127.block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_1 :=
  pointPaid context.row job127 s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(1),(738905609893065027/200000000000000000),(530),(1)⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(111/50),(8464930146993889653/1000000000000000000),(21607568252621066857/1000000000000000000),(25474029835608909759/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job127.block.steps, PrimeHeightJob r job127 s := by
  intro s hs
  change s∈[s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
#print axioms paid127
def s128_0 := job128.block.steps[0]'(by decide +kernel)
theorem s128_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_0 := first128
theorem paid128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job128.block.steps, PrimeHeightJob r job128 s := by
  intro s hs
  change s∈[s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s128_0_paid pe
#print axioms paid128
def s129_0 := job129.block.steps[0]'(by decide +kernel)
theorem s129_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_0 := first129
def s129_1 := job129.block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_1 := by
  have src := HighWheel.Wheel306At0.paidJ129K1
  exact src
theorem paid129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job129.block.steps, PrimeHeightJob r job129 s := by
  intro s hs
  change s∈[s129_0,s129_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
#print axioms paid129
def s130_0 := job130.block.steps[0]'(by decide +kernel)
def caps130_0 : List (ℕ×ℕ) := [(36990,5254),(43380,6092),(50160,6973),(51690,7145),(54615,7535),(58440,8009),(68940,9340),(75405,10148)]
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_0 := by
  have sub : caps130_0 ⊆ Caps113u15.bounds := List.Sublist.subset ((by decide +kernel) : caps130_0.Sublist Caps113u15.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job130 s130_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job130.block.steps, PrimeHeightJob r job130 s := by
  intro s hs
  change s∈[s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s130_0_paid pe
#print axioms paid130
def s131_0 := job131.block.steps[0]'(by decide +kernel)
def caps131_0 : List (ℕ×ℕ) := [(36780,5224),(43620,6127),(49500,6881),(59310,8114)]
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_0 := by
  have sub : caps131_0 ⊆ Caps113u15.bounds := List.Sublist.subset ((by decide +kernel) : caps131_0.Sublist Caps113u15.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u15.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job131 s131_0 rfl (by decide +kernel) (by decide +kernel)
def s131_1 := job131.block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_1 := by
  have src := HighWheel.Wheel306At0.paidJ131K1
  exact src
theorem paid131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job131.block.steps, PrimeHeightJob r job131 s := by
  intro s hs
  change s∈[s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
#print axioms paid131
def s132_0 := job132.block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_0 := by
  have src := HighWheel.Wheel306At0.paidJ132K0
  exact src
def s132_1 := job132.block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_1 := by
  have src := HighWheel.Wheel306At0.paidJ132K1
  exact src
theorem paid132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job132.block.steps, PrimeHeightJob r job132 s := by
  intro s hs
  change s∈[s132_0,s132_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
#print axioms paid132
end
end K1Next.SmoothPrices.S8Row306.Point16
