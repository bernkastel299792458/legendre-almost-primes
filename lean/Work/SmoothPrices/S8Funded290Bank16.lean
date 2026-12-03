import Caps67u1
import Caps67u4
import RowWheel
import S8.RealRows.Funded290
import S8.RealRows.Sparse290J128K1
import S8.RealRows.Sparse290J155K0
import S8.RealRows.Sparse290J156K0
import S8.RealRows.Sparse290J157K0
import S8.RealRows.Sparse290J158K0
import S8.RealRows.Sparse290J158K1
import S8.RealRows.Sparse290Plan
import SmoothPrices.S8Wheel290
namespace ClosedCusp.Sparse290.CondensedPoint32
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s127_0 := job127.block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ127K0
  exact src
theorem paid127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job127.block.steps, PrimeHeightJob r job127 s := by
  intro s hs
  change s∈[s127_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s127_0_paid pe
#print axioms paid127
def s128_0 := job128.block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ128K0
  exact src
def s128_1 := job128.block.steps[1]'(by decide +kernel)
theorem s128_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_1 := J128K1.paid
theorem paid128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job128.block.steps, PrimeHeightJob r job128 s := by
  intro s hs
  change s∈[s128_0,s128_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s128_0_paid pe
  · exact s128_1_paid pe
#print axioms paid128
def s129_0 := job129.block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ129K0
  exact src
def s129_1 := job129.block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ129K1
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
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ130K0
  exact src
theorem paid130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job130.block.steps, PrimeHeightJob r job130 s := by
  intro s hs
  change s∈[s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s130_0_paid pe
#print axioms paid130
def s131_0 := job131.block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ131K0
  exact src
def s131_1 := job131.block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ131K1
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
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ132K0
  exact src
def s132_1 := job132.block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At0.paidJ132K1
  exact src
theorem paid132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job132.block.steps, PrimeHeightJob r job132 s := by
  intro s hs
  change s∈[s132_0,s132_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
#print axioms paid132
def s133_0 := job133.block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ133K0
  exact src
theorem paid133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job133.block.steps, PrimeHeightJob r job133 s := by
  intro s hs
  change s∈[s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s133_0_paid pe
#print axioms paid133
def s134_0 := job134.block.steps[0]'(by decide +kernel)
def caps134_0 : List (ℕ×ℕ) := [(4048,669),(4276,699),(4324,705),(4492,734),(4500,736),(4636,753),(4728,769),(4740,771),(4772,775),(4792,778),(4968,806),(5008,813),(5024,817),(5196,842),(5236,846),(5256,848),(5312,859),(5448,880),(5500,887),(5596,897),(5608,899),(5740,917),(5756,920),(5772,923),(5824,930),(5916,943),(6040,963),(6048,965),(6060,967),(6248,992),(6348,1007),(6368,1010),(6604,1046),(6668,1055),(6972,1098)]
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_0 := by
  have sub : caps134_0 ⊆ Caps67u4.bounds := List.Sublist.subset ((by decide +kernel) : caps134_0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job134 s134_0 rfl (by decide +kernel) (by decide +kernel)
def s134_1 := job134.block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ134K1
  exact src
theorem paid134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job134.block.steps, PrimeHeightJob r job134 s := by
  intro s hs
  change s∈[s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
#print axioms paid134
end
end ClosedCusp.Sparse290.CondensedPoint32

namespace ClosedCusp.Funded290.CondensedPoint40
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s135_0 := job135.block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ135K0
  exact src
theorem paid135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job135.block.steps, PrimeHeightJob r job135 s := by
  intro s hs
  change s∈[s135_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s135_0_paid pe
#print axioms paid135
def s136_0 := job136.block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ136K0
  exact src
def s136_1 := job136.block.steps[1]'(by decide +kernel)
theorem s136_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ136K1
  exact src
theorem paid136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job136.block.steps, PrimeHeightJob r job136 s := by
  intro s hs
  change s∈[s136_0,s136_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s136_0_paid pe
  · exact s136_1_paid pe
#print axioms paid136
def s137_0 := job137.block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ137K0
  exact src
theorem paid137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job137.block.steps, PrimeHeightJob r job137 s := by
  intro s hs
  change s∈[s137_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s137_0_paid pe
#print axioms paid137
def s138_0 := job138.block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ138K0
  exact src
def s138_1 := job138.block.steps[1]'(by decide +kernel)
theorem s138_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ138K1
  exact src
theorem paid138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job138.block.steps, PrimeHeightJob r job138 s := by
  intro s hs
  change s∈[s138_0,s138_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s138_0_paid pe
  · exact s138_1_paid pe
#print axioms paid138
def s139_0 := job139.block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ139K0
  exact src
theorem paid139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job139.block.steps, PrimeHeightJob r job139 s := by
  intro s hs
  change s∈[s139_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s139_0_paid pe
#print axioms paid139
def s140_0 := job140.block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ140K0
  exact src
def s140_1 := job140.block.steps[1]'(by decide +kernel)
theorem s140_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_1 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ140K1
  exact src
theorem paid140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job140.block.steps, PrimeHeightJob r job140 s := by
  intro s hs
  change s∈[s140_0,s140_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s140_0_paid pe
  · exact s140_1_paid pe
#print axioms paid140
def s141_0 := job141.block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_0 := by
  have src := ClosedCusp.HighWheel.Wheel290At12.paidJ141K0
  exact src
theorem paid141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job141.block.steps, PrimeHeightJob r job141 s := by
  intro s hs
  change s∈[s141_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s141_0_paid pe
#print axioms paid141
def s142_0 := job142.block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ142K0
  exact src
def s142_1 := job142.block.steps[1]'(by decide +kernel)
theorem s142_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_1 := by
  have src := ClosedCusp.Condensed290.W24.paidJ142K1
  exact src
theorem paid142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job142.block.steps, PrimeHeightJob r job142 s := by
  intro s hs
  change s∈[s142_0,s142_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s142_0_paid pe
  · exact s142_1_paid pe
#print axioms paid142
end
end ClosedCusp.Funded290.CondensedPoint40

namespace ClosedCusp.Funded290.CondensedPoint48
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s143_0 := job143.block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ143K0
  exact src
def s143_1 := job143.block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_1 := by
  have src := ClosedCusp.Condensed290.W24.paidJ143K1
  exact src
theorem paid143 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job143.block.steps, PrimeHeightJob r job143 s := by
  intro s hs
  change s∈[s143_0,s143_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s143_0_paid pe
  · exact s143_1_paid pe
#print axioms paid143
def s144_0 := job144.block.steps[0]'(by decide +kernel)
theorem s144_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ144K0
  exact src
theorem paid144 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job144.block.steps, PrimeHeightJob r job144 s := by
  intro s hs
  change s∈[s144_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s144_0_paid pe
#print axioms paid144
def s145_0 := job145.block.steps[0]'(by decide +kernel)
theorem s145_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ145K0
  exact src
def s145_1 := job145.block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_1 := by
  have src := ClosedCusp.Condensed290.W24.paidJ145K1
  exact src
theorem paid145 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job145.block.steps, PrimeHeightJob r job145 s := by
  intro s hs
  change s∈[s145_0,s145_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s145_0_paid pe
  · exact s145_1_paid pe
#print axioms paid145
def s146_0 := job146.block.steps[0]'(by decide +kernel)
theorem s146_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ146K0
  exact src
theorem paid146 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job146.block.steps, PrimeHeightJob r job146 s := by
  intro s hs
  change s∈[s146_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s146_0_paid pe
#print axioms paid146
def s147_0 := job147.block.steps[0]'(by decide +kernel)
theorem s147_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ147K0
  exact src
def s147_1 := job147.block.steps[1]'(by decide +kernel)
theorem s147_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_1 := by
  have src := ClosedCusp.Condensed290.W24.paidJ147K1
  exact src
theorem paid147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job147.block.steps, PrimeHeightJob r job147 s := by
  intro s hs
  change s∈[s147_0,s147_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s147_0_paid pe
  · exact s147_1_paid pe
#print axioms paid147
def s148_0 := job148.block.steps[0]'(by decide +kernel)
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ148K0
  exact src
theorem paid148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job148.block.steps, PrimeHeightJob r job148 s := by
  intro s hs
  change s∈[s148_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s148_0_paid pe
#print axioms paid148
def s149_0 := job149.block.steps[0]'(by decide +kernel)
theorem s149_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_0 := by
  have src := ClosedCusp.Condensed290.W24.paidJ149K0
  exact src
def s149_1 := job149.block.steps[1]'(by decide +kernel)
theorem s149_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_1 := by
  have src := ClosedCusp.Condensed290.W36.paidJ149K1
  exact src
theorem paid149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job149.block.steps, PrimeHeightJob r job149 s := by
  intro s hs
  change s∈[s149_0,s149_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s149_0_paid pe
  · exact s149_1_paid pe
#print axioms paid149
def s150_0 := job150.block.steps[0]'(by decide +kernel)
theorem s150_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_0 := by
  have src := ClosedCusp.Condensed290.W36.paidJ150K0
  exact src
theorem paid150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job150.block.steps, PrimeHeightJob r job150 s := by
  intro s hs
  change s∈[s150_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s150_0_paid pe
#print axioms paid150
end
end ClosedCusp.Funded290.CondensedPoint48

namespace ClosedCusp.Sparse290.CondensedPoint56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s151_0 := job151.block.steps[0]'(by decide +kernel)
theorem s151_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_0 := by
  have src := ClosedCusp.Condensed290.W36.paidJ151K0
  exact src
def s151_1 := job151.block.steps[1]'(by decide +kernel)
theorem s151_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_1 := by
  have src := ClosedCusp.Condensed290.W36.paidJ151K1
  exact src
theorem paid151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job151.block.steps, PrimeHeightJob r job151 s := by
  intro s hs
  change s∈[s151_0,s151_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s151_0_paid pe
  · exact s151_1_paid pe
#print axioms paid151
def s152_0 := job152.block.steps[0]'(by decide +kernel)
theorem s152_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_0 := by
  have src := ClosedCusp.Condensed290.W36.paidJ152K0
  exact src
theorem paid152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job152.block.steps, PrimeHeightJob r job152 s := by
  intro s hs
  change s∈[s152_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s152_0_paid pe
#print axioms paid152
def s153_0 := job153.block.steps[0]'(by decide +kernel)
theorem s153_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_0 := by
  have src := ClosedCusp.Condensed290.W36.paidJ153K0
  exact src
def s153_1 := job153.block.steps[1]'(by decide +kernel)
def caps153_1 : List (ℕ×ℕ) := [(90,21),(100,23),(112,25)]
theorem s153_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_1 := by
  have sub : caps153_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps153_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab .leaf .leaf) job153 s153_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job153.block.steps, PrimeHeightJob r job153 s := by
  intro s hs
  change s∈[s153_0,s153_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s153_0_paid pe
  · exact s153_1_paid pe
#print axioms paid153
def s154_0 := job154.block.steps[0]'(by decide +kernel)
def caps154_0 : List (ℕ×ℕ) := [(90,21)]
theorem s154_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_0 := by
  have sub : caps154_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps154_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job154 s154_0 rfl (by decide +kernel) (by decide +kernel)
def s154_1 := job154.block.steps[1]'(by decide +kernel)
def caps154_1 : List (ℕ×ℕ) := [(90,21)]
theorem s154_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_1 := by
  have sub : caps154_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps154_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 306 rfl .leaf job154 s154_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job154.block.steps, PrimeHeightJob r job154 s := by
  intro s hs
  change s∈[s154_0,s154_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
#print axioms paid154
def s155_0 := job155.block.steps[0]'(by decide +kernel)
theorem s155_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_0 := J155K0.paid
theorem paid155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job155.block.steps, PrimeHeightJob r job155 s := by
  intro s hs
  change s∈[s155_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s155_0_paid pe
#print axioms paid155
def s156_0 := job156.block.steps[0]'(by decide +kernel)
theorem s156_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_0 := J156K0.paid
def s156_1 := job156.block.steps[1]'(by decide +kernel)
def caps156_1 : List (ℕ×ℕ) := [(90,21)]
theorem s156_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_1 := by
  have sub : caps156_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps156_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 306 rfl .leaf job156 s156_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job156.block.steps, PrimeHeightJob r job156 s := by
  intro s hs
  change s∈[s156_0,s156_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
#print axioms paid156
def s157_0 := job157.block.steps[0]'(by decide +kernel)
theorem s157_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_0 := J157K0.paid
theorem paid157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job157.block.steps, PrimeHeightJob r job157 s := by
  intro s hs
  change s∈[s157_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s157_0_paid pe
#print axioms paid157
def s158_0 := job158.block.steps[0]'(by decide +kernel)
theorem s158_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_0 := J158K0.paid
def s158_1 := job158.block.steps[1]'(by decide +kernel)
theorem s158_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_1 := J158K1.paid
theorem paid158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job158.block.steps, PrimeHeightJob r job158 s := by
  intro s hs
  change s∈[s158_0,s158_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s158_0_paid pe
  · exact s158_1_paid pe
#print axioms paid158
end
end ClosedCusp.Sparse290.CondensedPoint56

namespace ClosedCusp.Sparse290.Condensed
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[127, 128, 129, 130, 131, 132, 133, 134],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job127=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid127 pe
  rcases listed with rfl | listed
  · have e : job128=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid128 pe
  rcases listed with rfl | listed
  · have e : job129=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid129 pe
  rcases listed with rfl | listed
  · have e : job130=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid130 pe
  rcases listed with rfl | listed
  · have e : job131=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid131 pe
  rcases listed with rfl | listed
  · have e : job132=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid132 pe
  rcases listed with rfl | listed
  · have e : job133=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid133 pe
  subst j
  have e : job134=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Sparse290.CondensedPoint32.paid134 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[135, 136, 137, 138, 139, 140, 141, 142],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job135=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid135 pe
  rcases listed with rfl | listed
  · have e : job136=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid136 pe
  rcases listed with rfl | listed
  · have e : job137=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid137 pe
  rcases listed with rfl | listed
  · have e : job138=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid138 pe
  rcases listed with rfl | listed
  · have e : job139=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid139 pe
  rcases listed with rfl | listed
  · have e : job140=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid140 pe
  rcases listed with rfl | listed
  · have e : job141=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid141 pe
  subst j
  have e : job142=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Funded290.CondensedPoint40.paid142 pe
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[143, 144, 145, 146, 147, 148, 149, 150],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job143=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid143 pe
  rcases listed with rfl | listed
  · have e : job144=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid144 pe
  rcases listed with rfl | listed
  · have e : job145=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid145 pe
  rcases listed with rfl | listed
  · have e : job146=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid146 pe
  rcases listed with rfl | listed
  · have e : job147=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid147 pe
  rcases listed with rfl | listed
  · have e : job148=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid148 pe
  rcases listed with rfl | listed
  · have e : job149=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid149 pe
  subst j
  have e : job150=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Funded290.CondensedPoint48.paid150 pe
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[151, 152, 153, 154, 155, 156, 157, 158],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job151=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid151 pe
  rcases listed with rfl | listed
  · have e : job152=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid152 pe
  rcases listed with rfl | listed
  · have e : job153=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid153 pe
  rcases listed with rfl | listed
  · have e : job154=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid154 pe
  rcases listed with rfl | listed
  · have e : job155=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid155 pe
  rcases listed with rfl | listed
  · have e : job156=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid156 pe
  rcases listed with rfl | listed
  · have e : job157=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid157 pe
  subst j
  have e : job158=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Sparse290.CondensedPoint56.paid158 pe
end
end ClosedCusp.Sparse290.Condensed

