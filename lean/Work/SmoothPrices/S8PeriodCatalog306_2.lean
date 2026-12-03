import SmoothPrices.S8PeriodLift306
import S8.RealRows.Wheel306At0
import S8.RealRows.Wheel306At12
import S8.RealRows.Wheel306At24
import S8.RealRows.Wheel306At36
import Caps67u10
import RowWheel
import S8.RealRows.Funded306
namespace ClosedCusp.Funded306.PeriodPoint24
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s133_0 := job133.block.steps[0]'(by decide +kernel)
def caps133_0 : List (ℕ×ℕ) := [(14540,2199),(15890,2391),(16620,2496),(17520,2613),(18090,2693),(19140,2833),(19290,2858),(19850,2932),(20780,3056),(21890,3210),(21940,3217),(22260,3257),(22710,3319),(23630,3443),(24960,3627),(25670,3717),(25680,3718),(28030,4038),(29700,4249)]
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_0 := by
  have sub : caps133_0 ⊆ Caps67u10.bounds := List.Sublist.subset ((by decide +kernel) : caps133_0.Sublist Caps67u10.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u10.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job133 s133_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job133.block.steps, PrimeHeightJob r job133 s := by
  intro s hs
  change s∈[s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s133_0_paid pe
#print axioms paid133
def s134_0 := job134.block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_0 := by
  have src := HighWheel.Wheel306At0.paidJ134K0
  exact src
def s134_1 := job134.block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_1 := by
  have src := HighWheel.Wheel306At0.paidJ134K1
  exact src
theorem paid134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job134.block.steps, PrimeHeightJob r job134 s := by
  intro s hs
  change s∈[s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
#print axioms paid134
def s135_0 := job135.block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_0 := by
  have src := HighWheel.Wheel306At0.paidJ135K0
  exact src
def s135_1 := job135.block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_1 := by
  have src := HighWheel.Wheel306At0.paidJ135K1
  exact src
theorem paid135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job135.block.steps, PrimeHeightJob r job135 s := by
  intro s hs
  change s∈[s135_0,s135_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
#print axioms paid135
def s136_0 := job136.block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_0 := by
  have src := HighWheel.Wheel306At0.paidJ136K0
  exact src
theorem paid136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job136.block.steps, PrimeHeightJob r job136 s := by
  intro s hs
  change s∈[s136_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s136_0_paid pe
#print axioms paid136
def s137_0 := job137.block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_0 := by
  have src := HighWheel.Wheel306At0.paidJ137K0
  exact src
def s137_1 := job137.block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_1 := by
  have src := HighWheel.Wheel306At0.paidJ137K1
  exact src
theorem paid137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job137.block.steps, PrimeHeightJob r job137 s := by
  intro s hs
  change s∈[s137_0,s137_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
#print axioms paid137
def s138_0 := job138.block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_0 := by
  have src := HighWheel.Wheel306At0.paidJ138K0
  exact src
theorem paid138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job138.block.steps, PrimeHeightJob r job138 s := by
  intro s hs
  change s∈[s138_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s138_0_paid pe
#print axioms paid138
def s139_0 := job139.block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_0 := by
  have src := HighWheel.Wheel306At12.paidJ139K0
  exact src
def s139_1 := job139.block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_1 := by
  have src := HighWheel.Wheel306At12.paidJ139K1
  exact src
theorem paid139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job139.block.steps, PrimeHeightJob r job139 s := by
  intro s hs
  change s∈[s139_0,s139_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
#print axioms paid139
def s140_0 := job140.block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_0 := by
  have src := HighWheel.Wheel306At12.paidJ140K0
  exact src
theorem paid140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job140.block.steps, PrimeHeightJob r job140 s := by
  intro s hs
  change s∈[s140_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s140_0_paid pe
#print axioms paid140
end
end ClosedCusp.Funded306.PeriodPoint24

namespace ClosedCusp.Funded306.PeriodPoint32
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s141_0 := job141.block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_0 := by
  have src := HighWheel.Wheel306At12.paidJ141K0
  exact src
def s141_1 := job141.block.steps[1]'(by decide +kernel)
theorem s141_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_1 := by
  have src := HighWheel.Wheel306At12.paidJ141K1
  exact src
theorem paid141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job141.block.steps, PrimeHeightJob r job141 s := by
  intro s hs
  change s∈[s141_0,s141_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s141_0_paid pe
  · exact s141_1_paid pe
#print axioms paid141
def s142_0 := job142.block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_0 := by
  have src := HighWheel.Wheel306At12.paidJ142K0
  exact src
theorem paid142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job142.block.steps, PrimeHeightJob r job142 s := by
  intro s hs
  change s∈[s142_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s142_0_paid pe
#print axioms paid142
def s143_0 := job143.block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_0 := by
  have src := HighWheel.Wheel306At12.paidJ143K0
  exact src
def s143_1 := job143.block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_1 := by
  have src := HighWheel.Wheel306At12.paidJ143K1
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
  have src := HighWheel.Wheel306At12.paidJ144K0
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
  have src := HighWheel.Wheel306At12.paidJ145K0
  exact src
def s145_1 := job145.block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_1 := by
  have src := HighWheel.Wheel306At12.paidJ145K1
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
  have src := HighWheel.Wheel306At12.paidJ146K0
  exact src
def s146_1 := job146.block.steps[1]'(by decide +kernel)
theorem s146_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_1 := by
  have src := HighWheel.Wheel306At24.paidJ146K1
  exact src
theorem paid146 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job146.block.steps, PrimeHeightJob r job146 s := by
  intro s hs
  change s∈[s146_0,s146_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s146_0_paid pe
  · exact s146_1_paid pe
#print axioms paid146
def s147_0 := job147.block.steps[0]'(by decide +kernel)
theorem s147_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_0 := by
  have src := HighWheel.Wheel306At24.paidJ147K0
  exact src
theorem paid147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job147.block.steps, PrimeHeightJob r job147 s := by
  intro s hs
  change s∈[s147_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s147_0_paid pe
#print axioms paid147
def s148_0 := job148.block.steps[0]'(by decide +kernel)
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_0 := by
  have src := HighWheel.Wheel306At24.paidJ148K0
  exact src
def s148_1 := job148.block.steps[1]'(by decide +kernel)
theorem s148_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_1 := by
  have src := HighWheel.Wheel306At24.paidJ148K1
  exact src
theorem paid148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job148.block.steps, PrimeHeightJob r job148 s := by
  intro s hs
  change s∈[s148_0,s148_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s148_0_paid pe
  · exact s148_1_paid pe
#print axioms paid148
end
end ClosedCusp.Funded306.PeriodPoint32

namespace ClosedCusp.Funded306.PeriodPoint40
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s149_0 := job149.block.steps[0]'(by decide +kernel)
theorem s149_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_0 := by
  have src := HighWheel.Wheel306At24.paidJ149K0
  exact src
theorem paid149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job149.block.steps, PrimeHeightJob r job149 s := by
  intro s hs
  change s∈[s149_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s149_0_paid pe
#print axioms paid149
def s150_0 := job150.block.steps[0]'(by decide +kernel)
theorem s150_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_0 := by
  have src := HighWheel.Wheel306At24.paidJ150K0
  exact src
def s150_1 := job150.block.steps[1]'(by decide +kernel)
theorem s150_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_1 := by
  have src := HighWheel.Wheel306At24.paidJ150K1
  exact src
theorem paid150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job150.block.steps, PrimeHeightJob r job150 s := by
  intro s hs
  change s∈[s150_0,s150_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s150_0_paid pe
  · exact s150_1_paid pe
#print axioms paid150
def s151_0 := job151.block.steps[0]'(by decide +kernel)
theorem s151_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_0 := by
  have src := HighWheel.Wheel306At24.paidJ151K0
  exact src
theorem paid151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job151.block.steps, PrimeHeightJob r job151 s := by
  intro s hs
  change s∈[s151_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s151_0_paid pe
#print axioms paid151
def s152_0 := job152.block.steps[0]'(by decide +kernel)
theorem s152_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_0 := by
  have src := HighWheel.Wheel306At24.paidJ152K0
  exact src
def s152_1 := job152.block.steps[1]'(by decide +kernel)
theorem s152_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_1 := by
  have src := HighWheel.Wheel306At24.paidJ152K1
  exact src
theorem paid152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job152.block.steps, PrimeHeightJob r job152 s := by
  intro s hs
  change s∈[s152_0,s152_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s152_0_paid pe
  · exact s152_1_paid pe
#print axioms paid152
def s153_0 := job153.block.steps[0]'(by decide +kernel)
theorem s153_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_0 := by
  have src := HighWheel.Wheel306At24.paidJ153K0
  exact src
theorem paid153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job153.block.steps, PrimeHeightJob r job153 s := by
  intro s hs
  change s∈[s153_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s153_0_paid pe
#print axioms paid153
def s154_0 := job154.block.steps[0]'(by decide +kernel)
theorem s154_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_0 := by
  have src := HighWheel.Wheel306At24.paidJ154K0
  exact src
def s154_1 := job154.block.steps[1]'(by decide +kernel)
theorem s154_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_1 := by
  have src := HighWheel.Wheel306At36.paidJ154K1
  exact src
theorem paid154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job154.block.steps, PrimeHeightJob r job154 s := by
  intro s hs
  change s∈[s154_0,s154_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
#print axioms paid154
def s155_0 := job155.block.steps[0]'(by decide +kernel)
theorem s155_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_0 := by
  have src := HighWheel.Wheel306At36.paidJ155K0
  exact src
theorem paid155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job155.block.steps, PrimeHeightJob r job155 s := by
  intro s hs
  change s∈[s155_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s155_0_paid pe
#print axioms paid155
def s156_0 := job156.block.steps[0]'(by decide +kernel)
theorem s156_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_0 := by
  have src := HighWheel.Wheel306At36.paidJ156K0
  exact src
def s156_1 := job156.block.steps[1]'(by decide +kernel)
theorem s156_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_1 := by
  have src := HighWheel.Wheel306At36.paidJ156K1
  exact src
theorem paid156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job156.block.steps, PrimeHeightJob r job156 s := by
  intro s hs
  change s∈[s156_0,s156_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
#print axioms paid156
end
end ClosedCusp.Funded306.PeriodPoint40

namespace ClosedCusp.Funded306.PeriodOriginalGroup2
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open K1Next.SmoothPrices
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[133, 134, 135, 136, 137, 138, 139, 140],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job133=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid133 pe
  rcases listed with rfl | listed
  · have e : job134=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid134 pe
  rcases listed with rfl | listed
  · have e : job135=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid135 pe
  rcases listed with rfl | listed
  · have e : job136=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid136 pe
  rcases listed with rfl | listed
  · have e : job137=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid137 pe
  rcases listed with rfl | listed
  · have e : job138=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid138 pe
  rcases listed with rfl | listed
  · have e : job139=b := Option.some.inj atJob
    exact e ▸ PeriodPoint24.paid139 pe
  subst j
  have e : job140=b := Option.some.inj atJob
  exact e ▸ PeriodPoint24.paid140 pe
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[141, 142, 143, 144, 145, 146, 147, 148],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job141=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid141 pe
  rcases listed with rfl | listed
  · have e : job142=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid142 pe
  rcases listed with rfl | listed
  · have e : job143=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid143 pe
  rcases listed with rfl | listed
  · have e : job144=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid144 pe
  rcases listed with rfl | listed
  · have e : job145=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid145 pe
  rcases listed with rfl | listed
  · have e : job146=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid146 pe
  rcases listed with rfl | listed
  · have e : job147=b := Option.some.inj atJob
    exact e ▸ PeriodPoint32.paid147 pe
  subst j
  have e : job148=b := Option.some.inj atJob
  exact e ▸ PeriodPoint32.paid148 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[149, 150, 151, 152, 153, 154, 155, 156],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job149=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid149 pe
  rcases listed with rfl | listed
  · have e : job150=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid150 pe
  rcases listed with rfl | listed
  · have e : job151=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid151 pe
  rcases listed with rfl | listed
  · have e : job152=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid152 pe
  rcases listed with rfl | listed
  · have e : job153=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid153 pe
  rcases listed with rfl | listed
  · have e : job154=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid154 pe
  rcases listed with rfl | listed
  · have e : job155=b := Option.some.inj atJob
    exact e ▸ PeriodPoint40.paid155 pe
  subst j
  have e : job156=b := Option.some.inj atJob
  exact e ▸ PeriodPoint40.paid156 pe
def group : List (Ledger.Prices r S8Row306.plan) := [S8Row306.liftBank Point24Bank (by decide +kernel),S8Row306.liftBank Point32Bank (by decide +kernel),S8Row306.liftBank Point40Bank (by decide +kernel)]
#print axioms group
end
end ClosedCusp.Funded306.PeriodOriginalGroup2
