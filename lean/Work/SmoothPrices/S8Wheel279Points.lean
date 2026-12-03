import Caps67u10
import CapsGroup97
import RowWheel
import S8.RealRows.Funded279
import SmoothPrices.S8Wheel279
namespace ClosedCusp.Funded279.DirectPoint48
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s123_0 := job123.block.steps[0]'(by decide +kernel)
def caps123_0 : List (ℕ×ℕ) := [(19510,2883),(19800,2922),(20160,2972),(20500,3023),(20880,3074),(21340,3131),(21600,3172),(21800,3199),(21890,3210),(22200,3253),(22500,3298),(22860,3342),(23310,3397),(23340,3403),(23580,3431),(23770,3465),(23820,3469),(24020,3497),(24090,3503),(24400,3545),(24730,3591),(25090,3641),(25460,3692),(25540,3698),(25700,3724),(25890,3743),(26070,3771),(26320,3801),(26350,3806),(26600,3837),(26880,3878),(27180,3919),(27480,3962),(27790,4006),(28170,4052),(28530,4100),(28930,4156)]
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have sub : caps123_0 ⊆ Caps67u10.bounds := List.Sublist.subset ((by decide +kernel) : caps123_0.Sublist Caps67u10.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u10.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job123 s123_0 rfl (by decide +kernel) (by decide +kernel)
def s123_1 := job123.block.steps[1]'(by decide +kernel)
def caps123_1 : List (ℕ×ℕ) := [(17710,2640),(17920,2674),(18100,2696),(18370,2732),(18650,2768),(18990,2815),(19350,2864),(19570,2891),(19780,2919),(19960,2949),(20210,2982),(20250,2986),(20460,3018),(20680,3046),(21010,3090),(21150,3102),(21290,3123),(21390,3140),(21490,3153),(21690,3183),(21800,3199),(21900,3212),(22080,3236),(22150,3245),(22280,3263),(22500,3298),(22590,3306),(22810,3331),(23130,3377),(23280,3393),(23410,3412),(23540,3426),(23590,3434),(23730,3458),(23830,3472),(23900,3483),(24010,3495),(24130,3509),(24340,3538),(24570,3568),(24850,3602),(25130,3646),(25350,3679),(25380,3682),(25410,3685),(25710,3725),(26050,3768),(26480,3822),(26890,3880),(27340,3945),(27800,4005),(27910,4018)]
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := by
  have sub : caps123_1 ⊆ Caps97u10.bounds := List.Sublist.subset ((by decide +kernel) : caps123_1.Sublist Caps97u10.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u10.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job123 s123_1 rfl (by decide +kernel) (by decide +kernel)
def s123_2 := job123.block.steps[2]'(by decide +kernel)
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have src := ClosedCusp.Direct279.W0.paidJ123K2
  exact src
theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0,s123_1,s123_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s123_0_paid pe
  · exact s123_1_paid pe
  · exact s123_2_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := by
  have src := ClosedCusp.Direct279.W0.paidJ124K0
  exact src
def s124_1 := job124.block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_1 := by
  have src := ClosedCusp.Direct279.W12.paidJ124K1
  exact src
def s124_2 := job124.block.steps[2]'(by decide +kernel)
theorem s124_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_2 := by
  have src := ClosedCusp.Direct279.W12.paidJ124K2
  exact src
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0,s124_1,s124_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
  · exact s124_2_paid pe
#print axioms paid124
def s125_0 := job125.block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_0 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K0
  exact src
def s125_1 := job125.block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_1 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K1
  exact src
def s125_2 := job125.block.steps[2]'(by decide +kernel)
theorem s125_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_2 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K2
  exact src
def s125_3 := job125.block.steps[3]'(by decide +kernel)
theorem s125_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_3 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K3
  exact src
def s125_4 := job125.block.steps[4]'(by decide +kernel)
theorem s125_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_4 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K4
  exact src
def s125_5 := job125.block.steps[5]'(by decide +kernel)
theorem s125_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_5 := by
  have src := ClosedCusp.Direct279.W12.paidJ125K5
  exact src
theorem paid125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job125.block.steps, PrimeHeightJob r job125 s := by
  intro s hs
  change s∈[s125_0,s125_1,s125_2,s125_3,s125_4,s125_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
  · exact s125_2_paid pe
  · exact s125_3_paid pe
  · exact s125_4_paid pe
  · exact s125_5_paid pe
#print axioms paid125
def s126_0 := job126.block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_0 := by
  have src := ClosedCusp.Direct279.W12.paidJ126K0
  exact src
def s126_1 := job126.block.steps[1]'(by decide +kernel)
theorem s126_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_1 := by
  have src := ClosedCusp.Direct279.W12.paidJ126K1
  exact src
def s126_2 := job126.block.steps[2]'(by decide +kernel)
theorem s126_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_2 := by
  have src := ClosedCusp.Direct279.W12.paidJ126K2
  exact src
theorem paid126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job126.block.steps, PrimeHeightJob r job126 s := by
  intro s hs
  change s∈[s126_0,s126_1,s126_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s126_0_paid pe
  · exact s126_1_paid pe
  · exact s126_2_paid pe
#print axioms paid126
def s127_0 := job127.block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_0 := by
  have src := ClosedCusp.Direct279.W12.paidJ127K0
  exact src
def s127_1 := job127.block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_1 := by
  have src := ClosedCusp.Direct279.W24.paidJ127K1
  exact src
def s127_2 := job127.block.steps[2]'(by decide +kernel)
theorem s127_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_2 := by
  have src := ClosedCusp.Direct279.W24.paidJ127K2
  exact src
theorem paid127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job127.block.steps, PrimeHeightJob r job127 s := by
  intro s hs
  change s∈[s127_0,s127_1,s127_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
  · exact s127_2_paid pe
#print axioms paid127
def s128_0 := job128.block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_0 := by
  have src := ClosedCusp.Direct279.W24.paidJ128K0
  exact src
def s128_1 := job128.block.steps[1]'(by decide +kernel)
theorem s128_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_1 := by
  have src := ClosedCusp.Direct279.W24.paidJ128K1
  exact src
def s128_2 := job128.block.steps[2]'(by decide +kernel)
theorem s128_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_2 := by
  have src := ClosedCusp.Direct279.W24.paidJ128K2
  exact src
theorem paid128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job128.block.steps, PrimeHeightJob r job128 s := by
  intro s hs
  change s∈[s128_0,s128_1,s128_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s128_0_paid pe
  · exact s128_1_paid pe
  · exact s128_2_paid pe
#print axioms paid128
def s129_0 := job129.block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_0 := by
  have src := ClosedCusp.Direct279.W24.paidJ129K0
  exact src
def s129_1 := job129.block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_1 := by
  have src := ClosedCusp.Direct279.W24.paidJ129K1
  exact src
def s129_2 := job129.block.steps[2]'(by decide +kernel)
theorem s129_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_2 := by
  have src := ClosedCusp.Direct279.W24.paidJ129K2
  exact src
def s129_3 := job129.block.steps[3]'(by decide +kernel)
theorem s129_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_3 := by
  have src := ClosedCusp.Direct279.W24.paidJ129K3
  exact src
theorem paid129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job129.block.steps, PrimeHeightJob r job129 s := by
  intro s hs
  change s∈[s129_0,s129_1,s129_2,s129_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
  · exact s129_2_paid pe
  · exact s129_3_paid pe
#print axioms paid129
def s130_0 := job130.block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_0 := by
  have src := ClosedCusp.Direct279.W24.paidJ130K0
  exact src
def s130_1 := job130.block.steps[1]'(by decide +kernel)
theorem s130_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_1 := by
  have src := ClosedCusp.Direct279.W24.paidJ130K1
  exact src
def s130_2 := job130.block.steps[2]'(by decide +kernel)
theorem s130_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_2 := by
  have src := ClosedCusp.Direct279.W24.paidJ130K2
  exact src
theorem paid130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job130.block.steps, PrimeHeightJob r job130 s := by
  intro s hs
  change s∈[s130_0,s130_1,s130_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s130_0_paid pe
  · exact s130_1_paid pe
  · exact s130_2_paid pe
#print axioms paid130
end
end ClosedCusp.Funded279.DirectPoint48

namespace ClosedCusp.Funded279.DirectPoint56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s131_0 := job131.block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_0 := by
  have src := ClosedCusp.Direct279.W36.paidJ131K0
  exact src
def s131_1 := job131.block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_1 := by
  have src := ClosedCusp.Direct279.W36.paidJ131K1
  exact src
def s131_2 := job131.block.steps[2]'(by decide +kernel)
theorem s131_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_2 := by
  have src := ClosedCusp.Direct279.W36.paidJ131K2
  exact src
theorem paid131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job131.block.steps, PrimeHeightJob r job131 s := by
  intro s hs
  change s∈[s131_0,s131_1,s131_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
  · exact s131_2_paid pe
#print axioms paid131
def s132_0 := job132.block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_0 := by
  have src := ClosedCusp.Direct279.W36.paidJ132K0
  exact src
def s132_1 := job132.block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_1 := by
  have src := ClosedCusp.Direct279.W36.paidJ132K1
  exact src
def s132_2 := job132.block.steps[2]'(by decide +kernel)
theorem s132_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_2 := by
  have src := ClosedCusp.Direct279.W36.paidJ132K2
  exact src
theorem paid132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job132.block.steps, PrimeHeightJob r job132 s := by
  intro s hs
  change s∈[s132_0,s132_1,s132_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
  · exact s132_2_paid pe
#print axioms paid132
def s133_0 := job133.block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_0 := by
  have src := ClosedCusp.Direct279.W36.paidJ133K0
  exact src
def s133_1 := job133.block.steps[1]'(by decide +kernel)
theorem s133_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_1 := by
  have src := ClosedCusp.Direct279.W36.paidJ133K1
  exact src
def s133_2 := job133.block.steps[2]'(by decide +kernel)
theorem s133_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_2 := by
  have src := ClosedCusp.Direct279.W36.paidJ133K2
  exact src
theorem paid133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job133.block.steps, PrimeHeightJob r job133 s := by
  intro s hs
  change s∈[s133_0,s133_1,s133_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s133_0_paid pe
  · exact s133_1_paid pe
  · exact s133_2_paid pe
#print axioms paid133
def s134_0 := job134.block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_0 := by
  have src := ClosedCusp.Direct279.W36.paidJ134K0
  exact src
def s134_1 := job134.block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_1 := by
  have src := ClosedCusp.Direct279.W36.paidJ134K1
  exact src
def s134_2 := job134.block.steps[2]'(by decide +kernel)
theorem s134_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_2 := by
  have src := ClosedCusp.Direct279.W36.paidJ134K2
  exact src
def s134_3 := job134.block.steps[3]'(by decide +kernel)
theorem s134_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_3 := by
  have src := ClosedCusp.Direct279.W48.paidJ134K3
  exact src
theorem paid134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job134.block.steps, PrimeHeightJob r job134 s := by
  intro s hs
  change s∈[s134_0,s134_1,s134_2,s134_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
  · exact s134_2_paid pe
  · exact s134_3_paid pe
#print axioms paid134
def s135_0 := job135.block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_0 := by
  have src := ClosedCusp.Direct279.W48.paidJ135K0
  exact src
def s135_1 := job135.block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_1 := by
  have src := ClosedCusp.Direct279.W48.paidJ135K1
  exact src
def s135_2 := job135.block.steps[2]'(by decide +kernel)
theorem s135_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_2 := by
  have src := ClosedCusp.Direct279.W48.paidJ135K2
  exact src
theorem paid135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job135.block.steps, PrimeHeightJob r job135 s := by
  intro s hs
  change s∈[s135_0,s135_1,s135_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
  · exact s135_2_paid pe
#print axioms paid135
def s136_0 := job136.block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_0 := by
  have src := ClosedCusp.Direct279.W48.paidJ136K0
  exact src
def s136_1 := job136.block.steps[1]'(by decide +kernel)
theorem s136_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_1 := by
  have src := ClosedCusp.Direct279.W48.paidJ136K1
  exact src
def s136_2 := job136.block.steps[2]'(by decide +kernel)
theorem s136_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_2 := by
  have src := ClosedCusp.Direct279.W48.paidJ136K2
  exact src
theorem paid136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job136.block.steps, PrimeHeightJob r job136 s := by
  intro s hs
  change s∈[s136_0,s136_1,s136_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s136_0_paid pe
  · exact s136_1_paid pe
  · exact s136_2_paid pe
#print axioms paid136
def s137_0 := job137.block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_0 := by
  have src := ClosedCusp.Direct279.W48.paidJ137K0
  exact src
def s137_1 := job137.block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_1 := by
  have src := ClosedCusp.Direct279.W48.paidJ137K1
  exact src
def s137_2 := job137.block.steps[2]'(by decide +kernel)
theorem s137_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_2 := by
  have src := ClosedCusp.Direct279.W48.paidJ137K2
  exact src
theorem paid137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job137.block.steps, PrimeHeightJob r job137 s := by
  intro s hs
  change s∈[s137_0,s137_1,s137_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
  · exact s137_2_paid pe
#print axioms paid137
def s138_0 := job138.block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_0 := by
  have src := ClosedCusp.Direct279.W48.paidJ138K0
  exact src
def s138_1 := job138.block.steps[1]'(by decide +kernel)
theorem s138_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_1 := by
  have src := ClosedCusp.Direct279.W48.paidJ138K1
  exact src
def s138_2 := job138.block.steps[2]'(by decide +kernel)
theorem s138_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_2 := by
  have src := ClosedCusp.Direct279.W60.paidJ138K2
  exact src
theorem paid138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job138.block.steps, PrimeHeightJob r job138 s := by
  intro s hs
  change s∈[s138_0,s138_1,s138_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s138_0_paid pe
  · exact s138_1_paid pe
  · exact s138_2_paid pe
#print axioms paid138
end
end ClosedCusp.Funded279.DirectPoint56

namespace ClosedCusp.Funded279.DirectPoint64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s139_0 := job139.block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_0 := by
  have src := ClosedCusp.Direct279.W60.paidJ139K0
  exact src
def s139_1 := job139.block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_1 := by
  have src := ClosedCusp.Direct279.W60.paidJ139K1
  exact src
def s139_2 := job139.block.steps[2]'(by decide +kernel)
theorem s139_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_2 := by
  have src := ClosedCusp.Direct279.W60.paidJ139K2
  exact src
def s139_3 := job139.block.steps[3]'(by decide +kernel)
theorem s139_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_3 := by
  have src := ClosedCusp.Direct279.W60.paidJ139K3
  exact src
theorem paid139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job139.block.steps, PrimeHeightJob r job139 s := by
  intro s hs
  change s∈[s139_0,s139_1,s139_2,s139_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
  · exact s139_2_paid pe
  · exact s139_3_paid pe
#print axioms paid139
def s140_0 := job140.block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_0 := by
  have src := ClosedCusp.Direct279.W60.paidJ140K0
  exact src
def s140_1 := job140.block.steps[1]'(by decide +kernel)
theorem s140_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_1 := by
  have src := ClosedCusp.Direct279.W60.paidJ140K1
  exact src
def s140_2 := job140.block.steps[2]'(by decide +kernel)
theorem s140_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_2 := by
  have src := ClosedCusp.Direct279.W60.paidJ140K2
  exact src
theorem paid140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job140.block.steps, PrimeHeightJob r job140 s := by
  intro s hs
  change s∈[s140_0,s140_1,s140_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s140_0_paid pe
  · exact s140_1_paid pe
  · exact s140_2_paid pe
#print axioms paid140
def s141_0 := job141.block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_0 := by
  have src := ClosedCusp.Direct279.W60.paidJ141K0
  exact src
def s141_1 := job141.block.steps[1]'(by decide +kernel)
theorem s141_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_1 := by
  have src := ClosedCusp.Direct279.W60.paidJ141K1
  exact src
def s141_2 := job141.block.steps[2]'(by decide +kernel)
theorem s141_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_2 := by
  have src := ClosedCusp.Direct279.W60.paidJ141K2
  exact src
theorem paid141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job141.block.steps, PrimeHeightJob r job141 s := by
  intro s hs
  change s∈[s141_0,s141_1,s141_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s141_0_paid pe
  · exact s141_1_paid pe
  · exact s141_2_paid pe
#print axioms paid141
def s142_0 := job142.block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_0 := by
  have src := ClosedCusp.Direct279.W60.paidJ142K0
  exact src
def s142_1 := job142.block.steps[1]'(by decide +kernel)
theorem s142_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_1 := by
  have src := ClosedCusp.Direct279.W72.paidJ142K1
  exact src
def s142_2 := job142.block.steps[2]'(by decide +kernel)
theorem s142_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_2 := by
  have src := ClosedCusp.Direct279.W72.paidJ142K2
  exact src
theorem paid142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job142.block.steps, PrimeHeightJob r job142 s := by
  intro s hs
  change s∈[s142_0,s142_1,s142_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s142_0_paid pe
  · exact s142_1_paid pe
  · exact s142_2_paid pe
#print axioms paid142
def s143_0 := job143.block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_0 := by
  have src := ClosedCusp.Direct279.W72.paidJ143K0
  exact src
def s143_1 := job143.block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_1 := by
  have src := ClosedCusp.Direct279.W72.paidJ143K1
  exact src
def s143_2 := job143.block.steps[2]'(by decide +kernel)
theorem s143_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_2 := by
  have src := ClosedCusp.Direct279.W72.paidJ143K2
  exact src
theorem paid143 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job143.block.steps, PrimeHeightJob r job143 s := by
  intro s hs
  change s∈[s143_0,s143_1,s143_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s143_0_paid pe
  · exact s143_1_paid pe
  · exact s143_2_paid pe
#print axioms paid143
def s144_0 := job144.block.steps[0]'(by decide +kernel)
theorem s144_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_0 := by
  have src := ClosedCusp.Direct279.W72.paidJ144K0
  exact src
def s144_1 := job144.block.steps[1]'(by decide +kernel)
theorem s144_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_1 := by
  have src := ClosedCusp.Direct279.W72.paidJ144K1
  exact src
def s144_2 := job144.block.steps[2]'(by decide +kernel)
theorem s144_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_2 := by
  have src := ClosedCusp.Direct279.W72.paidJ144K2
  exact src
def s144_3 := job144.block.steps[3]'(by decide +kernel)
theorem s144_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_3 := by
  have src := ClosedCusp.Direct279.W72.paidJ144K3
  exact src
theorem paid144 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job144.block.steps, PrimeHeightJob r job144 s := by
  intro s hs
  change s∈[s144_0,s144_1,s144_2,s144_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s144_0_paid pe
  · exact s144_1_paid pe
  · exact s144_2_paid pe
  · exact s144_3_paid pe
#print axioms paid144
def s145_0 := job145.block.steps[0]'(by decide +kernel)
theorem s145_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_0 := by
  have src := ClosedCusp.Direct279.W72.paidJ145K0
  exact src
def s145_1 := job145.block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_1 := by
  have src := ClosedCusp.Direct279.W72.paidJ145K1
  exact src
def s145_2 := job145.block.steps[2]'(by decide +kernel)
theorem s145_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_2 := by
  have src := ClosedCusp.Direct279.W72.paidJ145K2
  exact src
theorem paid145 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job145.block.steps, PrimeHeightJob r job145 s := by
  intro s hs
  change s∈[s145_0,s145_1,s145_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s145_0_paid pe
  · exact s145_1_paid pe
  · exact s145_2_paid pe
#print axioms paid145
def s146_0 := job146.block.steps[0]'(by decide +kernel)
theorem s146_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_0 := by
  have src := ClosedCusp.Direct279.W84.paidJ146K0
  exact src
def s146_1 := job146.block.steps[1]'(by decide +kernel)
theorem s146_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_1 := by
  have src := ClosedCusp.Direct279.W84.paidJ146K1
  exact src
def s146_2 := job146.block.steps[2]'(by decide +kernel)
theorem s146_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_2 := by
  have src := ClosedCusp.Direct279.W84.paidJ146K2
  exact src
theorem paid146 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job146.block.steps, PrimeHeightJob r job146 s := by
  intro s hs
  change s∈[s146_0,s146_1,s146_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s146_0_paid pe
  · exact s146_1_paid pe
  · exact s146_2_paid pe
#print axioms paid146
end
end ClosedCusp.Funded279.DirectPoint64

