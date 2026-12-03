import S8.RealRows.Common272Plan
import S8.RealRows.Linked272Block0
import RowWheel
import S8.RealRows.Linked272Block1
import CapsGroup113
import CapsGroup109
import S8.RealRows.CommonWheel272All
import CapsGroup97
import Caps67u1
import CapsGroup127
namespace ClosedCusp.Common272.Collected.Point48
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s110_0 := job110.block.steps[0]'(by decide +kernel)
theorem s110_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_0 :=
  pointPaid context.row job110 s110_0 ⟨(2229/41600),(5/16),(233530744679027803/250000000000000000),(2673),(1)⟩ ⟨(2229/41600),(613/400),(35639031671029009/125000000000000000),(15589711628481741217/1000000000000000000),(24914478845596299/50000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s110_1 := job110.block.steps[1]'(by decide +kernel)
theorem s110_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_1 :=
  pointPaid context.row job110 s110_1 ⟨(277/5200),(5/16),(233530744679027803/250000000000000000),(2557),(1)⟩ ⟨(277/5200),(613/400),(57527664962316453/200000000000000000),(15666033172080165861/1000000000000000000),(126904392553515907/250000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s110_2 := job110.block.steps[2]'(by decide +kernel)
theorem s110_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_2 := Block110.K2.paid
def s110_3 := job110.block.steps[3]'(by decide +kernel)
theorem s110_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_3 := Block110.K3.paid
def s110_4 := job110.block.steps[4]'(by decide +kernel)
theorem s110_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_4 := Block110.K4.paid
def s110_5 := job110.block.steps[5]'(by decide +kernel)
theorem s110_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_5 := Block110.K5.paid
def s110_6 := job110.block.steps[6]'(by decide +kernel)
theorem s110_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_6 := Block110.K6.paid
def s110_7 := job110.block.steps[7]'(by decide +kernel)
theorem s110_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_7 := Block110.K7.paid
def s110_8 := job110.block.steps[8]'(by decide +kernel)
theorem s110_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_8 := Block110.K8.paid
def s110_9 := job110.block.steps[9]'(by decide +kernel)
theorem s110_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_9 := Block110.K9.paid
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job110.block.steps, PrimeHeightJob r job110 s := by
  intro s hs
  change s∈[s110_0,s110_1,s110_2,s110_3,s110_4,s110_5,s110_6,s110_7,s110_8,s110_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s110_0_paid pe
  · exact s110_1_paid pe
  · exact s110_2_paid pe
  · exact s110_3_paid pe
  · exact s110_4_paid pe
  · exact s110_5_paid pe
  · exact s110_6_paid pe
  · exact s110_7_paid pe
  · exact s110_8_paid pe
  · exact s110_9_paid pe
#print axioms paid110
def s111_0 := job111.block.steps[0]'(by decide +kernel)
theorem s111_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 := Block111.K0.paid
def s111_1 := job111.block.steps[1]'(by decide +kernel)
theorem s111_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 := Block111.K1.paid
def s111_2 := job111.block.steps[2]'(by decide +kernel)
theorem s111_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 := Block111.K2.paid
def s111_3 := job111.block.steps[3]'(by decide +kernel)
theorem s111_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 := Block111.K3.paid
def s111_4 := job111.block.steps[4]'(by decide +kernel)
theorem s111_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 := Block111.K4.paid
def s111_5 := job111.block.steps[5]'(by decide +kernel)
theorem s111_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_5 := Block111.K5.paid
def s111_6 := job111.block.steps[6]'(by decide +kernel)
theorem s111_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_6 := Block111.K6.paid
def s111_7 := job111.block.steps[7]'(by decide +kernel)
theorem s111_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_7 := Block111.K7.paid
def s111_8 := job111.block.steps[8]'(by decide +kernel)
theorem s111_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_8 := Block111.K8.paid
def s111_9 := job111.block.steps[9]'(by decide +kernel)
theorem s111_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_9 := Block111.K9.paid
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job111.block.steps, PrimeHeightJob r job111 s := by
  intro s hs
  change s∈[s111_0,s111_1,s111_2,s111_3,s111_4,s111_5,s111_6,s111_7,s111_8,s111_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s111_0_paid pe
  · exact s111_1_paid pe
  · exact s111_2_paid pe
  · exact s111_3_paid pe
  · exact s111_4_paid pe
  · exact s111_5_paid pe
  · exact s111_6_paid pe
  · exact s111_7_paid pe
  · exact s111_8_paid pe
  · exact s111_9_paid pe
#print axioms paid111
def s112_0 := job112.block.steps[0]'(by decide +kernel)
theorem s112_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := Block112.K0.paid
def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := Block112.K1.paid
def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := Block112.K2.paid
def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := Block112.K3.paid
def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := Block112.K4.paid
def s112_5 := job112.block.steps[5]'(by decide +kernel)
theorem s112_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_5 := Block112.K5.paid
def s112_6 := job112.block.steps[6]'(by decide +kernel)
theorem s112_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_6 := Block112.K6.paid
def s112_7 := job112.block.steps[7]'(by decide +kernel)
theorem s112_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_7 := Block112.K7.paid
def s112_8 := job112.block.steps[8]'(by decide +kernel)
theorem s112_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_8 := Block112.K8.paid
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4,s112_5,s112_6,s112_7,s112_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
  · exact s112_5_paid pe
  · exact s112_6_paid pe
  · exact s112_7_paid pe
  · exact s112_8_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
theorem s113_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 :=
  pointPaid context.row job113 s113_0 ⟨(1891/41600),(3/16),(727495707309100677/1000000000000000000),(747),(1)⟩ ⟨(1891/41600),(563/400),(133779521737622171/500000000000000000),(18129646088889374857/1000000000000000000),(79003909768097781/125000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := Block113.K1.paid
def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := Block113.K2.paid
def s113_3 := job113.block.steps[3]'(by decide +kernel)
theorem s113_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := Block113.K3.paid
def s113_4 := job113.block.steps[4]'(by decide +kernel)
theorem s113_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := Block113.K4.paid
def s113_5 := job113.block.steps[5]'(by decide +kernel)
theorem s113_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_5 := Block113.K5.paid
def s113_6 := job113.block.steps[6]'(by decide +kernel)
theorem s113_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_6 := Block113.K6.paid
def s113_7 := job113.block.steps[7]'(by decide +kernel)
theorem s113_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_7 := Block113.K7.paid
def s113_8 := job113.block.steps[8]'(by decide +kernel)
theorem s113_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_8 := Block113.K8.paid
def s113_9 := job113.block.steps[9]'(by decide +kernel)
theorem s113_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_9 := Block113.K9.paid
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2,s113_3,s113_4,s113_5,s113_6,s113_7,s113_8,s113_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
  · exact s113_3_paid pe
  · exact s113_4_paid pe
  · exact s113_5_paid pe
  · exact s113_6_paid pe
  · exact s113_7_paid pe
  · exact s113_8_paid pe
  · exact s113_9_paid pe
#print axioms paid113
def s114_0 := job114.block.steps[0]'(by decide +kernel)
theorem s114_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 := Block114.K0.paid
def s114_1 := job114.block.steps[1]'(by decide +kernel)
theorem s114_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 := Block114.K1.paid
def s114_2 := job114.block.steps[2]'(by decide +kernel)
theorem s114_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 := Block114.K2.paid
def s114_3 := job114.block.steps[3]'(by decide +kernel)
theorem s114_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 := Block114.K3.paid
def s114_4 := job114.block.steps[4]'(by decide +kernel)
theorem s114_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_4 := Block114.K4.paid
def s114_5 := job114.block.steps[5]'(by decide +kernel)
theorem s114_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_5 := Block114.K5.paid
def s114_6 := job114.block.steps[6]'(by decide +kernel)
theorem s114_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_6 := Block114.K6.paid
def s114_7 := job114.block.steps[7]'(by decide +kernel)
theorem s114_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_7 := Block114.K7.paid
def s114_8 := job114.block.steps[8]'(by decide +kernel)
theorem s114_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_8 := Block114.K8.paid
def s114_9 := job114.block.steps[9]'(by decide +kernel)
theorem s114_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_9 := Block114.K9.paid
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job114.block.steps, PrimeHeightJob r job114 s := by
  intro s hs
  change s∈[s114_0,s114_1,s114_2,s114_3,s114_4,s114_5,s114_6,s114_7,s114_8,s114_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s114_0_paid pe
  · exact s114_1_paid pe
  · exact s114_2_paid pe
  · exact s114_3_paid pe
  · exact s114_4_paid pe
  · exact s114_5_paid pe
  · exact s114_6_paid pe
  · exact s114_7_paid pe
  · exact s114_8_paid pe
  · exact s114_9_paid pe
#print axioms paid114
def s115_0 := job115.block.steps[0]'(by decide +kernel)
theorem s115_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := Block115.K0.paid
def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := Block115.K1.paid
def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := Block115.K2.paid
def s115_3 := job115.block.steps[3]'(by decide +kernel)
theorem s115_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := Block115.K3.paid
def s115_4 := job115.block.steps[4]'(by decide +kernel)
theorem s115_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := Block115.K4.paid
def s115_5 := job115.block.steps[5]'(by decide +kernel)
theorem s115_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_5 := Block115.K5.paid
def s115_6 := job115.block.steps[6]'(by decide +kernel)
theorem s115_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_6 := Block115.K6.paid
def s115_7 := job115.block.steps[7]'(by decide +kernel)
theorem s115_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_7 := Block115.K7.paid
def s115_8 := job115.block.steps[8]'(by decide +kernel)
theorem s115_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_8 := Block115.K8.paid
def s115_9 := job115.block.steps[9]'(by decide +kernel)
theorem s115_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_9 := Block115.K9.paid
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2,s115_3,s115_4,s115_5,s115_6,s115_7,s115_8,s115_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
  · exact s115_5_paid pe
  · exact s115_6_paid pe
  · exact s115_7_paid pe
  · exact s115_8_paid pe
  · exact s115_9_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := Block116.K0.paid
def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := Block116.K1.paid
def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := Block116.K2.paid
theorem paid116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job116.block.steps, PrimeHeightJob r job116 s := by
  intro s hs
  change s∈[s116_0,s116_1,s116_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
#print axioms paid116
def s117_0 := job117.block.steps[0]'(by decide +kernel)
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := Block117.K0.paid
def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := Block117.K1.paid
def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := Block117.K2.paid
theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
#print axioms paid117
end
end ClosedCusp.Common272.Collected.Point48
namespace ClosedCusp.Common272.Collected.Point56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s118_0 := job118.block.steps[0]'(by decide +kernel)
def caps118_0 : List (ℕ×ℕ) := [(40640,5670),(41160,5737),(41740,5811),(42350,5890),(42960,5967),(43250,6011),(43720,6062),(44260,6133),(44310,6140),(44820,6208),(45400,6282),(46070,6364),(46570,6422),(46840,6459),(47040,6487),(47320,6526),(47520,6550),(48130,6622),(48680,6702),(49230,6765),(49310,6777),(49450,6798),(49740,6837),(50030,6872),(50090,6882),(50440,6925),(50670,6955),(50870,6978),(51420,7044),(52000,7120),(52500,7175),(52800,7215),(53500,7311),(53930,7367)]
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := by
  have sub : caps118_0 ⊆ Caps113u10.bounds := List.Sublist.subset ((by decide +kernel) : caps118_0.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job118 s118_0 rfl (by decide +kernel) (by decide +kernel)
def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := Block118.K1.paid
def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := Block118.K2.paid
theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
#print axioms paid118
def s119_0 := job119.block.steps[0]'(by decide +kernel)
def caps119_0 : List (ℕ×ℕ) := [(33970,4802),(34270,4844),(34650,4889),(35050,4942),(35440,5000),(35830,5056),(36070,5086),(36300,5112),(36470,5140),(36590,5146),(36930,5187),(37240,5231),(37630,5278),(38030,5335),(38480,5389),(38710,5418),(38890,5443),(38950,5453),(39220,5486),(39530,5524),(39840,5568),(40200,5613),(40600,5664),(40970,5706),(41040,5717),(41130,5732),(41290,5756),(41440,5773),(41530,5781),(41740,5811),(42030,5844),(42270,5883),(42510,5913),(42840,5951),(43170,5997),(43580,6043),(43980,6096),(44210,6128)]
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := by
  have sub : caps119_0 ⊆ Caps113u10.bounds := List.Sublist.subset ((by decide +kernel) : caps119_0.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job119 s119_0 rfl (by decide +kernel) (by decide +kernel)
def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := Block119.K1.paid
def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := Block119.K2.paid
def s119_3 := job119.block.steps[3]'(by decide +kernel)
def caps119_3 : List (ℕ×ℕ) := [(28470,4092),(28670,4120),(28910,4150),(29120,4179),(29340,4208),(29610,4240),(29830,4268),(30040,4295),(30290,4330),(30510,4359),(30780,4389),(31000,4421),(31230,4449),(31500,4484),(31690,4516),(32010,4549),(32220,4579),(32500,4615),(32700,4645),(33000,4681),(33010,4684),(33240,4712),(33550,4752),(33760,4778),(34060,4813),(34270,4844),(34600,4881),(34810,4910),(35130,4953),(35160,4957),(35350,4985),(35580,5020),(35720,5037),(35830,5056),(36050,5082),(36290,5111)]
theorem s119_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := by
  have sub : caps119_3 ⊆ Caps113u10.bounds := List.Sublist.subset ((by decide +kernel) : caps119_3.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_3 rfl (by decide +kernel) (by decide +kernel)
theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2,s119_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
  · exact s119_3_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
theorem s120_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := Block120.K0.paid
def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := Block120.K1.paid
def s120_2 := job120.block.steps[2]'(by decide +kernel)
def caps120_2 : List (ℕ×ℕ) := [(23430,3415),(23610,3440),(23870,3476),(24130,3509),(24390,3541),(24660,3578),(24880,3609),(24900,3614),(25050,3638),(25140,3649),(25250,3665),(25440,3689),(25590,3709),(25690,3721),(25770,3731),(25890,3743),(25970,3759),(26100,3776),(26340,3803),(26440,3814),(26610,3837),(26740,3855),(26810,3864),(27000,3894),(27200,3920),(27220,3925),(27330,3942),(27450,3956),(27480,3960),(27590,3973),(27620,3978),(27780,4001),(27990,4025),(28020,4032),(28150,4045),(28240,4056),(28320,4067),(28440,4087),(28580,4106),(28750,4128),(28830,4143),(28920,4152),(29010,4164),(29050,4173),(29160,4180),(29280,4196),(29340,4208),(29390,4216),(29480,4228),(29680,4245),(29850,4272),(30050,4296),(30220,4319),(30280,4329)]
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := by
  have sub : caps120_2 ⊆ Caps109u10.bounds := List.Sublist.subset ((by decide +kernel) : caps120_2.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job120 s120_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0,s120_1,s120_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
theorem s121_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := Block121.K0.paid
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := Block121.K1.paid
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have src := CommonWheel272All.paid (121,2) (by decide +kernel) ActualS8Row272.job121 (ActualS8Row272.job121.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1,s121_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
#print axioms paid121
def s122_0 := job122.block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := by
  have src := CommonWheel272All.paid (122,0) (by decide +kernel) ActualS8Row272.job122 (ActualS8Row272.job122.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := Block122.K1.paid
def s122_2 := job122.block.steps[2]'(by decide +kernel)
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have src := CommonWheel272All.paid (122,2) (by decide +kernel) ActualS8Row272.job122 (ActualS8Row272.job122.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1,s122_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
  · exact s122_2_paid pe
#print axioms paid122
def s123_0 := job123.block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have src := CommonWheel272All.paid (123,0) (by decide +kernel) ActualS8Row272.job123 (ActualS8Row272.job123.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s123_1 := job123.block.steps[1]'(by decide +kernel)
theorem s123_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := Block123.K1.paid
def s123_2 := job123.block.steps[2]'(by decide +kernel)
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have src := CommonWheel272All.paid (123,2) (by decide +kernel) ActualS8Row272.job123 (ActualS8Row272.job123.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (124,0) (by decide +kernel) ActualS8Row272.job124 (ActualS8Row272.job124.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s124_1 := job124.block.steps[1]'(by decide +kernel)
theorem s124_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_1 := Block124.K1.paid
def s124_2 := job124.block.steps[2]'(by decide +kernel)
theorem s124_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_2 := Block124.K2.paid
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
  have src := CommonWheel272All.paid (125,0) (by decide +kernel) ActualS8Row272.job125 (ActualS8Row272.job125.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s125_1 := job125.block.steps[1]'(by decide +kernel)
theorem s125_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_1 := Block125.K1.paid
def s125_2 := job125.block.steps[2]'(by decide +kernel)
theorem s125_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_2 := Block125.K2.paid
def s125_3 := job125.block.steps[3]'(by decide +kernel)
theorem s125_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_3 := Block125.K3.paid
def s125_4 := job125.block.steps[4]'(by decide +kernel)
theorem s125_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_4 := by
  have src := CommonWheel272All.paid (125,4) (by decide +kernel) ActualS8Row272.job125 (ActualS8Row272.job125.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s125_5 := job125.block.steps[5]'(by decide +kernel)
theorem s125_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_5 := by
  have src := CommonWheel272All.paid (125,5) (by decide +kernel) ActualS8Row272.job125 (ActualS8Row272.job125.block.steps[5]'(by decide +kernel)) rfl rfl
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
end
end ClosedCusp.Common272.Collected.Point56
namespace ClosedCusp.Common272.Collected.Point64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s126_0 := job126.block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_0 := by
  have src := CommonWheel272All.paid (126,0) (by decide +kernel) ActualS8Row272.job126 (ActualS8Row272.job126.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s126_1 := job126.block.steps[1]'(by decide +kernel)
theorem s126_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_1 := Block126.K1.paid
def s126_2 := job126.block.steps[2]'(by decide +kernel)
theorem s126_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_2 := by
  have src := CommonWheel272All.paid (126,2) (by decide +kernel) ActualS8Row272.job126 (ActualS8Row272.job126.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (127,0) (by decide +kernel) ActualS8Row272.job127 (ActualS8Row272.job127.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s127_1 := job127.block.steps[1]'(by decide +kernel)
theorem s127_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_1 := Block127.K1.paid
def s127_2 := job127.block.steps[2]'(by decide +kernel)
theorem s127_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_2 := by
  have src := CommonWheel272All.paid (127,2) (by decide +kernel) ActualS8Row272.job127 (ActualS8Row272.job127.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (128,0) (by decide +kernel) ActualS8Row272.job128 (ActualS8Row272.job128.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s128_1 := job128.block.steps[1]'(by decide +kernel)
theorem s128_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_1 := by
  have src := CommonWheel272All.paid (128,1) (by decide +kernel) ActualS8Row272.job128 (ActualS8Row272.job128.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s128_2 := job128.block.steps[2]'(by decide +kernel)
theorem s128_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_2 := by
  have src := CommonWheel272All.paid (128,2) (by decide +kernel) ActualS8Row272.job128 (ActualS8Row272.job128.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (129,0) (by decide +kernel) ActualS8Row272.job129 (ActualS8Row272.job129.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s129_1 := job129.block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_1 := by
  have src := CommonWheel272All.paid (129,1) (by decide +kernel) ActualS8Row272.job129 (ActualS8Row272.job129.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s129_2 := job129.block.steps[2]'(by decide +kernel)
theorem s129_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_2 := by
  have src := CommonWheel272All.paid (129,2) (by decide +kernel) ActualS8Row272.job129 (ActualS8Row272.job129.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s129_3 := job129.block.steps[3]'(by decide +kernel)
theorem s129_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_3 := by
  have src := CommonWheel272All.paid (129,3) (by decide +kernel) ActualS8Row272.job129 (ActualS8Row272.job129.block.steps[3]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (130,0) (by decide +kernel) ActualS8Row272.job130 (ActualS8Row272.job130.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s130_1 := job130.block.steps[1]'(by decide +kernel)
theorem s130_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_1 := by
  have src := CommonWheel272All.paid (130,1) (by decide +kernel) ActualS8Row272.job130 (ActualS8Row272.job130.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s130_2 := job130.block.steps[2]'(by decide +kernel)
theorem s130_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_2 := by
  have src := CommonWheel272All.paid (130,2) (by decide +kernel) ActualS8Row272.job130 (ActualS8Row272.job130.block.steps[2]'(by decide +kernel)) rfl rfl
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
def s131_0 := job131.block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_0 := by
  have src := CommonWheel272All.paid (131,0) (by decide +kernel) ActualS8Row272.job131 (ActualS8Row272.job131.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s131_1 := job131.block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_1 := by
  have src := CommonWheel272All.paid (131,1) (by decide +kernel) ActualS8Row272.job131 (ActualS8Row272.job131.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s131_2 := job131.block.steps[2]'(by decide +kernel)
theorem s131_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_2 := by
  have src := CommonWheel272All.paid (131,2) (by decide +kernel) ActualS8Row272.job131 (ActualS8Row272.job131.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (132,0) (by decide +kernel) ActualS8Row272.job132 (ActualS8Row272.job132.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s132_1 := job132.block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_1 := by
  have src := CommonWheel272All.paid (132,1) (by decide +kernel) ActualS8Row272.job132 (ActualS8Row272.job132.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s132_2 := job132.block.steps[2]'(by decide +kernel)
theorem s132_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_2 := by
  have src := CommonWheel272All.paid (132,2) (by decide +kernel) ActualS8Row272.job132 (ActualS8Row272.job132.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (133,0) (by decide +kernel) ActualS8Row272.job133 (ActualS8Row272.job133.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s133_1 := job133.block.steps[1]'(by decide +kernel)
def caps133_1 : List (ℕ×ℕ) := [(1696,297),(1734,303),(1772,310),(1806,315),(1816,317),(1830,321),(1832,322),(1854,324),(1866,325),(1876,327),(1896,331),(1898,332),(1922,334),(1932,335),(1940,337),(1951,339),(1962,341),(1966,342),(1988,345),(1994,347),(2004,349),(2020,352),(2036,355),(2060,357),(2086,361),(2100,362),(2148,369),(2194,377)]
theorem s133_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_1 := by
  have sub : caps133_1 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps133_1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job133 s133_1 rfl (by decide +kernel) (by decide +kernel)
def s133_2 := job133.block.steps[2]'(by decide +kernel)
def caps133_2 : List (ℕ×ℕ) := [(1552,275),(1568,278),(1584,281),(1606,284),(1630,287),(1672,292),(1692,296),(1706,299),(1726,301),(1750,305),(1770,309),(1784,313),(1806,315),(1824,319),(1832,322),(1854,324),(1882,328),(1902,333),(1936,336),(1966,342),(1994,347)]
theorem s133_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_2 := by
  have sub : caps133_2 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps133_2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab .leaf .leaf) job133 s133_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job133.block.steps, PrimeHeightJob r job133 s := by
  intro s hs
  change s∈[s133_0,s133_1,s133_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s133_0_paid pe
  · exact s133_1_paid pe
  · exact s133_2_paid pe
#print axioms paid133
end
end ClosedCusp.Common272.Collected.Point64
namespace ClosedCusp.Common272.Collected.Point80
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s142_0 := job142.block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_0 := by
  have src := CommonWheel272All.paid (142,0) (by decide +kernel) ActualS8Row272.job142 (ActualS8Row272.job142.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s142_1 := job142.block.steps[1]'(by decide +kernel)
theorem s142_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_1 := by
  have src := CommonWheel272All.paid (142,1) (by decide +kernel) ActualS8Row272.job142 (ActualS8Row272.job142.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s142_2 := job142.block.steps[2]'(by decide +kernel)
theorem s142_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_2 := by
  have src := CommonWheel272All.paid (142,2) (by decide +kernel) ActualS8Row272.job142 (ActualS8Row272.job142.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (143,0) (by decide +kernel) ActualS8Row272.job143 (ActualS8Row272.job143.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s143_1 := job143.block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_1 := by
  have src := CommonWheel272All.paid (143,1) (by decide +kernel) ActualS8Row272.job143 (ActualS8Row272.job143.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s143_2 := job143.block.steps[2]'(by decide +kernel)
theorem s143_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_2 := by
  have src := CommonWheel272All.paid (143,2) (by decide +kernel) ActualS8Row272.job143 (ActualS8Row272.job143.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (144,0) (by decide +kernel) ActualS8Row272.job144 (ActualS8Row272.job144.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s144_1 := job144.block.steps[1]'(by decide +kernel)
theorem s144_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_1 := by
  have src := CommonWheel272All.paid (144,1) (by decide +kernel) ActualS8Row272.job144 (ActualS8Row272.job144.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s144_2 := job144.block.steps[2]'(by decide +kernel)
theorem s144_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_2 := by
  have src := CommonWheel272All.paid (144,2) (by decide +kernel) ActualS8Row272.job144 (ActualS8Row272.job144.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s144_3 := job144.block.steps[3]'(by decide +kernel)
theorem s144_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_3 := by
  have src := CommonWheel272All.paid (144,3) (by decide +kernel) ActualS8Row272.job144 (ActualS8Row272.job144.block.steps[3]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (145,0) (by decide +kernel) ActualS8Row272.job145 (ActualS8Row272.job145.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s145_1 := job145.block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_1 := by
  have src := CommonWheel272All.paid (145,1) (by decide +kernel) ActualS8Row272.job145 (ActualS8Row272.job145.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s145_2 := job145.block.steps[2]'(by decide +kernel)
theorem s145_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_2 := by
  have src := CommonWheel272All.paid (145,2) (by decide +kernel) ActualS8Row272.job145 (ActualS8Row272.job145.block.steps[2]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel272All.paid (146,0) (by decide +kernel) ActualS8Row272.job146 (ActualS8Row272.job146.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s146_1 := job146.block.steps[1]'(by decide +kernel)
theorem s146_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_1 := by
  have src := CommonWheel272All.paid (146,1) (by decide +kernel) ActualS8Row272.job146 (ActualS8Row272.job146.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s146_2 := job146.block.steps[2]'(by decide +kernel)
theorem s146_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_2 := by
  have src := CommonWheel272All.paid (146,2) (by decide +kernel) ActualS8Row272.job146 (ActualS8Row272.job146.block.steps[2]'(by decide +kernel)) rfl rfl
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
def s147_0 := job147.block.steps[0]'(by decide +kernel)
theorem s147_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_0 := by
  have src := CommonWheel272All.paid (147,0) (by decide +kernel) ActualS8Row272.job147 (ActualS8Row272.job147.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s147_1 := job147.block.steps[1]'(by decide +kernel)
theorem s147_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_1 := by
  have src := CommonWheel272All.paid (147,1) (by decide +kernel) ActualS8Row272.job147 (ActualS8Row272.job147.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s147_2 := job147.block.steps[2]'(by decide +kernel)
theorem s147_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_2 := by
  have src := CommonWheel272All.paid (147,2) (by decide +kernel) ActualS8Row272.job147 (ActualS8Row272.job147.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
theorem paid147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job147.block.steps, PrimeHeightJob r job147 s := by
  intro s hs
  change s∈[s147_0,s147_1,s147_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s147_0_paid pe
  · exact s147_1_paid pe
  · exact s147_2_paid pe
#print axioms paid147
def s148_0 := job148.block.steps[0]'(by decide +kernel)
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_0 := by
  have src := CommonWheel272All.paid (148,0) (by decide +kernel) ActualS8Row272.job148 (ActualS8Row272.job148.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s148_1 := job148.block.steps[1]'(by decide +kernel)
theorem s148_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_1 := by
  have src := CommonWheel272All.paid (148,1) (by decide +kernel) ActualS8Row272.job148 (ActualS8Row272.job148.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s148_2 := job148.block.steps[2]'(by decide +kernel)
theorem s148_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_2 := by
  have src := CommonWheel272All.paid (148,2) (by decide +kernel) ActualS8Row272.job148 (ActualS8Row272.job148.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
theorem paid148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job148.block.steps, PrimeHeightJob r job148 s := by
  intro s hs
  change s∈[s148_0,s148_1,s148_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s148_0_paid pe
  · exact s148_1_paid pe
  · exact s148_2_paid pe
#print axioms paid148
def s149_0 := job149.block.steps[0]'(by decide +kernel)
theorem s149_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_0 := by
  have src := CommonWheel272All.paid (149,0) (by decide +kernel) ActualS8Row272.job149 (ActualS8Row272.job149.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s149_1 := job149.block.steps[1]'(by decide +kernel)
theorem s149_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_1 := Block149.K1.paid
def s149_2 := job149.block.steps[2]'(by decide +kernel)
theorem s149_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_2 := Block149.K2.paid
theorem paid149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job149.block.steps, PrimeHeightJob r job149 s := by
  intro s hs
  change s∈[s149_0,s149_1,s149_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s149_0_paid pe
  · exact s149_1_paid pe
  · exact s149_2_paid pe
#print axioms paid149
end
end ClosedCusp.Common272.Collected.Point80
namespace ClosedCusp.Common272.Collected.Point88
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s150_0 := job150.block.steps[0]'(by decide +kernel)
def caps150_0 : List (ℕ×ℕ) := [(90,21)]
theorem s150_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_0 := by
  have sub : caps150_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps150_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 279 rfl .leaf job150 s150_0 rfl (by decide +kernel) (by decide +kernel)
def s150_1 := job150.block.steps[1]'(by decide +kernel)
theorem s150_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_1 := Block150.K1.paid
def s150_2 := job150.block.steps[2]'(by decide +kernel)
theorem s150_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_2 := Block150.K2.paid
def s150_3 := job150.block.steps[3]'(by decide +kernel)
theorem s150_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_3 := Block150.K3.paid
theorem paid150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job150.block.steps, PrimeHeightJob r job150 s := by
  intro s hs
  change s∈[s150_0,s150_1,s150_2,s150_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s150_0_paid pe
  · exact s150_1_paid pe
  · exact s150_2_paid pe
  · exact s150_3_paid pe
#print axioms paid150
def s151_0 := job151.block.steps[0]'(by decide +kernel)
theorem s151_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_0 := Block151.K0.paid
def s151_1 := job151.block.steps[1]'(by decide +kernel)
theorem s151_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_1 := Block151.K1.paid
def s151_2 := job151.block.steps[2]'(by decide +kernel)
theorem s151_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_2 := Block151.K2.paid
theorem paid151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job151.block.steps, PrimeHeightJob r job151 s := by
  intro s hs
  change s∈[s151_0,s151_1,s151_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s151_0_paid pe
  · exact s151_1_paid pe
  · exact s151_2_paid pe
#print axioms paid151
def s152_0 := job152.block.steps[0]'(by decide +kernel)
theorem s152_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_0 := Block152.K0.paid
def s152_1 := job152.block.steps[1]'(by decide +kernel)
theorem s152_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_1 := Block152.K1.paid
def s152_2 := job152.block.steps[2]'(by decide +kernel)
theorem s152_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_2 := Block152.K2.paid
theorem paid152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job152.block.steps, PrimeHeightJob r job152 s := by
  intro s hs
  change s∈[s152_0,s152_1,s152_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s152_0_paid pe
  · exact s152_1_paid pe
  · exact s152_2_paid pe
#print axioms paid152
def s153_0 := job153.block.steps[0]'(by decide +kernel)
theorem s153_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_0 := Block153.K0.paid
def s153_1 := job153.block.steps[1]'(by decide +kernel)
theorem s153_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_1 := Block153.K1.paid
def s153_2 := job153.block.steps[2]'(by decide +kernel)
theorem s153_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_2 := Block153.K2.paid
theorem paid153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job153.block.steps, PrimeHeightJob r job153 s := by
  intro s hs
  change s∈[s153_0,s153_1,s153_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s153_0_paid pe
  · exact s153_1_paid pe
  · exact s153_2_paid pe
#print axioms paid153
def s154_0 := job154.block.steps[0]'(by decide +kernel)
theorem s154_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_0 := Block154.K0.paid
def s154_1 := job154.block.steps[1]'(by decide +kernel)
theorem s154_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_1 := Block154.K1.paid
def s154_2 := job154.block.steps[2]'(by decide +kernel)
theorem s154_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_2 := Block154.K2.paid
theorem paid154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job154.block.steps, PrimeHeightJob r job154 s := by
  intro s hs
  change s∈[s154_0,s154_1,s154_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
  · exact s154_2_paid pe
#print axioms paid154
def s155_0 := job155.block.steps[0]'(by decide +kernel)
theorem s155_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_0 := Block155.K0.paid
def s155_1 := job155.block.steps[1]'(by decide +kernel)
theorem s155_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_1 := Block155.K1.paid
def s155_2 := job155.block.steps[2]'(by decide +kernel)
theorem s155_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_2 := Block155.K2.paid
def s155_3 := job155.block.steps[3]'(by decide +kernel)
theorem s155_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_3 := Block155.K3.paid
theorem paid155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job155.block.steps, PrimeHeightJob r job155 s := by
  intro s hs
  change s∈[s155_0,s155_1,s155_2,s155_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s155_0_paid pe
  · exact s155_1_paid pe
  · exact s155_2_paid pe
  · exact s155_3_paid pe
#print axioms paid155
def s156_0 := job156.block.steps[0]'(by decide +kernel)
theorem s156_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_0 := Block156.K0.paid
def s156_1 := job156.block.steps[1]'(by decide +kernel)
theorem s156_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_1 := Block156.K1.paid
def s156_2 := job156.block.steps[2]'(by decide +kernel)
def caps156_2 : List (ℕ×ℕ) := [(21,7)]
theorem s156_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_2 := by
  have sub : caps156_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps156_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job156 s156_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job156.block.steps, PrimeHeightJob r job156 s := by
  intro s hs
  change s∈[s156_0,s156_1,s156_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
  · exact s156_2_paid pe
#print axioms paid156
def s157_0 := job157.block.steps[0]'(by decide +kernel)
theorem s157_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_0 := Block157.K0.paid
def s157_1 := job157.block.steps[1]'(by decide +kernel)
theorem s157_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_1 := Block157.K1.paid
def s157_2 := job157.block.steps[2]'(by decide +kernel)
theorem s157_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_2 := Block157.K2.paid
theorem paid157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job157.block.steps, PrimeHeightJob r job157 s := by
  intro s hs
  change s∈[s157_0,s157_1,s157_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s157_0_paid pe
  · exact s157_1_paid pe
  · exact s157_2_paid pe
#print axioms paid157
end
end ClosedCusp.Common272.Collected.Point88
namespace ClosedCusp.Common272.Collected.Point96
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s158_0 := job158.block.steps[0]'(by decide +kernel)
theorem s158_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_0 := Block158.K0.paid
def s158_1 := job158.block.steps[1]'(by decide +kernel)
theorem s158_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_1 := Block158.K1.paid
def s158_2 := job158.block.steps[2]'(by decide +kernel)
def caps158_2 : List (ℕ×ℕ) := [(14,5)]
theorem s158_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_2 := by
  have sub : caps158_2 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job158 s158_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job158.block.steps, PrimeHeightJob r job158 s := by
  intro s hs
  change s∈[s158_0,s158_1,s158_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s158_0_paid pe
  · exact s158_1_paid pe
  · exact s158_2_paid pe
#print axioms paid158
def s159_0 := job159.block.steps[0]'(by decide +kernel)
def caps159_0 : List (ℕ×ℕ) := [(13,5)]
theorem s159_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_0 := by
  have sub : caps159_0 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps159_0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 279 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job159 s159_0 rfl (by decide +kernel) (by decide +kernel)
def s159_1 := job159.block.steps[1]'(by decide +kernel)
theorem s159_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_1 := by
  have src := CommonWheel272All.paid (159,1) (by decide +kernel) ActualS8Row272.job159 (ActualS8Row272.job159.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s159_2 := job159.block.steps[2]'(by decide +kernel)
theorem s159_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_2 := by
  have src := CommonWheel272All.paid (159,2) (by decide +kernel) ActualS8Row272.job159 (ActualS8Row272.job159.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
theorem paid159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job159.block.steps, PrimeHeightJob r job159 s := by
  intro s hs
  change s∈[s159_0,s159_1,s159_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s159_0_paid pe
  · exact s159_1_paid pe
  · exact s159_2_paid pe
#print axioms paid159
def s160_0 := job160.block.steps[0]'(by decide +kernel)
theorem s160_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job160 s160_0 := by
  have src := CommonWheel272All.paid (160,0) (by decide +kernel) ActualS8Row272.job160 (ActualS8Row272.job160.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
theorem paid160 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job160.block.steps, PrimeHeightJob r job160 s := by
  intro s hs
  change s∈[s160_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s160_0_paid pe
#print axioms paid160
end
end ClosedCusp.Common272.Collected.Point96
