import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor00
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor01
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor02
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor03
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor04
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor05
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Cofactor06
import RowWheel
import S8.Medium293.R234Ledger
import S9High.Substep
import SmoothPrices.Restore

namespace ClosedCusp.Medium293Row234.Point0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s1_0 := job1.block.steps[0]'(by decide +kernel)
theorem s1_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_0 :=
  S8FlexTree.price_substep r job1 _ s1_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
def s1_1 := job1.block.steps[1]'(by decide +kernel)
theorem s1_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_1 :=
  S8FlexTree.price_substep r job1 _ s1_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
def s1_2 := job1.block.steps[2]'(by decide +kernel)
theorem s1_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_2 :=
  S8FlexTree.price_substep r job1 _ s1_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
def s1_3 := job1.block.steps[3]'(by decide +kernel)
theorem s1_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_3 :=
  S8FlexTree.price_substep r job1 _ s1_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
def s1_4 := job1.block.steps[4]'(by decide +kernel)
theorem s1_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_4 :=
  S8FlexTree.price_substep r job1 _ s1_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
def s1_5 := job1.block.steps[5]'(by decide +kernel)
theorem s1_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_5 :=
  S8FlexTree.price_substep r job1 _ s1_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J1K0End5MixedD2.paid pe)
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job1.block.steps, PrimeHeightJob r job1 s := by
  intro s hs
  change s∈[s1_0,s1_1,s1_2,s1_3,s1_4,s1_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1_0_paid pe
  · exact s1_1_paid pe
  · exact s1_2_paid pe
  · exact s1_3_paid pe
  · exact s1_4_paid pe
  · exact s1_5_paid pe
#print axioms paid1
def s2_0 := job2.block.steps[0]'(by decide +kernel)
theorem s2_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_0 :=
  S8FlexTree.price_substep r job2 _ s2_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_1 := job2.block.steps[1]'(by decide +kernel)
theorem s2_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_1 :=
  S8FlexTree.price_substep r job2 _ s2_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_2 := job2.block.steps[2]'(by decide +kernel)
theorem s2_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_2 :=
  S8FlexTree.price_substep r job2 _ s2_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_3 := job2.block.steps[3]'(by decide +kernel)
theorem s2_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_3 :=
  S8FlexTree.price_substep r job2 _ s2_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_4 := job2.block.steps[4]'(by decide +kernel)
theorem s2_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_4 :=
  S8FlexTree.price_substep r job2 _ s2_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_5 := job2.block.steps[5]'(by decide +kernel)
theorem s2_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_5 :=
  S8FlexTree.price_substep r job2 _ s2_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K0End5MixedD2.paid pe)
def s2_6 := job2.block.steps[6]'(by decide +kernel)
theorem s2_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_6 :=
  S8FlexTree.price_substep r job2 _ s2_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K6End8MixedD2.paid pe)
def s2_7 := job2.block.steps[7]'(by decide +kernel)
theorem s2_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_7 :=
  S8FlexTree.price_substep r job2 _ s2_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K6End8MixedD2.paid pe)
def s2_8 := job2.block.steps[8]'(by decide +kernel)
theorem s2_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_8 :=
  S8FlexTree.price_substep r job2 _ s2_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J2K6End8MixedD2.paid pe)
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job2.block.steps, PrimeHeightJob r job2 s := by
  intro s hs
  change s∈[s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s2_0_paid pe
  · exact s2_1_paid pe
  · exact s2_2_paid pe
  · exact s2_3_paid pe
  · exact s2_4_paid pe
  · exact s2_5_paid pe
  · exact s2_6_paid pe
  · exact s2_7_paid pe
  · exact s2_8_paid pe
#print axioms paid2
def s3_0 := job3.block.steps[0]'(by decide +kernel)
theorem s3_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_0 :=
  S8FlexTree.price_substep r job3 _ s3_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_1 := job3.block.steps[1]'(by decide +kernel)
theorem s3_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_1 :=
  S8FlexTree.price_substep r job3 _ s3_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_2 := job3.block.steps[2]'(by decide +kernel)
theorem s3_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_2 :=
  S8FlexTree.price_substep r job3 _ s3_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_3 := job3.block.steps[3]'(by decide +kernel)
theorem s3_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_3 :=
  S8FlexTree.price_substep r job3 _ s3_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_4 := job3.block.steps[4]'(by decide +kernel)
theorem s3_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_4 :=
  S8FlexTree.price_substep r job3 _ s3_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_5 := job3.block.steps[5]'(by decide +kernel)
theorem s3_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_5 :=
  S8FlexTree.price_substep r job3 _ s3_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K0End5MixedD2.paid pe)
def s3_6 := job3.block.steps[6]'(by decide +kernel)
theorem s3_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_6 :=
  S8FlexTree.price_substep r job3 _ s3_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K6End9MixedD2.paid pe)
def s3_7 := job3.block.steps[7]'(by decide +kernel)
theorem s3_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_7 :=
  S8FlexTree.price_substep r job3 _ s3_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K6End9MixedD2.paid pe)
def s3_8 := job3.block.steps[8]'(by decide +kernel)
theorem s3_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_8 :=
  S8FlexTree.price_substep r job3 _ s3_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K6End9MixedD2.paid pe)
def s3_9 := job3.block.steps[9]'(by decide +kernel)
theorem s3_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_9 :=
  S8FlexTree.price_substep r job3 _ s3_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J3K6End9MixedD2.paid pe)
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job3.block.steps, PrimeHeightJob r job3 s := by
  intro s hs
  change s∈[s3_0,s3_1,s3_2,s3_3,s3_4,s3_5,s3_6,s3_7,s3_8,s3_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s3_0_paid pe
  · exact s3_1_paid pe
  · exact s3_2_paid pe
  · exact s3_3_paid pe
  · exact s3_4_paid pe
  · exact s3_5_paid pe
  · exact s3_6_paid pe
  · exact s3_7_paid pe
  · exact s3_8_paid pe
  · exact s3_9_paid pe
#print axioms paid3
def s4_0 := job4.block.steps[0]'(by decide +kernel)
theorem s4_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_0 :=
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K0End5MixedD2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K6End11MixedD2.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K12End17MixedD2.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K18End23MixedD2.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K24End29MixedD2.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K30End35MixedD2.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K36End41MixedD2.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K42End47MixedD2.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K48End53MixedD2.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J4K54End59MixedD2.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
/-- plan block 4 (absolute), plan cells all; engine pair fee 0.134230532, Lean charge ≤ 0.134230532. -/
def b004_0 : PairBlock :=
  ⟨.square (11693338366666666666666686889/32083029333333333333333388800) (20592303593029713/62500000000000000) (632411882568039553/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(727/3200), (228750022027/1000000000000), (1000000000000986933/1000000000000000000), (21/50), (158/625), (166447152644877801/125000000000000000), (17615785040733/500000000000000000), 4, 22866726989187, (163357069987542589/1000000000000000000), 20, [((133033/500000), (157968730577862511/1000000000000000000)), ((292597/1000000), (253020567900635319/1000000000000000000)), ((319129/1000000), (21238733876791309/62500000000000000))]⟩,
   (727/3200), 700, (13423053163041777/100000000000000000)⟩

theorem b004_0_check : b004_0.check r 236 = true := by decide +kernel

def b004_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4726717114045589245969/10000000000000000000000), (21/50), (200000000000197386450036482037/200000000000000000000000000000), (83249714958663191179391125671/62500000000000000000000000000), (95013778936273536291443/250000000000000000000000000000)⟩
theorem b004_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((20592303593029713/62500000000000000):ℚ):ℝ)*ℓ + (((632411882568039553/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((11693338366666666666666686889/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((727/3200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3042/25) b004_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3042/25) b004_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((20592303593029713/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3042/25) b004_0_w := by decide +kernel
  have ed : ((632411882568039553/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3042/25) b004_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  LocalHeight.absolute pe context job4 s4_60 b004_0 (11693338366666666666666686889/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(20592303593029713/62500000000000000),(632411882568039553/1000000000000000000),(3683272035811969/200000000000000000),(1494186946764910593/500000000000000000),(85175817434191/62500000000000000)⟩ ⟨(11693338366666666666666686889/32083029333333333333333388800),0,(3131259226044911/10000000000000000),(1000000),(5)⟩
    b004_0_check rfl (b004_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  LocalHeight.absolute pe context job4 s4_61 b004_0 (11693338366666666666666686889/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(20592303593029713/62500000000000000),(632411882568039553/1000000000000000000),(9208229448194709/500000000000000000),(1494186946764910593/500000000000000000),(1362820384042447/1000000000000000000)⟩ ⟨(11693338366666666666666686889/32083029333333333333333388800),0,(313126761828777987/1000000000000000000),(1000000),(5)⟩
    b004_0_check rfl (b004_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job4.block.steps, PrimeHeightJob r job4 s := by
  intro s hs
  change s∈[s4_0,s4_1,s4_2,s4_3,s4_4,s4_5,s4_6,s4_7,s4_8,s4_9,s4_10,s4_11,s4_12,s4_13,s4_14,s4_15,s4_16,s4_17,s4_18,s4_19,s4_20,s4_21,s4_22,s4_23,s4_24,s4_25,s4_26,s4_27,s4_28,s4_29,s4_30,s4_31,s4_32,s4_33,s4_34,s4_35,s4_36,s4_37,s4_38,s4_39,s4_40,s4_41,s4_42,s4_43,s4_44,s4_45,s4_46,s4_47,s4_48,s4_49,s4_50,s4_51,s4_52,s4_53,s4_54,s4_55,s4_56,s4_57,s4_58,s4_59,s4_60,s4_61] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4_0_paid pe
  · exact s4_1_paid pe
  · exact s4_2_paid pe
  · exact s4_3_paid pe
  · exact s4_4_paid pe
  · exact s4_5_paid pe
  · exact s4_6_paid pe
  · exact s4_7_paid pe
  · exact s4_8_paid pe
  · exact s4_9_paid pe
  · exact s4_10_paid pe
  · exact s4_11_paid pe
  · exact s4_12_paid pe
  · exact s4_13_paid pe
  · exact s4_14_paid pe
  · exact s4_15_paid pe
  · exact s4_16_paid pe
  · exact s4_17_paid pe
  · exact s4_18_paid pe
  · exact s4_19_paid pe
  · exact s4_20_paid pe
  · exact s4_21_paid pe
  · exact s4_22_paid pe
  · exact s4_23_paid pe
  · exact s4_24_paid pe
  · exact s4_25_paid pe
  · exact s4_26_paid pe
  · exact s4_27_paid pe
  · exact s4_28_paid pe
  · exact s4_29_paid pe
  · exact s4_30_paid pe
  · exact s4_31_paid pe
  · exact s4_32_paid pe
  · exact s4_33_paid pe
  · exact s4_34_paid pe
  · exact s4_35_paid pe
  · exact s4_36_paid pe
  · exact s4_37_paid pe
  · exact s4_38_paid pe
  · exact s4_39_paid pe
  · exact s4_40_paid pe
  · exact s4_41_paid pe
  · exact s4_42_paid pe
  · exact s4_43_paid pe
  · exact s4_44_paid pe
  · exact s4_45_paid pe
  · exact s4_46_paid pe
  · exact s4_47_paid pe
  · exact s4_48_paid pe
  · exact s4_49_paid pe
  · exact s4_50_paid pe
  · exact s4_51_paid pe
  · exact s4_52_paid pe
  · exact s4_53_paid pe
  · exact s4_54_paid pe
  · exact s4_55_paid pe
  · exact s4_56_paid pe
  · exact s4_57_paid pe
  · exact s4_58_paid pe
  · exact s4_59_paid pe
  · exact s4_60_paid pe
  · exact s4_61_paid pe
#print axioms paid4
def s5_0 := job5.block.steps[0]'(by decide +kernel)
theorem s5_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_0 :=
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K0End5MixedD2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K6End11MixedD2.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K12End17MixedD2.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K18End23MixedD2.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K24End29MixedD2.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K30End35MixedD2.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J5K36End41MixedD2.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
/-- plan block 5 (absolute), plan cells all; engine pair fee 0.10116219, Lean charge ≤ 0.10116219. -/
def b005_1 : PairBlock :=
  ⟨.square (138460248833333333333333572823/384996352000000000000000665600) (334434897655761169/1000000000000000000) (74104887025963079/100000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(193/800), (121128813103/500000000000), (500000000000089151/500000000000000000), (21/50), (47803/200000), (332815126012076667/250000000000000000), (61624662641111/1000000000000000000), 4, 4273033873954, (163357070006144401/1000000000000000000), 20, [((51063/200000), (566643367089517/10000000000000000)), ((56689/200000), (32236872120051391/200000000000000000)), ((12463/40000), (15987896218334137/62500000000000000))]⟩,
   (193/800), 700, (25290547430306567/250000000000000000)⟩

theorem b005_1_check : b005_1.check r 236 = true := by decide +kernel

def b005_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (798541904485877312313/2000000000000000000000), (21/50), (1000000000000178301581535476953/1000000000000000000000000000000), (166499306524712606149812058419/125000000000000000000000000000), (231158429131283395980527/500000000000000000000000000000)⟩
theorem b005_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334434897655761169/1000000000000000000):ℚ):ℝ)*ℓ + (((74104887025963079/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((138460248833333333333333572823/384996352000000000000000665600):ℚ)*ℓ)) (Real.exp (((193/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3042/25) b005_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3042/25) b005_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334434897655761169/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3042/25) b005_1_w := by decide +kernel
  have ed : ((74104887025963079/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3042/25) b005_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  LocalHeight.absolute pe context job5 s5_42 b005_1 (138460248833333333333333572823/384996352000000000000000665600) (1000255066830769743/1000000000000000000) ⟨(334434897655761169/1000000000000000000),(74104887025963079/100000000000000000),(23081505659728319/500000000000000000),(1468543368668578887/500000000000000000),(3299688650958137/1000000000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(247875836412368127/500000000000000000),(1000000),(5)⟩
    b005_1_check rfl (b005_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  LocalHeight.absolute pe context job5 s5_43 b005_1 (138460248833333333333333572823/384996352000000000000000665600) (1000255066830769743/1000000000000000000) ⟨(334434897655761169/1000000000000000000),(74104887025963079/100000000000000000),(9391517211974309/200000000000000000),(1468543368668578887/500000000000000000),(3356484106417951/1000000000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
    b005_1_check rfl (b005_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job5.block.steps, PrimeHeightJob r job5 s := by
  intro s hs
  change s∈[s5_0,s5_1,s5_2,s5_3,s5_4,s5_5,s5_6,s5_7,s5_8,s5_9,s5_10,s5_11,s5_12,s5_13,s5_14,s5_15,s5_16,s5_17,s5_18,s5_19,s5_20,s5_21,s5_22,s5_23,s5_24,s5_25,s5_26,s5_27,s5_28,s5_29,s5_30,s5_31,s5_32,s5_33,s5_34,s5_35,s5_36,s5_37,s5_38,s5_39,s5_40,s5_41,s5_42,s5_43] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s5_0_paid pe
  · exact s5_1_paid pe
  · exact s5_2_paid pe
  · exact s5_3_paid pe
  · exact s5_4_paid pe
  · exact s5_5_paid pe
  · exact s5_6_paid pe
  · exact s5_7_paid pe
  · exact s5_8_paid pe
  · exact s5_9_paid pe
  · exact s5_10_paid pe
  · exact s5_11_paid pe
  · exact s5_12_paid pe
  · exact s5_13_paid pe
  · exact s5_14_paid pe
  · exact s5_15_paid pe
  · exact s5_16_paid pe
  · exact s5_17_paid pe
  · exact s5_18_paid pe
  · exact s5_19_paid pe
  · exact s5_20_paid pe
  · exact s5_21_paid pe
  · exact s5_22_paid pe
  · exact s5_23_paid pe
  · exact s5_24_paid pe
  · exact s5_25_paid pe
  · exact s5_26_paid pe
  · exact s5_27_paid pe
  · exact s5_28_paid pe
  · exact s5_29_paid pe
  · exact s5_30_paid pe
  · exact s5_31_paid pe
  · exact s5_32_paid pe
  · exact s5_33_paid pe
  · exact s5_34_paid pe
  · exact s5_35_paid pe
  · exact s5_36_paid pe
  · exact s5_37_paid pe
  · exact s5_38_paid pe
  · exact s5_39_paid pe
  · exact s5_40_paid pe
  · exact s5_41_paid pe
  · exact s5_42_paid pe
  · exact s5_43_paid pe
#print axioms paid5
def s6_0 := job6.block.steps[0]'(by decide +kernel)
theorem s6_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_0 :=
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K0End5MixedD2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K6End11MixedD2.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K12End17MixedD2.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K18End23MixedD2.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K24End29MixedD2.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K30End34MixedD2.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K30End34MixedD2.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K30End34MixedD2.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K30End34MixedD2.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J6K30End34MixedD2.paid pe)
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job6.block.steps, PrimeHeightJob r job6 s := by
  intro s hs
  change s∈[s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9,s6_10,s6_11,s6_12,s6_13,s6_14,s6_15,s6_16,s6_17,s6_18,s6_19,s6_20,s6_21,s6_22,s6_23,s6_24,s6_25,s6_26,s6_27,s6_28,s6_29,s6_30,s6_31,s6_32,s6_33,s6_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s6_0_paid pe
  · exact s6_1_paid pe
  · exact s6_2_paid pe
  · exact s6_3_paid pe
  · exact s6_4_paid pe
  · exact s6_5_paid pe
  · exact s6_6_paid pe
  · exact s6_7_paid pe
  · exact s6_8_paid pe
  · exact s6_9_paid pe
  · exact s6_10_paid pe
  · exact s6_11_paid pe
  · exact s6_12_paid pe
  · exact s6_13_paid pe
  · exact s6_14_paid pe
  · exact s6_15_paid pe
  · exact s6_16_paid pe
  · exact s6_17_paid pe
  · exact s6_18_paid pe
  · exact s6_19_paid pe
  · exact s6_20_paid pe
  · exact s6_21_paid pe
  · exact s6_22_paid pe
  · exact s6_23_paid pe
  · exact s6_24_paid pe
  · exact s6_25_paid pe
  · exact s6_26_paid pe
  · exact s6_27_paid pe
  · exact s6_28_paid pe
  · exact s6_29_paid pe
  · exact s6_30_paid pe
  · exact s6_31_paid pe
  · exact s6_32_paid pe
  · exact s6_33_paid pe
  · exact s6_34_paid pe
#print axioms paid6
def s7_0 := job7.block.steps[0]'(by decide +kernel)
theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  S8FlexTree.price_substep r job7 _ s7_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K0End5MixedD2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K6End11MixedD2.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K12End17MixedD2.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K18End23MixedD2.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K24End29MixedD2.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J7K30End35MixedD2.paid pe)
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job7.block.steps, PrimeHeightJob r job7 s := by
  intro s hs
  change s∈[s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6,s7_7,s7_8,s7_9,s7_10,s7_11,s7_12,s7_13,s7_14,s7_15,s7_16,s7_17,s7_18,s7_19,s7_20,s7_21,s7_22,s7_23,s7_24,s7_25,s7_26,s7_27,s7_28,s7_29,s7_30,s7_31,s7_32,s7_33,s7_34,s7_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s7_0_paid pe
  · exact s7_1_paid pe
  · exact s7_2_paid pe
  · exact s7_3_paid pe
  · exact s7_4_paid pe
  · exact s7_5_paid pe
  · exact s7_6_paid pe
  · exact s7_7_paid pe
  · exact s7_8_paid pe
  · exact s7_9_paid pe
  · exact s7_10_paid pe
  · exact s7_11_paid pe
  · exact s7_12_paid pe
  · exact s7_13_paid pe
  · exact s7_14_paid pe
  · exact s7_15_paid pe
  · exact s7_16_paid pe
  · exact s7_17_paid pe
  · exact s7_18_paid pe
  · exact s7_19_paid pe
  · exact s7_20_paid pe
  · exact s7_21_paid pe
  · exact s7_22_paid pe
  · exact s7_23_paid pe
  · exact s7_24_paid pe
  · exact s7_25_paid pe
  · exact s7_26_paid pe
  · exact s7_27_paid pe
  · exact s7_28_paid pe
  · exact s7_29_paid pe
  · exact s7_30_paid pe
  · exact s7_31_paid pe
  · exact s7_32_paid pe
  · exact s7_33_paid pe
  · exact s7_34_paid pe
  · exact s7_35_paid pe
#print axioms paid7
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K0End5MixedD2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K6End11MixedD2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K12End17MixedD2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K18End23MixedD2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K24End29MixedD2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K30End34MixedD2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K30End34MixedD2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K30End34MixedD2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K30End34MixedD2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J8K30End34MixedD2.paid pe)
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job8.block.steps, PrimeHeightJob r job8 s := by
  intro s hs
  change s∈[s8_0,s8_1,s8_2,s8_3,s8_4,s8_5,s8_6,s8_7,s8_8,s8_9,s8_10,s8_11,s8_12,s8_13,s8_14,s8_15,s8_16,s8_17,s8_18,s8_19,s8_20,s8_21,s8_22,s8_23,s8_24,s8_25,s8_26,s8_27,s8_28,s8_29,s8_30,s8_31,s8_32,s8_33,s8_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s8_0_paid pe
  · exact s8_1_paid pe
  · exact s8_2_paid pe
  · exact s8_3_paid pe
  · exact s8_4_paid pe
  · exact s8_5_paid pe
  · exact s8_6_paid pe
  · exact s8_7_paid pe
  · exact s8_8_paid pe
  · exact s8_9_paid pe
  · exact s8_10_paid pe
  · exact s8_11_paid pe
  · exact s8_12_paid pe
  · exact s8_13_paid pe
  · exact s8_14_paid pe
  · exact s8_15_paid pe
  · exact s8_16_paid pe
  · exact s8_17_paid pe
  · exact s8_18_paid pe
  · exact s8_19_paid pe
  · exact s8_20_paid pe
  · exact s8_21_paid pe
  · exact s8_22_paid pe
  · exact s8_23_paid pe
  · exact s8_24_paid pe
  · exact s8_25_paid pe
  · exact s8_26_paid pe
  · exact s8_27_paid pe
  · exact s8_28_paid pe
  · exact s8_29_paid pe
  · exact s8_30_paid pe
  · exact s8_31_paid pe
  · exact s8_32_paid pe
  · exact s8_33_paid pe
  · exact s8_34_paid pe
#print axioms paid8
end
end ClosedCusp.Medium293Row234.Point0

namespace ClosedCusp.Medium293Row234
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[1, 2, 3, 4, 5, 6, 7, 8],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Point0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Point0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Point0.paid3 pe
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Point0.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Point0.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Point0.paid6 pe
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ Point0.paid7 pe
  subst j
  have e : job8=b := Option.some.inj atJob
  exact e ▸ Point0.paid8 pe
end
end ClosedCusp.Medium293Row234

namespace ClosedCusp.Medium293Row234.Point8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K0End5MixedD2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K6End11MixedD2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K12End17MixedD2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon234J9K18End23MixedD2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0333043857, Lean charge ≤ 0.0333043857. -/
def b009_0 : PairBlock :=
  ⟨.square (2833/8320) (83697583005351073/250000000000000000) (1052303547047117253/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(451/1600), (91/320), (125000000000000159/125000000000000000), (21/50), (49411/250000), (332010022508875401/250000000000000000), (329992497041533/1000000000000000000), 4, 27828372201, (81678536747988189/500000000000000000), 20, [((285659/1000000), (6667540753143427/500000000000000000)), ((73307/250000), (19743376574765347/500000000000000000)), ((300797/1000000), (64971908364752863/1000000000000000000))]⟩,
   (451/1600), 700, (16652192848863509/500000000000000000)⟩

theorem b009_0_check : b009_0.check r 236 = true := by decide +kernel

def b009_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (944827673702282664029/5000000000000000000000), (21/50), (1000000000000001271536987240559/1000000000000000000000000000000), (332996986061043647586057512961/250000000000000000000000000000), (1004646318784137980829013/1000000000000000000000000000000)⟩
theorem b009_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83697583005351073/250000000000000000):ℚ):ℝ)*ℓ + (((1052303547047117253/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2833/8320):ℚ)*ℓ)) (Real.exp (((451/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2833/8320) (451/1600) (3042/25) b009_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2833/8320) (451/1600) (3042/25) b009_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83697583005351073/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2833/8320) (451/1600) (3042/25) b009_0_w := by decide +kernel
  have ed : ((1052303547047117253/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2833/8320) (451/1600) (3042/25) b009_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  LocalHeight.absolute pe context job9 s9_24 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(35275814569943497/500000000000000000),(2912351341633187137/1000000000000000000),(1239441854200197/250000000000000000)⟩ ⟨(2833/8320),0,(61287322171561053/100000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  LocalHeight.absolute pe context job9 s9_25 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(7617587183931539/100000000000000000),(2912351341633187137/1000000000000000000),(5352991276821357/1000000000000000000)⟩ ⟨(2833/8320),0,(636833409882835959/1000000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  LocalHeight.absolute pe context job9 s9_26 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(41124234275117251/500000000000000000),(2912351341633187137/1000000000000000000),(5779721636925053/1000000000000000000)⟩ ⟨(2833/8320),0,(661730318070886907/1000000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  LocalHeight.absolute pe context job9 s9_27 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(17761032241622483/200000000000000000),(2912351341633187137/1000000000000000000),(1248094027165157/200000000000000000)⟩ ⟨(2833/8320),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  LocalHeight.absolute pe context job9 s9_28 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(47942270514022531/500000000000000000),(2912351341633187137/1000000000000000000),(6737948635334681/1000000000000000000)⟩ ⟨(2833/8320),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  LocalHeight.absolute pe context job9 s9_29 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(103528275643949763/1000000000000000000),(2912351341633187137/1000000000000000000),(7275085181767453/1000000000000000000)⟩ ⟨(2833/8320),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  LocalHeight.absolute pe context job9 s9_30 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(6986334647179157/62500000000000000),(2912351341633187137/1000000000000000000),(3927520619882511/500000000000000000)⟩ ⟨(2833/8320),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  LocalHeight.absolute pe context job9 s9_31 b009_0 (2833/8320) (1000255066830769743/1000000000000000000) ⟨(83697583005351073/250000000000000000),(1052303547047117253/1000000000000000000),(30173088230457869/250000000000000000),(2912351341633187137/1000000000000000000),(8481230299961799/1000000000000000000)⟩ ⟨(2833/8320),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0338620068, Lean charge ≤ 0.0338620068. -/
def b009_1 : PairBlock :=
  ⟨.square (14193/41600) (335848218106687217/1000000000000000000) (1062450159034373261/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(91/320), (459/1600), (1000000000000000939/1000000000000000000), (21/50), (24393/125000), (331904372862480777/250000000000000000), (365209045839741/1000000000000000000), 4, 20529360541, (2552454292888833/15625000000000000), 20, [((143767/500000), (5523662204745579/500000000000000000)), ((293853/1000000), (32785852591785459/1000000000000000000)), ((75043/250000), (27030926995779151/500000000000000000))]⟩,
   (91/320), 700, (33862006815141163/1000000000000000000)⟩

theorem b009_1_check : b009_1.check r 236 = true := by decide +kernel

def b009_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1821102073268253050447/10000000000000000000000), (21/50), (1000000000000000938029758415767/1000000000000000000000000000000), (332997067228598974469588520729/250000000000000000000000000000), (977590467008510137159757/1000000000000000000000000000000)⟩
theorem b009_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335848218106687217/1000000000000000000):ℚ):ℝ)*ℓ + (((1062450159034373261/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14193/41600):ℚ)*ℓ)) (Real.exp (((91/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14193/41600) (91/320) (3042/25) b009_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14193/41600) (91/320) (3042/25) b009_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335848218106687217/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14193/41600) (91/320) (3042/25) b009_1_w := by decide +kernel
  have ed : ((1062450159034373261/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14193/41600) (91/320) (3042/25) b009_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  LocalHeight.absolute pe context job9 s9_32 b009_1 (14193/41600) (1000255066830769743/1000000000000000000) ⟨(335848218106687217/1000000000000000000),(1062450159034373261/1000000000000000000),(181334749884813481/1000000000000000000),(725677329747317411/250000000000000000),(197787371858747/15625000000000000)⟩ ⟨(14193/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b009_1_check rfl (b009_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.030516298, Lean charge ≤ 0.030516298. -/
def b009_2 : PairBlock :=
  ⟨.square (14113/41600) (167134971306855249/500000000000000000) (214162989433528619/200000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(91/320), (459/1600), (1000000000000000939/1000000000000000000), (21/50), (24393/125000), (331904372862480777/250000000000000000), (365209045839741/1000000000000000000), 4, 20529360541, (2552454292888833/15625000000000000), 20, [((143767/500000), (5523662204745579/500000000000000000)), ((293853/1000000), (32785852591785459/1000000000000000000)), ((75043/250000), (27030926995779151/500000000000000000))]⟩,
   (91/320), 700, (30516297966379441/1000000000000000000)⟩

theorem b009_2_check : b009_2.check r 236 = true := by decide +kernel

def b009_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1764576804416069826799/10000000000000000000000), (21/50), (1000000000000000938029758415767/1000000000000000000000000000000), (2663974634515085213552622513/2000000000000000000000000000), (8455161638262149125829/8000000000000000000000000000)⟩
theorem b009_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((167134971306855249/500000000000000000):ℚ):ℝ)*ℓ + (((214162989433528619/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14113/41600):ℚ)*ℓ)) (Real.exp (((91/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14113/41600) (91/320) (3042/25) b009_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14113/41600) (91/320) (3042/25) b009_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((167134971306855249/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14113/41600) (91/320) (3042/25) b009_2_w := by decide +kernel
  have ed : ((214162989433528619/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14113/41600) (91/320) (3042/25) b009_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  LocalHeight.absolute pe context job9 s9_33 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(7617587183931539/100000000000000000),(1457744568744294987/500000000000000000),(5364489434712451/1000000000000000000)⟩ ⟨(14113/41600),0,(636833409882835959/1000000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  LocalHeight.absolute pe context job9 s9_34 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(41124234275117251/500000000000000000),(1457744568744294987/500000000000000000),(5792136406258919/1000000000000000000)⟩ ⟨(14113/41600),0,(661730318070886907/1000000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  LocalHeight.absolute pe context job9 s9_35 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(17761032241622483/200000000000000000),(1457744568744294987/500000000000000000),(1250774917427283/200000000000000000)⟩ ⟨(14113/41600),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  LocalHeight.absolute pe context job9 s9_36 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(47942270514022531/500000000000000000),(1457744568744294987/500000000000000000),(3376210832100553/500000000000000000)⟩ ⟨(14113/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  LocalHeight.absolute pe context job9 s9_37 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(103528275643949763/1000000000000000000),(1457744568744294987/500000000000000000),(7290711973175339/1000000000000000000)⟩ ⟨(14113/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  LocalHeight.absolute pe context job9 s9_38 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(6986334647179157/62500000000000000),(1457744568744294987/500000000000000000),(7871913769486293/1000000000000000000)⟩ ⟨(14113/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  LocalHeight.absolute pe context job9 s9_39 b009_2 (14113/41600) (1000255066830769743/1000000000000000000) ⟨(167134971306855249/500000000000000000),(214162989433528619/200000000000000000),(30173088230457869/250000000000000000),(1457744568744294987/500000000000000000),(8499447875903301/1000000000000000000)⟩ ⟨(14113/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0284574039, Lean charge ≤ 0.0284574039. -/
def b009_3 : PairBlock :=
  ⟨.square (65179991633333333333333446139/192498176000000000000000332800) (83548565617983733/250000000000000000) (1086626006008041549/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(459/1600), (9005733763/31250000000), (250000000000000173/250000000000000000), (21/50), (193239/1000000), (331816360838636703/250000000000000000), (394546387121099/1000000000000000000), 4, 16281926403, (3267141519740783/20000000000000000), 20, [((289509/1000000), (9139803797918561/1000000000000000000)), ((36847/125000), (1086766602404803/40000000000000000)), ((75011/250000), (2805159359597193/62500000000000000))]⟩,
   (459/1600), 700, (28457403904570083/1000000000000000000)⟩

theorem b009_3_check : b009_3.check r 236 = true := by decide +kernel

def b009_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1657745648561119674781/10000000000000000000000), (21/50), (500000000000000345998518526413/500000000000000000000000000000), (332996744050854023925256543761/250000000000000000000000000000), (1085316381992024914485413/1000000000000000000000000000000)⟩
theorem b009_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83548565617983733/250000000000000000):ℚ):ℝ)*ℓ + (((1086626006008041549/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((65179991633333333333333446139/192498176000000000000000332800):ℚ)*ℓ)) (Real.exp (((459/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3042/25) b009_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3042/25) b009_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83548565617983733/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3042/25) b009_3_w := by decide +kernel
  have ed : ((1086626006008041549/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3042/25) b009_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  LocalHeight.absolute pe context job9 s9_40 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000255066830769743/1000000000000000000) ⟨(83548565617983733/250000000000000000),(1086626006008041549/1000000000000000000),(23629524675522803/250000000000000000),(583007471500688431/200000000000000000),(6654088515289767/1000000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(17734323236110639/25000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  LocalHeight.absolute pe context job9 s9_41 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000255066830769743/1000000000000000000) ⟨(83548565617983733/250000000000000000),(1086626006008041549/1000000000000000000),(102052903115112887/1000000000000000000),(583007471500688431/200000000000000000),(7184539891249713/1000000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(737105759445784779/1000000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  LocalHeight.absolute pe context job9 s9_42 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000255066830769743/1000000000000000000) ⟨(83548565617983733/250000000000000000),(1086626006008041549/1000000000000000000),(27547091978248263/250000000000000000),(583007471500688431/200000000000000000),(969659731200439/125000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(4787017502148643/6250000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  LocalHeight.absolute pe context job9 s9_43 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000255066830769743/1000000000000000000) ⟨(83548565617983733/250000000000000000),(1086626006008041549/1000000000000000000),(29743094151946523/250000000000000000),(583007471500688431/200000000000000000),(8375673396878043/1000000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(795866439203437491/1000000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_44 := job9.block.steps[44]'(by decide +kernel)
theorem s9_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_44 :=
  LocalHeight.absolute pe context job9 s9_44 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000255066830769743/1000000000000000000) ⟨(83548565617983733/250000000000000000),(1086626006008041549/1000000000000000000),(30173088230457869/250000000000000000),(583007471500688431/200000000000000000),(2124189997705407/250000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job9.block.steps, PrimeHeightJob r job9 s := by
  intro s hs
  change s∈[s9_0,s9_1,s9_2,s9_3,s9_4,s9_5,s9_6,s9_7,s9_8,s9_9,s9_10,s9_11,s9_12,s9_13,s9_14,s9_15,s9_16,s9_17,s9_18,s9_19,s9_20,s9_21,s9_22,s9_23,s9_24,s9_25,s9_26,s9_27,s9_28,s9_29,s9_30,s9_31,s9_32,s9_33,s9_34,s9_35,s9_36,s9_37,s9_38,s9_39,s9_40,s9_41,s9_42,s9_43,s9_44] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s9_0_paid pe
  · exact s9_1_paid pe
  · exact s9_2_paid pe
  · exact s9_3_paid pe
  · exact s9_4_paid pe
  · exact s9_5_paid pe
  · exact s9_6_paid pe
  · exact s9_7_paid pe
  · exact s9_8_paid pe
  · exact s9_9_paid pe
  · exact s9_10_paid pe
  · exact s9_11_paid pe
  · exact s9_12_paid pe
  · exact s9_13_paid pe
  · exact s9_14_paid pe
  · exact s9_15_paid pe
  · exact s9_16_paid pe
  · exact s9_17_paid pe
  · exact s9_18_paid pe
  · exact s9_19_paid pe
  · exact s9_20_paid pe
  · exact s9_21_paid pe
  · exact s9_22_paid pe
  · exact s9_23_paid pe
  · exact s9_24_paid pe
  · exact s9_25_paid pe
  · exact s9_26_paid pe
  · exact s9_27_paid pe
  · exact s9_28_paid pe
  · exact s9_29_paid pe
  · exact s9_30_paid pe
  · exact s9_31_paid pe
  · exact s9_32_paid pe
  · exact s9_33_paid pe
  · exact s9_34_paid pe
  · exact s9_35_paid pe
  · exact s9_36_paid pe
  · exact s9_37_paid pe
  · exact s9_38_paid pe
  · exact s9_39_paid pe
  · exact s9_40_paid pe
  · exact s9_41_paid pe
  · exact s9_42_paid pe
  · exact s9_43_paid pe
  · exact s9_44_paid pe
#print axioms paid9
def s10_0 := job10.block.steps[0]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0298061518, Lean charge ≤ 0.0298061518. -/
def b010_4 : PairBlock :=
  ⟨.square (2823/8320) (33501505104276189/100000000000000000) (1090295125105469963/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(57636696083/200000000000), (93/320), (1000000000000000591/1000000000000000000), (21/50), (47841/250000), (165861416893433931/125000000000000000), (212861035522023/500000000000000000), 4, 12960492387, (81678538762824101/500000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (14903075907374189/500000000000000000)⟩

theorem b010_4_check : b010_4.check r 236 = true := by decide +kernel

def b010_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1632958113604196486371/10000000000000000000000), (21/50), (12500000000000007376794113367/12500000000000000000000000000), (166498417745599125056223104511/125000000000000000000000000000), (527418133624981258965163/500000000000000000000000000000)⟩
theorem b010_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((33501505104276189/100000000000000000):ℚ):ℝ)*ℓ + (((1090295125105469963/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2823/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((33501505104276189/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_4_w := by decide +kernel
  have ed : ((1090295125105469963/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_4 (2823/8320) (1000255066830769743/1000000000000000000) ⟨(33501505104276189/100000000000000000),(1090295125105469963/1000000000000000000),(181334749884813481/1000000000000000000),(726956643920568529/250000000000000000),(12702909857091447/1000000000000000000)⟩ ⟨(2823/8320),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0265873005, Lean charge ≤ 0.0265873005. -/
def b010_5 : PairBlock :=
  ⟨.square (2807/8320) (333400563193081551/1000000000000000000) (1098706199051582559/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(57636696083/200000000000), (93/320), (1000000000000000591/1000000000000000000), (21/50), (47841/250000), (165861416893433931/125000000000000000), (212861035522023/500000000000000000), 4, 12960492387, (81678538762824101/500000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (13293650253988329/500000000000000000)⟩

theorem b010_5_check : b010_5.check r 236 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (31522391893762021367/200000000000000000000), (21/50), (12500000000000007376794113367/12500000000000000000000000000), (166498289388915433641316902999/125000000000000000000000000000), (570203694855452894365667/500000000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((333400563193081551/1000000000000000000):ℚ):ℝ)*ℓ + (((1098706199051582559/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2807/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((333400563193081551/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_5_w := by decide +kernel
  have ed : ((1098706199051582559/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3042/25) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  LocalHeight.absolute pe context job10 s10_1 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(7617587183931539/100000000000000000),(584191461338662349/200000000000000000),(5384565646346289/1000000000000000000)⟩ ⟨(2807/8320),0,(636833409882835959/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  LocalHeight.absolute pe context job10 s10_2 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(41124234275117251/500000000000000000),(584191461338662349/200000000000000000),(2906906527793841/500000000000000000)⟩ ⟨(2807/8320),0,(661730318070886907/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  LocalHeight.absolute pe context job10 s10_3 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(17761032241622483/200000000000000000),(584191461338662349/200000000000000000),(3138639629016051/500000000000000000)⟩ ⟨(2807/8320),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  LocalHeight.absolute pe context job10 s10_4 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(47942270514022531/500000000000000000),(584191461338662349/200000000000000000),(3388846055640581/500000000000000000)⟩ ⟨(2807/8320),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  LocalHeight.absolute pe context job10 s10_5 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(103528275643949763/1000000000000000000),(584191461338662349/200000000000000000),(7317996932595279/1000000000000000000)⟩ ⟨(2807/8320),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  LocalHeight.absolute pe context job10 s10_6 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(6986334647179157/62500000000000000),(584191461338662349/200000000000000000),(7901373834367193/1000000000000000000)⟩ ⟨(2807/8320),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  LocalHeight.absolute pe context job10 s10_7 b010_5 (2807/8320) (1000255066830769743/1000000000000000000) ⟨(333400563193081551/1000000000000000000),(1098706199051582559/1000000000000000000),(30173088230457869/250000000000000000),(584191461338662349/200000000000000000),(2132814110386677/250000000000000000)⟩ ⟨(2807/8320),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0273345021, Lean charge ≤ 0.0273345021. -/
def b010_6 : PairBlock :=
  ⟨.square (14063/41600) (334377347561522159/1000000000000000000) (110824314390324111/100000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(93/320), (469/1600), (1000000000000000439/1000000000000000000), (21/50), (94447/500000), (66317650887119877/50000000000000000), (94116370960041/200000000000000000), 4, 9596093447, (163357080170013579/1000000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (27334502057115921/1000000000000000000)⟩

theorem b010_6_check : b010_6.check r 236 = true := by decide +kernel

def b010_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (151168570261409361787/1000000000000000000000), (21/50), (1000000000000000438465737860987/1000000000000000000000000000000), (332996670913817600973576745527/250000000000000000000000000000), (1109695394133008807751491/1000000000000000000000000000000)⟩
theorem b010_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334377347561522159/1000000000000000000):ℚ):ℝ)*ℓ + (((110824314390324111/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14063/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14063/41600) (93/320) (3042/25) b010_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14063/41600) (93/320) (3042/25) b010_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334377347561522159/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14063/41600) (93/320) (3042/25) b010_6_w := by decide +kernel
  have ed : ((110824314390324111/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14063/41600) (93/320) (3042/25) b010_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  LocalHeight.absolute pe context job10 s10_8 b010_6 (14063/41600) (1000255066830769743/1000000000000000000) ⟨(334377347561522159/1000000000000000000),(110824314390324111/100000000000000000),(181334749884813481/1000000000000000000),(1455993985231729187/500000000000000000),(6369596703611069/500000000000000000)⟩ ⟨(14063/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  LocalHeight.absolute pe context job10 s10_9 b010_6 (14063/41600) (1000255066830769743/1000000000000000000) ⟨(334377347561522159/1000000000000000000),(110824314390324111/100000000000000000),(19579041385212141/100000000000000000),(1455993985231729187/500000000000000000),(6877368929360201/500000000000000000)⟩ ⟨(14063/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0241938024, Lean charge ≤ 0.0241938024. -/
def b010_7 : PairBlock :=
  ⟨.square (13983/41600) (166369758699192101/500000000000000000) (223337071662692113/200000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(93/320), (469/1600), (1000000000000000439/1000000000000000000), (21/50), (94447/500000), (66317650887119877/50000000000000000), (94116370960041/200000000000000000), 4, 9596093447, (163357080170013579/1000000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (1209690121667009/50000000000000000)⟩

theorem b010_7_check : b010_7.check r 236 = true := by decide +kernel

def b010_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (363659103580030696971/2500000000000000000000), (21/50), (1000000000000000438465737860987/1000000000000000000000000000000), (41624550106186942865915758269/31250000000000000000000000000), (149964604352378028080577/125000000000000000000000000000)⟩
theorem b010_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166369758699192101/500000000000000000):ℚ):ℝ)*ℓ + (((223337071662692113/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13983/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13983/41600) (93/320) (3042/25) b010_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13983/41600) (93/320) (3042/25) b010_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166369758699192101/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13983/41600) (93/320) (3042/25) b010_7_w := by decide +kernel
  have ed : ((223337071662692113/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13983/41600) (93/320) (3042/25) b010_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  LocalHeight.absolute pe context job10 s10_10 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(41124234275117251/500000000000000000),(2925353967822448159/1000000000000000000),(1457820410080507/250000000000000000)⟩ ⟨(13983/41600),0,(661730318070886907/1000000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  LocalHeight.absolute pe context job10 s10_11 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(17761032241622483/200000000000000000),(2925353967822448159/1000000000000000000),(1574035101341797/250000000000000000)⟩ ⟨(13983/41600),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  LocalHeight.absolute pe context job10 s10_12 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(47942270514022531/500000000000000000),(2925353967822448159/1000000000000000000),(6798056833678871/1000000000000000000)⟩ ⟨(13983/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  LocalHeight.absolute pe context job10 s10_13 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(103528275643949763/1000000000000000000),(2925353967822448159/1000000000000000000),(3669992546110703/500000000000000000)⟩ ⟨(13983/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  LocalHeight.absolute pe context job10 s10_14 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(6986334647179157/62500000000000000),(2925353967822448159/1000000000000000000),(7925114848573133/1000000000000000000)⟩ ⟨(13983/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  LocalHeight.absolute pe context job10 s10_15 b010_7 (13983/41600) (1000255066830769743/1000000000000000000) ⟨(166369758699192101/500000000000000000),(223337071662692113/200000000000000000),(30173088230457869/250000000000000000),(2925353967822448159/1000000000000000000),(8556890044590817/1000000000000000000)⟩ ⟨(13983/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.024970913, Lean charge ≤ 0.024970913. -/
def b010_8 : PairBlock :=
  ⟨.square (14011/41600) (333698879447881099/1000000000000000000) (563201102111786929/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(469/1600), (473/1600), (250000000000000081/250000000000000000), (21/50), (93197/500000), (165718797010287261/125000000000000000), (260400996570913/500000000000000000), 4, 7079165850, (163357083791810659/1000000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (12485456494753983/500000000000000000)⟩

theorem b010_8_check : b010_8.check r 236 = true := by decide +kernel

def b010_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1388987079036570953027/10000000000000000000000), (21/50), (50000000000000016173100518763/50000000000000000000000000000), (332996497777220998207434984621/250000000000000000000000000000), (1167407593000597521671793/1000000000000000000000000000000)⟩
theorem b010_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((333698879447881099/1000000000000000000):ℚ):ℝ)*ℓ + (((563201102111786929/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14011/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14011/41600) (469/1600) (3042/25) b010_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14011/41600) (469/1600) (3042/25) b010_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((333698879447881099/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14011/41600) (469/1600) (3042/25) b010_8_w := by decide +kernel
  have ed : ((563201102111786929/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14011/41600) (469/1600) (3042/25) b010_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  LocalHeight.absolute pe context job10 s10_16 b010_8 (14011/41600) (1000255066830769743/1000000000000000000) ⟨(333698879447881099/1000000000000000000),(563201102111786929/500000000000000000),(181334749884813481/1000000000000000000),(1458246684430642459/500000000000000000),(319463516816621/25000000000000000)⟩ ⟨(14011/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  LocalHeight.absolute pe context job10 s10_17 b010_8 (14011/41600) (1000255066830769743/1000000000000000000) ⟨(333698879447881099/1000000000000000000),(563201102111786929/500000000000000000),(19579041385212141/100000000000000000),(1458246684430642459/500000000000000000),(3449305453472747/250000000000000000)⟩ ⟨(14011/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.021906315, Lean charge ≤ 0.021906315. -/
def b010_9 : PairBlock :=
  ⟨.square (13931/41600) (332037432554053897/1000000000000000000) (1134875788529466121/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(469/1600), (473/1600), (250000000000000081/250000000000000000), (21/50), (93197/500000), (165718797010287261/125000000000000000), (260400996570913/500000000000000000), 4, 7079165850, (163357083791810659/1000000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (21906314991031069/1000000000000000000)⟩

theorem b010_9_check : b010_9.check r 236 = true := by decide +kernel

def b010_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1331725452385323582309/10000000000000000000000), (21/50), (50000000000000016173100518763/50000000000000000000000000000), (66599242733519582131022150973/50000000000000000000000000000), (252422160139289659283009/200000000000000000000000000000)⟩
theorem b010_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332037432554053897/1000000000000000000):ℚ):ℝ)*ℓ + (((1134875788529466121/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13931/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13931/41600) (469/1600) (3042/25) b010_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13931/41600) (469/1600) (3042/25) b010_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332037432554053897/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13931/41600) (469/1600) (3042/25) b010_9_w := by decide +kernel
  have ed : ((1134875788529466121/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13931/41600) (469/1600) (3042/25) b010_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  LocalHeight.absolute pe context job10 s10_18 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(41124234275117251/500000000000000000),(1465050702920742531/500000000000000000),(1170035191033447/200000000000000000)⟩ ⟨(13931/41600),0,(661730318070886907/1000000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  LocalHeight.absolute pe context job10 s10_19 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(17761032241622483/200000000000000000),(1465050702920742531/500000000000000000),(3158270469663159/500000000000000000)⟩ ⟨(13931/41600),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  LocalHeight.absolute pe context job10 s10_20 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(47942270514022531/500000000000000000),(1465050702920742531/500000000000000000),(426255228731031/62500000000000000)⟩ ⟨(13931/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  LocalHeight.absolute pe context job10 s10_21 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(103528275643949763/1000000000000000000),(1465050702920742531/500000000000000000),(3681883927615293/500000000000000000)⟩ ⟨(13931/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  LocalHeight.absolute pe context job10 s10_22 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(6986334647179157/62500000000000000),(1465050702920742531/500000000000000000),(795079352855627/100000000000000000)⟩ ⟨(13931/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  LocalHeight.absolute pe context job10 s10_23 b010_9 (13931/41600) (1000255066830769743/1000000000000000000) ⟨(332037432554053897/1000000000000000000),(1134875788529466121/1000000000000000000),(30173088230457869/250000000000000000),(1465050702920742531/500000000000000000),(4292307890235139/500000000000000000)⟩ ⟨(13931/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0227415452, Lean charge ≤ 0.0227415452. -/
def b010_10 : PairBlock :=
  ⟨.square (13959/41600) (33296994751405471/100000000000000000) (57223697162771979/50000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(473/1600), (477/1600), (1000000000000000239/1000000000000000000), (21/50), (91947/500000), (82817713810104849/62500000000000000), (144095396631717/250000000000000000), 4, 5222394864, (40839272175325503/250000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (22741545201523939/1000000000000000000)⟩

theorem b010_10_check : b010_10.check r 236 = true := by decide +kernel

def b010_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158359767499178990079/1250000000000000000000), (21/50), (500000000000000119311115010287/500000000000000000000000000000), (33299631563626721127633019359/25000000000000000000000000000), (122812124426290788993547/100000000000000000000000000000)⟩
theorem b010_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((33296994751405471/100000000000000000):ℚ):ℝ)*ℓ + (((57223697162771979/50000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13959/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13959/41600) (473/1600) (3042/25) b010_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13959/41600) (473/1600) (3042/25) b010_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((33296994751405471/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13959/41600) (473/1600) (3042/25) b010_10_w := by decide +kernel
  have ed : ((57223697162771979/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13959/41600) (473/1600) (3042/25) b010_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  LocalHeight.absolute pe context job10 s10_24 b010_10 (13959/41600) (1000255066830769743/1000000000000000000) ⟨(33296994751405471/100000000000000000),(57223697162771979/50000000000000000),(181334749884813481/1000000000000000000),(29214494399462289/10000000000000000),(12821903129494347/1000000000000000000)⟩ ⟨(13959/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  LocalHeight.absolute pe context job10 s10_25 b010_10 (13959/41600) (1000255066830769743/1000000000000000000) ⟨(33296994751405471/100000000000000000),(57223697162771979/50000000000000000),(19579041385212141/100000000000000000),(29214494399462289/10000000000000000),(13844041043926527/1000000000000000000)⟩ ⟨(13959/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  LocalHeight.absolute pe context job10 s10_26 b010_10 (13959/41600) (1000255066830769743/1000000000000000000) ⟨(33296994751405471/100000000000000000),(57223697162771979/50000000000000000),(211398456063910681/1000000000000000000),(29214494399462289/10000000000000000),(3736915465868923/250000000000000000)⟩ ⟨(13959/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0197511912, Lean charge ≤ 0.0197511912. -/
def b010_11 : PairBlock :=
  ⟨.square (13879/41600) (331284997153754209/1000000000000000000) (1152979129346152777/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(473/1600), (477/1600), (1000000000000000239/1000000000000000000), (21/50), (91947/500000), (82817713810104849/62500000000000000), (144095396631717/250000000000000000), 4, 5222394864, (40839272175325503/250000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (19751191213510731/1000000000000000000)⟩

theorem b010_11_check : b010_11.check r 236 = true := by decide +kernel

def b010_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302350647106061965137/2500000000000000000000), (21/50), (500000000000000119311115010287/500000000000000000000000000000), (332996016750885699823407269343/250000000000000000000000000000), (1327749704766725530910219/1000000000000000000000000000000)⟩
theorem b010_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((331284997153754209/1000000000000000000):ℚ):ℝ)*ℓ + (((1152979129346152777/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13879/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13879/41600) (473/1600) (3042/25) b010_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13879/41600) (473/1600) (3042/25) b010_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((331284997153754209/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13879/41600) (473/1600) (3042/25) b010_11_w := by decide +kernel
  have ed : ((1152979129346152777/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13879/41600) (473/1600) (3042/25) b010_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  LocalHeight.absolute pe context job10 s10_27 b010_11 (13879/41600) (1000255066830769743/1000000000000000000) ⟨(331284997153754209/1000000000000000000),(1152979129346152777/1000000000000000000),(17761032241622483/200000000000000000),(73382603679444543/25000000000000000),(396183766420291/62500000000000000)⟩ ⟨(13879/41600),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  LocalHeight.absolute pe context job10 s10_28 b010_11 (13879/41600) (1000255066830769743/1000000000000000000) ⟨(331284997153754209/1000000000000000000),(1152979129346152777/1000000000000000000),(47942270514022531/500000000000000000),(73382603679444543/25000000000000000),(3422134307437221/500000000000000000)⟩ ⟨(13879/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  LocalHeight.absolute pe context job10 s10_29 b010_11 (13879/41600) (1000255066830769743/1000000000000000000) ⟨(331284997153754209/1000000000000000000),(1152979129346152777/1000000000000000000),(103528275643949763/1000000000000000000),(73382603679444543/25000000000000000),(7389880789382991/1000000000000000000)⟩ ⟨(13879/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_11 (13879/41600) (1000255066830769743/1000000000000000000) ⟨(331284997153754209/1000000000000000000),(1152979129346152777/1000000000000000000),(6986334647179157/62500000000000000),(73382603679444543/25000000000000000),(7978988136527661/1000000000000000000)⟩ ⟨(13879/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  LocalHeight.absolute pe context job10 s10_31 b010_11 (13879/41600) (1000255066830769743/1000000000000000000) ⟨(331284997153754209/1000000000000000000),(1152979129346152777/1000000000000000000),(30173088230457869/250000000000000000),(73382603679444543/25000000000000000),(2153764502342017/250000000000000000)⟩ ⟨(13879/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0206413268, Lean charge ≤ 0.0206413268. -/
def b010_12 : PairBlock :=
  ⟨.square (13907/41600) (332191216942242013/1000000000000000000) (581230162516415123/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(477/1600), (481/1600), (1000000000000000177/1000000000000000000), (21/50), (90697/500000), (165543161112105921/125000000000000000), (318946295964693/500000000000000000), 4, 3852630196, (16335709535631467/100000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (10320663388553379/500000000000000000)⟩

theorem b010_12_check : b010_12.check r 236 = true := by decide +kernel

def b010_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (229069121137612214523/2000000000000000000000), (21/50), (500000000000000088017397458719/500000000000000000000000000000), (83249031005666110289034910479/62500000000000000000000000000), (322998111296570321696507/250000000000000000000000000000)⟩
theorem b010_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332191216942242013/1000000000000000000):ℚ):ℝ)*ℓ + (((581230162516415123/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13907/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13907/41600) (477/1600) (3042/25) b010_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13907/41600) (477/1600) (3042/25) b010_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332191216942242013/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13907/41600) (477/1600) (3042/25) b010_12_w := by decide +kernel
  have ed : ((581230162516415123/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13907/41600) (477/1600) (3042/25) b010_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  LocalHeight.absolute pe context job10 s10_32 b010_12 (13907/41600) (1000255066830769743/1000000000000000000) ⟨(332191216942242013/1000000000000000000),(581230162516415123/500000000000000000),(181334749884813481/1000000000000000000),(2926854877119820277/1000000000000000000),(6434644632800723/500000000000000000)⟩ ⟨(13907/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_12 (13907/41600) (1000255066830769743/1000000000000000000) ⟨(332191216942242013/1000000000000000000),(581230162516415123/500000000000000000),(19579041385212141/100000000000000000),(2926854877119820277/1000000000000000000),(3473801178339109/250000000000000000)⟩ ⟨(13907/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_12 (13907/41600) (1000255066830769743/1000000000000000000) ⟨(332191216942242013/1000000000000000000),(581230162516415123/500000000000000000),(211398456063910681/1000000000000000000),(2926854877119820277/1000000000000000000),(3750726051013577/250000000000000000)⟩ ⟨(13907/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0177242592, Lean charge ≤ 0.0177242592. -/
def b010_13 : PairBlock :=
  ⟨.square (13827/41600) (66096574764728561/200000000000000000) (585498673643843087/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(477/1600), (481/1600), (1000000000000000177/1000000000000000000), (21/50), (90697/500000), (165543161112105921/125000000000000000), (318946295964693/500000000000000000), 4, 3852630196, (16335709535631467/100000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (17724259239357171/1000000000000000000)⟩

theorem b010_13_check : b010_13.check r 236 = true := by decide +kernel

def b010_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (271913631197012652311/2500000000000000000000), (21/50), (500000000000000088017397458719/500000000000000000000000000000), (166497904796539017818929901487/125000000000000000000000000000), (698401153660727023366171/500000000000000000000000000000)⟩
theorem b010_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66096574764728561/200000000000000000):ℚ):ℝ)*ℓ + (((585498673643843087/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13827/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13827/41600) (477/1600) (3042/25) b010_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13827/41600) (477/1600) (3042/25) b010_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66096574764728561/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13827/41600) (477/1600) (3042/25) b010_13_w := by decide +kernel
  have ed : ((585498673643843087/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13827/41600) (477/1600) (3042/25) b010_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  LocalHeight.absolute pe context job10 s10_35 b010_13 (13827/41600) (1000255066830769743/1000000000000000000) ⟨(66096574764728561/200000000000000000),(585498673643843087/500000000000000000),(17761032241622483/200000000000000000),(2940961095843565971/1000000000000000000),(1272668802253211/200000000000000000)⟩ ⟨(13827/41600),0,(5500804537686039/8000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  LocalHeight.absolute pe context job10 s10_36 b010_13 (13827/41600) (1000255066830769743/1000000000000000000) ⟨(66096574764728561/200000000000000000),(585498673643843087/500000000000000000),(47942270514022531/500000000000000000),(2940961095843565971/1000000000000000000),(6870617784184233/1000000000000000000)⟩ ⟨(13827/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_13 (13827/41600) (1000255066830769743/1000000000000000000) ⟨(66096574764728561/200000000000000000),(585498673643843087/500000000000000000),(103528275643949763/1000000000000000000),(2940961095843565971/1000000000000000000),(741833046473259/100000000000000000)⟩ ⟨(13827/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_13 (13827/41600) (1000255066830769743/1000000000000000000) ⟨(66096574764728561/200000000000000000),(585498673643843087/500000000000000000),(6986334647179157/62500000000000000),(2940961095843565971/1000000000000000000),(1001213220786697/125000000000000000)⟩ ⟨(13827/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  LocalHeight.absolute pe context job10 s10_39 b010_13 (13827/41600) (1000255066830769743/1000000000000000000) ⟨(66096574764728561/200000000000000000),(585498673643843087/500000000000000000),(30173088230457869/250000000000000000),(2940961095843565971/1000000000000000000),(4324112195297651/500000000000000000)⟩ ⟨(13827/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.018666456, Lean charge ≤ 0.018666456. -/
def b010_14 : PairBlock :=
  ⟨.square (2771/8320) (66272667286326293/200000000000000000) (590181634876143503/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(481/1600), (97/320), (100000000000000013/100000000000000000), (21/50), (89447/500000), (330882095984587347/250000000000000000), (705968005137551/1000000000000000000), 4, 2842136570, (2552454755897681/15625000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (9333228018202861/500000000000000000)⟩

theorem b010_14_check : b010_14.check r 236 = true := by decide +kernel

def b010_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (102437649169835563023/1000000000000000000000), (21/50), (1000000000000000129863211063583/1000000000000000000000000000000), (332995922443766323077736080003/250000000000000000000000000000), (1359185411225640754639999/1000000000000000000000000000000)⟩
theorem b010_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66272667286326293/200000000000000000):ℚ):ℝ)*ℓ + (((590181634876143503/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2771/8320):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2771/8320) (481/1600) (3042/25) b010_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2771/8320) (481/1600) (3042/25) b010_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66272667286326293/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2771/8320) (481/1600) (3042/25) b010_14_w := by decide +kernel
  have ed : ((590181634876143503/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2771/8320) (481/1600) (3042/25) b010_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  LocalHeight.absolute pe context job10 s10_40 b010_14 (2771/8320) (1000255066830769743/1000000000000000000) ⟨(66272667286326293/200000000000000000),(590181634876143503/500000000000000000),(181334749884813481/1000000000000000000),(1466354433596039851/500000000000000000),(12920713652500859/1000000000000000000)⟩ ⟨(2771/8320),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_14 (2771/8320) (1000255066830769743/1000000000000000000) ⟨(66272667286326293/200000000000000000),(590181634876143503/500000000000000000),(19579041385212141/100000000000000000),(1466354433596039851/500000000000000000),(6975364277654543/500000000000000000)⟩ ⟨(2771/8320),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_14 (2771/8320) (1000255066830769743/1000000000000000000) ⟨(66272667286326293/200000000000000000),(590181634876143503/500000000000000000),(211398456063910681/1000000000000000000),(1466354433596039851/500000000000000000),(3765713575469693/250000000000000000)⟩ ⟨(2771/8320),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  LocalHeight.absolute pe context job10 s10_43 b010_14 (2771/8320) (1000255066830769743/1000000000000000000) ⟨(66272667286326293/200000000000000000),(590181634876143503/500000000000000000),(228250741938563819/1000000000000000000),(1466354433596039851/500000000000000000),(16263636613679417/1000000000000000000)⟩ ⟨(2771/8320),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0158212025, Lean charge ≤ 0.0158212025. -/
def b010_15 : PairBlock :=
  ⟨.square (551/1664) (329631708763506647/1000000000000000000) (594466182535951427/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(481/1600), (97/320), (100000000000000013/100000000000000000), (21/50), (89447/500000), (330882095984587347/250000000000000000), (705968005137551/1000000000000000000), 4, 2842136570, (2552454755897681/15625000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (3955300617768941/250000000000000000)⟩

theorem b010_15_check : b010_15.check r 236 = true := by decide +kernel

def b010_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (120808532367340013127/1250000000000000000000), (21/50), (1000000000000000129863211063583/1000000000000000000000000000000), (33299559166156377043511792961/25000000000000000000000000000), (146944614540985496069013/100000000000000000000000000000)⟩
theorem b010_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329631708763506647/1000000000000000000):ℚ):ℝ)*ℓ + (((594466182535951427/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((551/1664):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (551/1664) (481/1600) (3042/25) b010_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (551/1664) (481/1600) (3042/25) b010_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329631708763506647/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (551/1664) (481/1600) (3042/25) b010_15_w := by decide +kernel
  have ed : ((594466182535951427/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (551/1664) (481/1600) (3042/25) b010_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  LocalHeight.absolute pe context job10 s10_44 b010_15 (551/1664) (1000255066830769743/1000000000000000000) ⟨(329631708763506647/1000000000000000000),(594466182535951427/500000000000000000),(47942270514022531/500000000000000000),(2947071654681199051/1000000000000000000),(6899140531958349/1000000000000000000)⟩ ⟨(551/1664),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_15 (551/1664) (1000255066830769743/1000000000000000000) ⟨(329631708763506647/1000000000000000000),(594466182535951427/500000000000000000),(103528275643949763/1000000000000000000),(2947071654681199051/1000000000000000000),(744912699211877/100000000000000000)⟩ ⟨(551/1664),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_15 (551/1664) (1000255066830769743/1000000000000000000) ⟨(329631708763506647/1000000000000000000),(594466182535951427/500000000000000000),(6986334647179157/62500000000000000),(2947071654681199051/1000000000000000000),(8042957334710433/1000000000000000000)⟩ ⟨(551/1664),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  LocalHeight.absolute pe context job10 s10_47 b010_15 (551/1664) (1000255066830769743/1000000000000000000) ⟨(329631708763506647/1000000000000000000),(594466182535951427/500000000000000000),(30173088230457869/250000000000000000),(2947071654681199051/1000000000000000000),(8684126711279583/1000000000000000000)⟩ ⟨(551/1664),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0145164485, Lean charge ≤ 0.0145164485. -/
def b010_16 : PairBlock :=
  ⟨.square (7952484766666666666666680433/24062272000000000000000041600) (164647814682692973/500000000000000000) (1204024541468348617/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(97/320), (304392605431/1000000000000), (31250000000000003/31250000000000000), (21/50), (17701/100000), (165356956105353849/125000000000000000), (381014631548717/500000000000000000), 4, 2259878301, (40839278309780739/250000000000000000), 20, [((97/640), (-346573590279972143/500000000000000000))]⟩,
   (97/320), 700, (14516448470567693/1000000000000000000)⟩

theorem b010_16_check : b010_16.check r 236 = true := by decide +kernel

def b010_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (864493097110938685233/10000000000000000000000), (21/50), (1000000000000000095801819155437/1000000000000000000000000000000), (6659909537340954798329164323/5000000000000000000000000000), (30154219681733890278559/20000000000000000000000000000)⟩
theorem b010_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164647814682692973/500000000000000000):ℚ):ℝ)*ℓ + (((1204024541468348617/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7952484766666666666666680433/24062272000000000000000041600):ℚ)*ℓ)) (Real.exp (((97/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3042/25) b010_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3042/25) b010_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164647814682692973/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3042/25) b010_16_w := by decide +kernel
  have ed : ((1204024541468348617/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3042/25) b010_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  LocalHeight.absolute pe context job10 s10_48 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000255066830769743/1000000000000000000) ⟨(164647814682692973/500000000000000000),(1204024541468348617/1000000000000000000),(47735555211657961/500000000000000000),(2948923630314469119/1000000000000000000),(85974809086329/12500000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(712940209991586339/1000000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000255066830769743/1000000000000000000) ⟨(164647814682692973/500000000000000000),(1204024541468348617/1000000000000000000),(51540943565908493/500000000000000000),(2948923630314469119/1000000000000000000),(1485256937244479/200000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(18520312557488697/25000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000255066830769743/1000000000000000000) ⟨(164647814682692973/500000000000000000),(1204024541468348617/1000000000000000000),(111299380593164323/1000000000000000000),(2948923630314469119/1000000000000000000),(1603658816661179/200000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(769774457762445823/1000000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  LocalHeight.absolute pe context job10 s10_51 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000255066830769743/1000000000000000000) ⟨(164647814682692973/500000000000000000),(1204024541468348617/1000000000000000000),(120171957121636103/1000000000000000000),(2948923630314469119/1000000000000000000),(34629989408113/4000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(799868676600531401/1000000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  LocalHeight.absolute pe context job10 s10_52 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000255066830769743/1000000000000000000) ⟨(164647814682692973/500000000000000000),(1204024541468348617/1000000000000000000),(30173088230457869/250000000000000000),(2948923630314469119/1000000000000000000),(8694988006005349/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job10.block.steps, PrimeHeightJob r job10 s := by
  intro s hs
  change s∈[s10_0,s10_1,s10_2,s10_3,s10_4,s10_5,s10_6,s10_7,s10_8,s10_9,s10_10,s10_11,s10_12,s10_13,s10_14,s10_15,s10_16,s10_17,s10_18,s10_19,s10_20,s10_21,s10_22,s10_23,s10_24,s10_25,s10_26,s10_27,s10_28,s10_29,s10_30,s10_31,s10_32,s10_33,s10_34,s10_35,s10_36,s10_37,s10_38,s10_39,s10_40,s10_41,s10_42,s10_43,s10_44,s10_45,s10_46,s10_47,s10_48,s10_49,s10_50,s10_51,s10_52] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s10_0_paid pe
  · exact s10_1_paid pe
  · exact s10_2_paid pe
  · exact s10_3_paid pe
  · exact s10_4_paid pe
  · exact s10_5_paid pe
  · exact s10_6_paid pe
  · exact s10_7_paid pe
  · exact s10_8_paid pe
  · exact s10_9_paid pe
  · exact s10_10_paid pe
  · exact s10_11_paid pe
  · exact s10_12_paid pe
  · exact s10_13_paid pe
  · exact s10_14_paid pe
  · exact s10_15_paid pe
  · exact s10_16_paid pe
  · exact s10_17_paid pe
  · exact s10_18_paid pe
  · exact s10_19_paid pe
  · exact s10_20_paid pe
  · exact s10_21_paid pe
  · exact s10_22_paid pe
  · exact s10_23_paid pe
  · exact s10_24_paid pe
  · exact s10_25_paid pe
  · exact s10_26_paid pe
  · exact s10_27_paid pe
  · exact s10_28_paid pe
  · exact s10_29_paid pe
  · exact s10_30_paid pe
  · exact s10_31_paid pe
  · exact s10_32_paid pe
  · exact s10_33_paid pe
  · exact s10_34_paid pe
  · exact s10_35_paid pe
  · exact s10_36_paid pe
  · exact s10_37_paid pe
  · exact s10_38_paid pe
  · exact s10_39_paid pe
  · exact s10_40_paid pe
  · exact s10_41_paid pe
  · exact s10_42_paid pe
  · exact s10_43_paid pe
  · exact s10_44_paid pe
  · exact s10_45_paid pe
  · exact s10_46_paid pe
  · exact s10_47_paid pe
  · exact s10_48_paid pe
  · exact s10_49_paid pe
  · exact s10_50_paid pe
  · exact s10_51_paid pe
  · exact s10_52_paid pe
#print axioms paid10
def s11_0 := job11.block.steps[0]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0159313372, Lean charge ≤ 0.0159313372. -/
def b011_17 : PairBlock :=
  ⟨.square (13777/41600) (82508072340622589/250000000000000000) (1207150943711412869/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (1000000000000000083/1000000000000000000), (21/50), (35027/200000), (330533273500874043/250000000000000000), (822242166375319/1000000000000000000), 3, 1798874088, (163324451266681217/1000000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (15931337150078409/1000000000000000000)⟩

theorem b011_17_check : b011_17.check r 236 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (843373133618956014681/10000000000000000000000), (21/50), (1000000000000000082108327710739/1000000000000000000000000000000), (166497800124723906427911875991/125000000000000000000000000000), (733291758697857362708003/500000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82508072340622589/250000000000000000):ℚ):ℝ)*ℓ + (((1207150943711412869/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13777/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82508072340622589/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_17_w := by decide +kernel
  have ed : ((1207150943711412869/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  LocalHeight.absolute pe context job11 s11_0 b011_17 (13777/41600) (1000255066830769743/1000000000000000000) ⟨(82508072340622589/250000000000000000),(1207150943711412869/1000000000000000000),(181334749884813481/1000000000000000000),(2942310843916130677/1000000000000000000),(6502648127041991/500000000000000000)⟩ ⟨(13777/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  LocalHeight.absolute pe context job11 s11_1 b011_17 (13777/41600) (1000255066830769743/1000000000000000000) ⟨(82508072340622589/250000000000000000),(1207150943711412869/1000000000000000000),(19579041385212141/100000000000000000),(2942310843916130677/1000000000000000000),(14042053922229481/1000000000000000000)⟩ ⟨(13777/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  LocalHeight.absolute pe context job11 s11_2 b011_17 (13777/41600) (1000255066830769743/1000000000000000000) ⟨(82508072340622589/250000000000000000),(1207150943711412869/1000000000000000000),(211398456063910681/1000000000000000000),(2942310843916130677/1000000000000000000),(7580729977330629/500000000000000000)⟩ ⟨(13777/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  LocalHeight.absolute pe context job11 s11_3 b011_17 (13777/41600) (1000255066830769743/1000000000000000000) ⟨(82508072340622589/250000000000000000),(1207150943711412869/1000000000000000000),(228250741938563819/1000000000000000000),(2942310843916130677/1000000000000000000),(16370102922970411/1000000000000000000)⟩ ⟨(13777/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0131814959, Lean charge ≤ 0.0131814959. -/
def b011_18 : PairBlock :=
  ⟨.square (13697/41600) (1641329105979619/5000000000000000) (1215768598412034951/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (1000000000000000083/1000000000000000000), (21/50), (35027/200000), (330533273500874043/250000000000000000), (822242166375319/1000000000000000000), 3, 1798874088, (163324451266681217/1000000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (13181495874424697/1000000000000000000)⟩

theorem b011_18_check : b011_18.check r 236 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (39256804526058883531/500000000000000000000), (21/50), (1000000000000000082108327710739/1000000000000000000000000000000), (166497621664992767134212230391/125000000000000000000000000000), (792778335744288595923203/500000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((1641329105979619/5000000000000000):ℚ):ℝ)*ℓ + (((1215768598412034951/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13697/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((1641329105979619/5000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_18_w := by decide +kernel
  have ed : ((1215768598412034951/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3042/25) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  LocalHeight.absolute pe context job11 s11_4 b011_18 (13697/41600) (1000255066830769743/1000000000000000000) ⟨(1641329105979619/5000000000000000),(1215768598412034951/1000000000000000000),(47942270514022531/500000000000000000),(2957069231150194231/1000000000000000000),(3472970317135367/500000000000000000)⟩ ⟨(13697/41600),0,(178620552480831171/250000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  LocalHeight.absolute pe context job11 s11_5 b011_18 (13697/41600) (1000255066830769743/1000000000000000000) ⟨(1641329105979619/5000000000000000),(1215768598412034951/1000000000000000000),(103528275643949763/1000000000000000000),(2957069231150194231/1000000000000000000),(1874914477561517/250000000000000000)⟩ ⟨(13697/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  LocalHeight.absolute pe context job11 s11_6 b011_18 (13697/41600) (1000255066830769743/1000000000000000000) ⟨(1641329105979619/5000000000000000),(1215768598412034951/1000000000000000000),(6986334647179157/62500000000000000),(2957069231150194231/1000000000000000000),(1619503296449399/200000000000000000)⟩ ⟨(13697/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  LocalHeight.absolute pe context job11 s11_7 b011_18 (13697/41600) (1000255066830769743/1000000000000000000) ⟨(1641329105979619/5000000000000000),(1215768598412034951/1000000000000000000),(30173088230457869/250000000000000000),(2957069231150194231/1000000000000000000),(8743035211070097/1000000000000000000)⟩ ⟨(13697/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0142605926, Lean charge ≤ 0.0142605926. -/
def b011_19 : PairBlock :=
  ⟨.square (549/1664) (41135339832104939/125000000000000000) (244953563573097369/200000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(491/1600), (99/320), (1000000000000000061/1000000000000000000), (21/50), (43161/250000), (330271022689018959/250000000000000000), (909659103660347/1000000000000000000), 3, 1328507435, (20415558812835823/125000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (713029629458523/50000000000000000)⟩

theorem b011_19_check : b011_19.check r 236 = true := by decide +kernel

def b011_19_w : Q5.RestrictedCheck.SlabWit := ⟨26, (144867201123457513077/2000000000000000000000), (21/50), (1000000000000000060702305176499/1000000000000000000000000000000), (332995371430548340003893225591/250000000000000000000000000000), (1542856483886665368924803/1000000000000000000000000000000)⟩
theorem b011_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41135339832104939/125000000000000000):ℚ):ℝ)*ℓ + (((244953563573097369/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((549/1664):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (549/1664) (491/1600) (3042/25) b011_19_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (549/1664) (491/1600) (3042/25) b011_19_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41135339832104939/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (549/1664) (491/1600) (3042/25) b011_19_w := by decide +kernel
  have ed : ((244953563573097369/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (549/1664) (491/1600) (3042/25) b011_19_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_19 (549/1664) (1000255066830769743/1000000000000000000) ⟨(41135339832104939/125000000000000000),(244953563573097369/200000000000000000),(181334749884813481/1000000000000000000),(1474652639493750953/500000000000000000),(13067091983964021/1000000000000000000)⟩ ⟨(549/1664),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_19 (549/1664) (1000255066830769743/1000000000000000000) ⟨(41135339832104939/125000000000000000),(244953563573097369/200000000000000000),(19579041385212141/100000000000000000),(1474652639493750953/500000000000000000),(352719397276197/25000000000000000)⟩ ⟨(549/1664),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_19 (549/1664) (1000255066830769743/1000000000000000000) ⟨(41135339832104939/125000000000000000),(244953563573097369/200000000000000000),(211398456063910681/1000000000000000000),(1474652639493750953/500000000000000000),(15233500872887251/1000000000000000000)⟩ ⟨(549/1664),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_19 (549/1664) (1000255066830769743/1000000000000000000) ⟨(41135339832104939/125000000000000000),(244953563573097369/200000000000000000),(228250741938563819/1000000000000000000),(1474652639493750953/500000000000000000),(3289577361442109/200000000000000000)⟩ ⟨(549/1664),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_19 (549/1664) (1000255066830769743/1000000000000000000) ⟨(41135339832104939/125000000000000000),(244953563573097369/200000000000000000),(123223230116104289/500000000000000000),(1474652639493750953/500000000000000000),(17759081295902783/1000000000000000000)⟩ ⟨(549/1664),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0115804832, Lean charge ≤ 0.0115804832. -/
def b011_20 : PairBlock :=
  ⟨.square (2729/8320) (327293337115811301/1000000000000000000) (616709074563140383/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(491/1600), (99/320), (1000000000000000061/1000000000000000000), (21/50), (43161/250000), (330271022689018959/250000000000000000), (909659103660347/1000000000000000000), 3, 1328507435, (20415558812835823/125000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (723780197991343/62500000000000000)⟩

theorem b011_20_check : b011_20.check r 236 = true := by decide +kernel

def b011_20_w : Q5.RestrictedCheck.SlabWit := ⟨26, (83234709158045277203/1250000000000000000000), (21/50), (1000000000000000060702305176499/1000000000000000000000000000000), (332994995948688582216260794251/250000000000000000000000000000), (1668017103805927913068583/1000000000000000000000000000000)⟩
theorem b011_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327293337115811301/1000000000000000000):ℚ):ℝ)*ℓ + (((616709074563140383/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2729/8320):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2729/8320) (491/1600) (3042/25) b011_20_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2729/8320) (491/1600) (3042/25) b011_20_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327293337115811301/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2729/8320) (491/1600) (3042/25) b011_20_w := by decide +kernel
  have ed : ((616709074563140383/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2729/8320) (491/1600) (3042/25) b011_20_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_20 (2729/8320) (1000255066830769743/1000000000000000000) ⟨(327293337115811301/1000000000000000000),(616709074563140383/500000000000000000),(103528275643949763/1000000000000000000),(1482166543167079617/500000000000000000),(7536483864465337/1000000000000000000)⟩ ⟨(2729/8320),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_20 (2729/8320) (1000255066830769743/1000000000000000000) ⟨(327293337115811301/1000000000000000000),(616709074563140383/500000000000000000),(6986334647179157/62500000000000000),(1482166543167079617/500000000000000000),(1017159766502841/125000000000000000)⟩ ⟨(2729/8320),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_20 (2729/8320) (1000255066830769743/1000000000000000000) ⟨(327293337115811301/1000000000000000000),(616709074563140383/500000000000000000),(30173088230457869/250000000000000000),(1482166543167079617/500000000000000000),(4392983292255269/500000000000000000)⟩ ⟨(2729/8320),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0126980263, Lean charge ≤ 0.0126980263. -/
def b011_21 : PairBlock :=
  ⟨.square (13673/41600) (65617539205835007/200000000000000000) (1242393256614682329/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(99/320), (499/1600), (200000000000000009/200000000000000000), (21/50), (5317/31250), (164989894150932393/125000000000000000), (503368616355869/500000000000000000), 3, 980057616, (163324496658473227/1000000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (3174506580990367/250000000000000000)⟩

theorem b011_21_check : b011_21.check r 236 = true := by decide +kernel

def b011_21_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302620318594546548911/5000000000000000000000), (21/50), (1000000000000000044780898417719/1000000000000000000000000000000), (332995130711408584225106655039/250000000000000000000000000000), (1623096197138591631114987/1000000000000000000000000000000)⟩
theorem b011_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((65617539205835007/200000000000000000):ℚ):ℝ)*ℓ + (((1242393256614682329/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13673/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13673/41600) (99/320) (3042/25) b011_21_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13673/41600) (99/320) (3042/25) b011_21_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((65617539205835007/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13673/41600) (99/320) (3042/25) b011_21_w := by decide +kernel
  have ed : ((1242393256614682329/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13673/41600) (99/320) (3042/25) b011_21_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_21 (13673/41600) (1000255066830769743/1000000000000000000) ⟨(65617539205835007/200000000000000000),(1242393256614682329/1000000000000000000),(181334749884813481/1000000000000000000),(2956729736266598547/1000000000000000000),(3283212987541499/250000000000000000)⟩ ⟨(13673/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_21 (13673/41600) (1000255066830769743/1000000000000000000) ⟨(65617539205835007/200000000000000000),(1242393256614682329/1000000000000000000),(19579041385212141/100000000000000000),(2956729736266598547/1000000000000000000),(1772472264703097/125000000000000000)⟩ ⟨(13673/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_21 (13673/41600) (1000255066830769743/1000000000000000000) ⟨(65617539205835007/200000000000000000),(1242393256614682329/1000000000000000000),(211398456063910681/1000000000000000000),(2956729736266598547/1000000000000000000),(15310163262940691/1000000000000000000)⟩ ⟨(13673/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_21 (13673/41600) (1000255066830769743/1000000000000000000) ⟨(65617539205835007/200000000000000000),(1242393256614682329/1000000000000000000),(228250741938563819/1000000000000000000),(2956729736266598547/1000000000000000000),(8265330289144283/500000000000000000)⟩ ⟨(13673/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_21 (13673/41600) (1000255066830769743/1000000000000000000) ⟨(65617539205835007/200000000000000000),(1242393256614682329/1000000000000000000),(123223230116104289/500000000000000000),(2956729736266598547/1000000000000000000),(17848453635764619/1000000000000000000)⟩ ⟨(13673/41600),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0100864183, Lean charge ≤ 0.0100864183. -/
def b011_22 : PairBlock :=
  ⟨.square (13593/41600) (326275389761355929/1000000000000000000) (250215302083482167/200000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(99/320), (499/1600), (200000000000000009/200000000000000000), (21/50), (5317/31250), (164989894150932393/125000000000000000), (503368616355869/500000000000000000), 3, 980057616, (163324496658473227/1000000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (252160457456197/25000000000000000)⟩

theorem b011_22_check : b011_22.check r 236 = true := by decide +kernel

def b011_22_w : Q5.RestrictedCheck.SlabWit := ⟨26, (546559327450755420579/10000000000000000000000), (21/50), (1000000000000000044780898417719/1000000000000000000000000000000), (166497367850886108336696129981/125000000000000000000000000000), (877383037963887767956673/500000000000000000000000000000)⟩
theorem b011_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((326275389761355929/1000000000000000000):ℚ):ℝ)*ℓ + (((250215302083482167/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13593/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13593/41600) (99/320) (3042/25) b011_22_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13593/41600) (99/320) (3042/25) b011_22_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((326275389761355929/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13593/41600) (99/320) (3042/25) b011_22_w := by decide +kernel
  have ed : ((250215302083482167/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13593/41600) (99/320) (3042/25) b011_22_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_22 (13593/41600) (1000255066830769743/1000000000000000000) ⟨(326275389761355929/1000000000000000000),(250215302083482167/200000000000000000),(103528275643949763/1000000000000000000),(1486016801965028943/500000000000000000),(7575624737950179/1000000000000000000)⟩ ⟨(13593/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_22 (13593/41600) (1000255066830769743/1000000000000000000) ⟨(326275389761355929/1000000000000000000),(250215302083482167/200000000000000000),(6986334647179157/62500000000000000),(1486016801965028943/500000000000000000),(4089769621029083/500000000000000000)⟩ ⟨(13593/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_22 (13593/41600) (1000255066830769743/1000000000000000000) ⟨(326275389761355929/1000000000000000000),(250215302083482167/200000000000000000),(30173088230457869/250000000000000000),(1486016801965028943/500000000000000000),(8831596670464523/1000000000000000000)⟩ ⟨(13593/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0112530155, Lean charge ≤ 0.0112530155. -/
def b011_23 : PairBlock :=
  ⟨.square (13621/41600) (327046252295806819/1000000000000000000) (629971698107017407/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(499/1600), (503/1600), (500000000000000017/500000000000000000), (21/50), (41911/250000), (329657473601979621/250000000000000000), (1114175466006793/1000000000000000000), 3, 723001547, (163324532113694013/1000000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (2250603094885449/200000000000000000)⟩

theorem b011_23_check : b011_23.check r 236 = true := by decide +kernel

def b011_23_w : Q5.RestrictedCheck.SlabWit := ⟨26, (486653646743479809981/10000000000000000000000), (21/50), (100000000000000003303546475323/100000000000000000000000000000), (332994877473129848263047285057/250000000000000000000000000000), (1707508956717245650904981/1000000000000000000000000000000)⟩
theorem b011_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327046252295806819/1000000000000000000):ℚ):ℝ)*ℓ + (((629971698107017407/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13621/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13621/41600) (499/1600) (3042/25) b011_23_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13621/41600) (499/1600) (3042/25) b011_23_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327046252295806819/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13621/41600) (499/1600) (3042/25) b011_23_w := by decide +kernel
  have ed : ((629971698107017407/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13621/41600) (499/1600) (3042/25) b011_23_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_23 (13621/41600) (1000255066830769743/1000000000000000000) ⟨(327046252295806819/1000000000000000000),(629971698107017407/500000000000000000),(181334749884813481/1000000000000000000),(2964604992664725847/1000000000000000000),(6601395115369243/500000000000000000)⟩ ⟨(13621/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_23 (13621/41600) (1000255066830769743/1000000000000000000) ⟨(327046252295806819/1000000000000000000),(629971698107017407/500000000000000000),(19579041385212141/100000000000000000),(2964604992664725847/1000000000000000000),(14255291745906679/1000000000000000000)⟩ ⟨(13621/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_23 (13621/41600) (1000255066830769743/1000000000000000000) ⟨(327046252295806819/1000000000000000000),(629971698107017407/500000000000000000),(211398456063910681/1000000000000000000),(2964604992664725847/1000000000000000000),(3847924173781797/250000000000000000)⟩ ⟨(13621/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_23 (13621/41600) (1000255066830769743/1000000000000000000) ⟨(327046252295806819/1000000000000000000),(629971698107017407/500000000000000000),(228250741938563819/1000000000000000000),(2964604992664725847/1000000000000000000),(16618693701783751/1000000000000000000)⟩ ⟨(13621/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_23 (13621/41600) (1000255066830769743/1000000000000000000) ⟨(327046252295806819/1000000000000000000),(629971698107017407/500000000000000000),(123223230116104289/500000000000000000),(2964604992664725847/1000000000000000000),(8971752296845293/500000000000000000)⟩ ⟨(13621/41600),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00870070197, Lean charge ≤ 0.00870070197. -/
def b011_24 : PairBlock :=
  ⟨.square (13541/41600) (13008444756574339/40000000000000000) (253731964241907203/200000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(499/1600), (503/1600), (500000000000000017/500000000000000000), (21/50), (41911/250000), (329657473601979621/250000000000000000), (1114175466006793/1000000000000000000), 3, 723001547, (163324532113694013/1000000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (271896936646613/31250000000000000)⟩

theorem b011_24_check : b011_24.check r 236 = true := by decide +kernel

def b011_24_w : Q5.RestrictedCheck.SlabWit := ⟨26, (85549530419646687313/2000000000000000000000), (21/50), (100000000000000003303546475323/100000000000000000000000000000), (41624307740016379076813836497/31250000000000000000000000000), (230753327873641062054501/125000000000000000000000000000)⟩
theorem b011_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((13008444756574339/40000000000000000):ℚ):ℝ)*ℓ + (((253731964241907203/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13541/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13541/41600) (499/1600) (3042/25) b011_24_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13541/41600) (499/1600) (3042/25) b011_24_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((13008444756574339/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13541/41600) (499/1600) (3042/25) b011_24_w := by decide +kernel
  have ed : ((253731964241907203/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13541/41600) (499/1600) (3042/25) b011_24_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_24 (13541/41600) (1000255066830769743/1000000000000000000) ⟨(13008444756574339/40000000000000000),(253731964241907203/200000000000000000),(103528275643949763/1000000000000000000),(2980191030525512477/1000000000000000000),(7617201471339373/1000000000000000000)⟩ ⟨(13541/41600),0,(742414786491079589/1000000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_24 (13541/41600) (1000255066830769743/1000000000000000000) ⟨(13008444756574339/40000000000000000),(253731964241907203/200000000000000000),(6986334647179157/62500000000000000),(2980191030525512477/1000000000000000000),(8224430394151521/1000000000000000000)⟩ ⟨(13541/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_24 (13541/41600) (1000255066830769743/1000000000000000000) ⟨(13008444756574339/40000000000000000),(253731964241907203/200000000000000000),(30173088230457869/250000000000000000),(2980191030525512477/1000000000000000000),(8880066460464727/1000000000000000000)⟩ ⟨(13541/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00991538083, Lean charge ≤ 0.00991538083. -/
def b011_25 : PairBlock :=
  ⟨.square (13569/41600) (8148973859635457/25000000000000000) (1277419941456312639/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(503/1600), (507/1600), (40000000000000001/40000000000000000), (21/50), (20643/125000), (41162595215247603/31250000000000000), (154134928250799/125000000000000000), 3, 533367863, (81662290087336551/500000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (9915380832375707/1000000000000000000)⟩

theorem b011_25_check : b011_25.check r 236 = true := by decide +kernel

def b011_25_w : Q5.RestrictedCheck.SlabWit := ⟨26, (18428175012365797221/500000000000000000000), (21/50), (500000000000000012185351009283/500000000000000000000000000000), (332994611064626219447234262327/250000000000000000000000000000), (1796311791260184255245891/1000000000000000000000000000000)⟩
theorem b011_25_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((8148973859635457/25000000000000000):ℚ):ℝ)*ℓ + (((1277419941456312639/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13569/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13569/41600) (503/1600) (3042/25) b011_25_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13569/41600) (503/1600) (3042/25) b011_25_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((8148973859635457/25000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13569/41600) (503/1600) (3042/25) b011_25_w := by decide +kernel
  have ed : ((1277419941456312639/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13569/41600) (503/1600) (3042/25) b011_25_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(181334749884813481/1000000000000000000),(2972932830549194893/1000000000000000000),(6638477282049079/500000000000000000)⟩ ⟨(13569/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(19579041385212141/100000000000000000),(2972932830549194893/1000000000000000000),(44798025999771/3125000000000000)⟩ ⟨(13569/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(211398456063910681/1000000000000000000),(2972932830549194893/1000000000000000000),(15478156822472901/1000000000000000000)⟩ ⟨(13569/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(228250741938563819/1000000000000000000),(2972932830549194893/1000000000000000000),(16712046267276449/1000000000000000000)⟩ ⟨(13569/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(123223230116104289/500000000000000000),(2972932830549194893/1000000000000000000),(2255537381186119/125000000000000000)⟩ ⟨(13569/41600),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_25 (13569/41600) (1000255066830769743/1000000000000000000) ⟨(8148973859635457/25000000000000000),(1277419941456312639/1000000000000000000),(33261588355172403/125000000000000000),(2972932830549194893/1000000000000000000),(9741378254347371/500000000000000000)⟩ ⟨(13569/41600),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00741963585, Lean charge ≤ 0.00741963585. -/
def b011_26 : PairBlock :=
  ⟨.square (13489/41600) (16205054464152917/50000000000000000) (321542447249534303/250000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(503/1600), (507/1600), (40000000000000001/40000000000000000), (21/50), (20643/125000), (41162595215247603/31250000000000000), (154134928250799/125000000000000000), 3, 533367863, (81662290087336551/500000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (3709817927369713/500000000000000000)⟩

theorem b011_26_check : b011_26.check r 236 = true := by decide +kernel

def b011_26_w : Q5.RestrictedCheck.SlabWit := ⟨26, (77357773371146109759/2500000000000000000000), (21/50), (500000000000000012185351009283/500000000000000000000000000000), (16649708694993064855533413301/12500000000000000000000000000), (97101668978381488862233/50000000000000000000000000000)⟩
theorem b011_26_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16205054464152917/50000000000000000):ℚ):ℝ)*ℓ + (((321542447249534303/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13489/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13489/41600) (503/1600) (3042/25) b011_26_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13489/41600) (503/1600) (3042/25) b011_26_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16205054464152917/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13489/41600) (503/1600) (3042/25) b011_26_w := by decide +kernel
  have ed : ((321542447249534303/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13489/41600) (503/1600) (3042/25) b011_26_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_26 (13489/41600) (1000255066830769743/1000000000000000000) ⟨(16205054464152917/50000000000000000),(321542447249534303/250000000000000000),(6986334647179157/62500000000000000),(2988807403430151177/1000000000000000000),(4135991729387187/500000000000000000)⟩ ⟨(13489/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_26 (13489/41600) (1000255066830769743/1000000000000000000) ⟨(16205054464152917/50000000000000000),(321542447249534303/250000000000000000),(30173088230457869/250000000000000000),(2988807403430151177/1000000000000000000),(8931410365636567/1000000000000000000)⟩ ⟨(13489/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00868146368, Lean charge ≤ 0.00868146368. -/
def b011_27 : PairBlock :=
  ⟨.square (13517/41600) (324826355818693437/1000000000000000000) (647412281097693899/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(507/1600), (511/1600), (500000000000000009/500000000000000000), (21/50), (40661/250000), (328905981820916391/250000000000000000), (1364672726361203/1000000000000000000), 3, 393472571, (81662322661633253/500000000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (1736292735567789/200000000000000000)⟩

theorem b011_27_check : b011_27.check r 236 = true := by decide +kernel

def b011_27_w : Q5.RestrictedCheck.SlabWit := ⟨26, (62739724677906344717/2500000000000000000000), (21/50), (1000000000000000017978591229587/1000000000000000000000000000000), (8324858270023765033374159657/6250000000000000000000000000), (47243325411655541946781/25000000000000000000000000000)⟩
theorem b011_27_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324826355818693437/1000000000000000000):ℚ):ℝ)*ℓ + (((647412281097693899/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13517/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13517/41600) (507/1600) (3042/25) b011_27_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13517/41600) (507/1600) (3042/25) b011_27_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324826355818693437/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13517/41600) (507/1600) (3042/25) b011_27_w := by decide +kernel
  have ed : ((647412281097693899/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13517/41600) (507/1600) (3042/25) b011_27_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(181334749884813481/1000000000000000000),(1490857746808301231/500000000000000000),(834712427192837/62500000000000000)⟩ ⟨(13517/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(19579041385212141/100000000000000000),(1490857746808301231/500000000000000000),(14420066020123039/1000000000000000000)⟩ ⟨(13517/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(211398456063910681/1000000000000000000),(1490857746808301231/500000000000000000),(15569606463450673/1000000000000000000)⟩ ⟨(13517/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(228250741938563819/1000000000000000000),(1490857746808301231/500000000000000000),(1050674131313099/62500000000000000)⟩ ⟨(13517/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(123223230116104289/500000000000000000),(1490857746808301231/500000000000000000),(2268863779547837/125000000000000000)⟩ ⟨(13517/41600),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_27 (13517/41600) (1000255066830769743/1000000000000000000) ⟨(324826355818693437/1000000000000000000),(647412281097693899/500000000000000000),(33261588355172403/125000000000000000),(1490857746808301231/500000000000000000),(1959786653816483/100000000000000000)⟩ ⟨(13517/41600),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00624824388, Lean charge ≤ 0.00624824388. -/
def b011_28 : PairBlock :=
  ⟨.square (13437/41600) (161472926106451509/500000000000000000) (651804043186924369/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(507/1600), (511/1600), (500000000000000009/500000000000000000), (21/50), (40661/250000), (328905981820916391/250000000000000000), (1364672726361203/1000000000000000000), 3, 393472571, (81662322661633253/500000000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (6248243876063419/1000000000000000000)⟩

theorem b011_28_check : b011_28.check r 236 = true := by decide +kernel

def b011_28_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2993723947303837397/156250000000000000000), (21/50), (1000000000000000017978591229587/1000000000000000000000000000000), (332993870900451184207378021407/250000000000000000000000000000), (2043033182938597540659531/1000000000000000000000000000000)⟩
theorem b011_28_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((161472926106451509/500000000000000000):ℚ):ℝ)*ℓ + (((651804043186924369/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13437/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13437/41600) (507/1600) (3042/25) b011_28_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13437/41600) (507/1600) (3042/25) b011_28_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((161472926106451509/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13437/41600) (507/1600) (3042/25) b011_28_w := by decide +kernel
  have ed : ((651804043186924369/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13437/41600) (507/1600) (3042/25) b011_28_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_28 (13437/41600) (1000255066830769743/1000000000000000000) ⟨(161472926106451509/500000000000000000),(651804043186924369/500000000000000000),(6986334647179157/62500000000000000),(2997885230153868767/1000000000000000000),(832223420989383/100000000000000000)⟩ ⟨(13437/41600),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_28 (13437/41600) (1000255066830769743/1000000000000000000) ⟨(161472926106451509/500000000000000000),(651804043186924369/500000000000000000),(30173088230457869/250000000000000000),(2997885230153868767/1000000000000000000),(359426680471211/40000000000000000)⟩ ⟨(13437/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00755393949, Lean charge ≤ 0.00755393949. -/
def b011_29 : PairBlock :=
  ⟨.square (2693/8320) (323648997113940523/1000000000000000000) (131215889452210751/100000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(511/1600), (103/320), (500000000000000007/500000000000000000), (21/50), (10009/62500), (328469071308474339/250000000000000000), (1510309563841887/1000000000000000000), 3, 290269952, (81662366817406799/500000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (1888484872077709/250000000000000000)⟩

theorem b011_29_check : b011_29.check r 236 = true := by decide +kernel

def b011_29_w : Q5.RestrictedCheck.SlabWit := ⟨26, (16728596275641004563/1250000000000000000000), (21/50), (50000000000000000663152301387/50000000000000000000000000000), (66598807192306737374541661503/50000000000000000000000000000), (397602564420875152779499/200000000000000000000000000000)⟩
theorem b011_29_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((323648997113940523/1000000000000000000):ℚ):ℝ)*ℓ + (((131215889452210751/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2693/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2693/8320) (511/1600) (3042/25) b011_29_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2693/8320) (511/1600) (3042/25) b011_29_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((323648997113940523/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2693/8320) (511/1600) (3042/25) b011_29_w := by decide +kernel
  have ed : ((131215889452210751/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2693/8320) (511/1600) (3042/25) b011_29_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(181334749884813481/1000000000000000000),(1495477843400810159/500000000000000000),(2687636632369607/200000000000000000)⟩ ⟨(2693/8320),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(19579041385212141/100000000000000000),(1495477843400810159/500000000000000000),(14509449757148749/1000000000000000000)⟩ ⟨(2693/8320),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(211398456063910681/1000000000000000000),(1495477843400810159/500000000000000000),(3916528925817089/250000000000000000)⟩ ⟨(2693/8320),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(228250741938563819/1000000000000000000),(1495477843400810159/500000000000000000),(16914988875251479/1000000000000000000)⟩ ⟨(2693/8320),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(123223230116104289/500000000000000000),(1495477843400810159/500000000000000000),(18263419859090529/1000000000000000000)⟩ ⟨(2693/8320),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_29 (2693/8320) (1000255066830769743/1000000000000000000) ⟨(323648997113940523/1000000000000000000),(131215889452210751/100000000000000000),(33261588355172403/125000000000000000),(1495477843400810159/500000000000000000),(19719345215618023/1000000000000000000)⟩ ⟨(2693/8320),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00517877986, Lean charge ≤ 0.00517877986. -/
def b011_30 : PairBlock :=
  ⟨.square (2677/8320) (160872973045305459/500000000000000000) (1320976352198524079/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(511/1600), (103/320), (500000000000000007/500000000000000000), (21/50), (10009/62500), (328469071308474339/250000000000000000), (1510309563841887/1000000000000000000), 3, 290269952, (81662366817406799/500000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (5178779856480103/1000000000000000000)⟩

theorem b011_30_check : b011_30.check r 236 = true := by decide +kernel

def b011_30_w : Q5.RestrictedCheck.SlabWit := ⟨26, (37119138646335099051/5000000000000000000000), (21/50), (50000000000000000663152301387/50000000000000000000000000000), (33299355214287688890686233647/25000000000000000000000000000), (214928570770369771255451/100000000000000000000000000000)⟩
theorem b011_30_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((160872973045305459/500000000000000000):ℚ):ℝ)*ℓ + (((1320976352198524079/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2677/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2677/8320) (511/1600) (3042/25) b011_30_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2677/8320) (511/1600) (3042/25) b011_30_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((160872973045305459/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2677/8320) (511/1600) (3042/25) b011_30_w := by decide +kernel
  have ed : ((1320976352198524079/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2677/8320) (511/1600) (3042/25) b011_30_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_30 (2677/8320) (1000255066830769743/1000000000000000000) ⟨(160872973045305459/500000000000000000),(1320976352198524079/1000000000000000000),(6986334647179157/62500000000000000),(3007427488925033503/1000000000000000000),(8375222386362147/1000000000000000000)⟩ ⟨(2677/8320),0,(385719691509005977/500000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_30 (2677/8320) (1000255066830769743/1000000000000000000) ⟨(160872973045305459/500000000000000000),(1320976352198524079/1000000000000000000),(30173088230457869/250000000000000000),(3007427488925033503/1000000000000000000),(9042879305654401/1000000000000000000)⟩ ⟨(2677/8320),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00653071605, Lean charge ≤ 0.00653071605. -/
def b011_31 : PairBlock :=
  ⟨.square (13413/41600) (80606851544252147/250000000000000000) (1329424541895203479/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(103/320), (519/1600), (100000000000000001/100000000000000000), (21/50), (39411/250000), (163992767018894181/125000000000000000), (835744327035273/500000000000000000), 3, 214136007, (5103901667021383/31250000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (103/320), 700, (1306143210240927/200000000000000000)⟩

theorem b011_31_check : b011_31.check r 236 = true := by decide +kernel

def b011_31_w : Q5.RestrictedCheck.SlabWit := ⟨26, (17162262168721318907/10000000000000000000000), (21/50), (250000000000000002446081393247/250000000000000000000000000000), (166496862894165672702702103089/125000000000000000000000000000), (1045701944775765765965637/500000000000000000000000000000)⟩
theorem b011_31_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80606851544252147/250000000000000000):ℚ):ℝ)*ℓ + (((1329424541895203479/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13413/41600):ℚ)*ℓ)) (Real.exp (((103/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13413/41600) (103/320) (3042/25) b011_31_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13413/41600) (103/320) (3042/25) b011_31_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((80606851544252147/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13413/41600) (103/320) (3042/25) b011_31_w := by decide +kernel
  have ed : ((1329424541895203479/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13413/41600) (103/320) (3042/25) b011_31_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(181334749884813481/1000000000000000000),(750164144351605601/250000000000000000),(6762687001665087/500000000000000000)⟩ ⟨(13413/41600),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(19579041385212141/100000000000000000),(750164144351605601/250000000000000000),(1460359128792951/100000000000000000)⟩ ⟨(13413/41600),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(211398456063910681/1000000000000000000),(750164144351605601/250000000000000000),(15767762019178271/1000000000000000000)⟩ ⟨(13413/41600),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(228250741938563819/1000000000000000000),(750164144351605601/250000000000000000),(4256184560898691/250000000000000000)⟩ ⟨(13413/41600),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(123223230116104289/500000000000000000),(750164144351605601/250000000000000000),(18381918239911581/1000000000000000000)⟩ ⟨(13413/41600),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(33261588355172403/125000000000000000),(750164144351605601/250000000000000000),(19847290063676641/1000000000000000000)⟩ ⟨(13413/41600),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_31 (13413/41600) (1000255066830769743/1000000000000000000) ⟨(80606851544252147/250000000000000000),(1329424541895203479/1000000000000000000),(5746102302906479/20000000000000000),(750164144351605601/250000000000000000),(171435828505181/8000000000000000)⟩ ⟨(13413/41600),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00431736496, Lean charge ≤ 0.00431736496. -/
def b011_32 : PairBlock :=
  ⟨.square (13333/41600) (80126201923076923/250000000000000000) (1331972867230398901/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(103/320), (519/1600), (100000000000000001/100000000000000000), (21/50), (158329/1000000), (164061468175118223/125000000000000000), (812843941627259/500000000000000000), 3, 232749358, (40831204211235029/250000000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (13333/41600), 700, (4317364955895721/1000000000000000000)⟩

theorem b011_32_check : b011_32.check r 236 = true := by decide +kernel

theorem b011_32_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80126201923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1331972867230398901/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13333/41600):ℚ)*ℓ)) (Real.exp (((13333/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (13333/41600) (3042/25) (332993216807599725284672048253/250000000000000000000000000000) (2261064133424905109317249/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (13333/41600) (3042/25) (332993216807599725284672048253/250000000000000000000000000000) (2261064133424905109317249/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_32 (13333/41600) (1000255066830769743/1000000000000000000) ⟨(80126201923076923/250000000000000000),(1331972867230398901/1000000000000000000),(30173088230457869/250000000000000000),(3017878851707000543/1000000000000000000),(9105780260854641/1000000000000000000)⟩ ⟨(13333/41600),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_32_check rfl (b011_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00606745216, Lean charge ≤ 0.00606745216. -/
def b011_33 : PairBlock :=
  ⟨.square (5159159633333333333333342267/16041514666666666666666694400) (64322599711282459/200000000000000000) (1331974059797474841/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(519/1600), (163002386059/500000000000), (125000000000000001/125000000000000000), (21/50), (981/6250), (81961117445012283/62500000000000000), (429627518329239/250000000000000000), 3, 197035170, (10207805809796311/62500000000000000), 20, [((519/3200), (-346573590279972143/500000000000000000))]⟩,
   (5159159633333333333333342267/16041514666666666666666694400), 700, (3033726082490381/500000000000000000)⟩

theorem b011_33_check : b011_33.check r 236 = true := by decide +kernel

theorem b011_33_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64322599711282459/200000000000000000):ℚ):ℝ)*ℓ + (((1331974059797474841/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ)) (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5159159633333333333333342267/16041514666666666666666694400) (3042/25) (332993514949368710274396108897/250000000000000000000000000000) (2161683543763241867963701/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5159159633333333333333342267/16041514666666666666666694400) (3042/25) (332993514949368710274396108897/250000000000000000000000000000) (2161683543763241867963701/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331974059797474841/1000000000000000000),(14032060948463377/62500000000000000),(3007819454905305999/1000000000000000000),(2103243738624653/125000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(109329621682511781/100000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331974059797474841/1000000000000000000),(1515067035988959/6250000000000000),(3007819454905305999/1000000000000000000),(9083641437259701/500000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(568019235547398027/500000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331974059797474841/1000000000000000000),(52347050246625101/200000000000000000),(3007819454905305999/1000000000000000000),(19615544372108257/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(118045172748808821/100000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331974059797474841/1000000000000000000),(70650072850314621/250000000000000000),(3007819454905305999/1000000000000000000),(2117925854249829/100000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(153325164198305427/125000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331974059797474841/1000000000000000000),(152564326593025367/500000000000000000),(3007819454905305999/1000000000000000000),(22867629054832901/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(127455511094346781/100000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0039065013, Lean charge ≤ 0.0039065013. -/
def b011_34 : PairBlock :=
  ⟨.square (5128310566666666666666675547/16041514666666666666666694400) (79922480408333843/250000000000000000) (1331971955459279559/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(519/1600), (163002386059/500000000000), (125000000000000001/125000000000000000), (21/50), (157921/1000000), (41005194607965147/31250000000000000), (206601797344951/125000000000000000), 3, 221476551, (40831209554408511/250000000000000000), 20, [((519/3200), (-346573590279972143/500000000000000000))]⟩,
   (5128310566666666666666675547/16041514666666666666666694400), 700, (3906501297447477/1000000000000000000)⟩

theorem b011_34_check : b011_34.check r 236 = true := by decide +kernel

theorem b011_34_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79922480408333843/250000000000000000):ℚ):ℝ)*ℓ + (((1331971955459279559/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5128310566666666666666675547/16041514666666666666666694400):ℚ)*ℓ)) (Real.exp (((5128310566666666666666675547/16041514666666666666666694400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5128310566666666666666675547/16041514666666666666666694400) (3042/25) (166496494432409944974772796529/125000000000000000000000000000) (1168522530018341742401157/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5128310566666666666666675547/16041514666666666666666694400) (3042/25) (166496494432409944974772796529/125000000000000000000000000000) (1168522530018341742401157/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_34 (5128310566666666666666675547/16041514666666666666666694400) (1000255066830769743/1000000000000000000) ⟨(79922480408333843/250000000000000000),(1331971955459279559/1000000000000000000),(30173088230457869/250000000000000000),(3025318866602734189/1000000000000000000),(4575360084851893/500000000000000000)⟩ ⟨(5128310566666666666666675547/16041514666666666666666694400),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b011_34_check rfl (b011_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job11.block.steps, PrimeHeightJob r job11 s := by
  intro s hs
  change s∈[s11_0,s11_1,s11_2,s11_3,s11_4,s11_5,s11_6,s11_7,s11_8,s11_9,s11_10,s11_11,s11_12,s11_13,s11_14,s11_15,s11_16,s11_17,s11_18,s11_19,s11_20,s11_21,s11_22,s11_23,s11_24,s11_25,s11_26,s11_27,s11_28,s11_29,s11_30,s11_31,s11_32,s11_33,s11_34,s11_35,s11_36,s11_37,s11_38,s11_39,s11_40,s11_41,s11_42,s11_43,s11_44,s11_45,s11_46,s11_47,s11_48,s11_49,s11_50,s11_51,s11_52,s11_53,s11_54,s11_55,s11_56,s11_57,s11_58,s11_59,s11_60,s11_61,s11_62,s11_63,s11_64,s11_65,s11_66,s11_67,s11_68,s11_69] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_0_paid pe
  · exact s11_1_paid pe
  · exact s11_2_paid pe
  · exact s11_3_paid pe
  · exact s11_4_paid pe
  · exact s11_5_paid pe
  · exact s11_6_paid pe
  · exact s11_7_paid pe
  · exact s11_8_paid pe
  · exact s11_9_paid pe
  · exact s11_10_paid pe
  · exact s11_11_paid pe
  · exact s11_12_paid pe
  · exact s11_13_paid pe
  · exact s11_14_paid pe
  · exact s11_15_paid pe
  · exact s11_16_paid pe
  · exact s11_17_paid pe
  · exact s11_18_paid pe
  · exact s11_19_paid pe
  · exact s11_20_paid pe
  · exact s11_21_paid pe
  · exact s11_22_paid pe
  · exact s11_23_paid pe
  · exact s11_24_paid pe
  · exact s11_25_paid pe
  · exact s11_26_paid pe
  · exact s11_27_paid pe
  · exact s11_28_paid pe
  · exact s11_29_paid pe
  · exact s11_30_paid pe
  · exact s11_31_paid pe
  · exact s11_32_paid pe
  · exact s11_33_paid pe
  · exact s11_34_paid pe
  · exact s11_35_paid pe
  · exact s11_36_paid pe
  · exact s11_37_paid pe
  · exact s11_38_paid pe
  · exact s11_39_paid pe
  · exact s11_40_paid pe
  · exact s11_41_paid pe
  · exact s11_42_paid pe
  · exact s11_43_paid pe
  · exact s11_44_paid pe
  · exact s11_45_paid pe
  · exact s11_46_paid pe
  · exact s11_47_paid pe
  · exact s11_48_paid pe
  · exact s11_49_paid pe
  · exact s11_50_paid pe
  · exact s11_51_paid pe
  · exact s11_52_paid pe
  · exact s11_53_paid pe
  · exact s11_54_paid pe
  · exact s11_55_paid pe
  · exact s11_56_paid pe
  · exact s11_57_paid pe
  · exact s11_58_paid pe
  · exact s11_59_paid pe
  · exact s11_60_paid pe
  · exact s11_61_paid pe
  · exact s11_62_paid pe
  · exact s11_63_paid pe
  · exact s11_64_paid pe
  · exact s11_65_paid pe
  · exact s11_66_paid pe
  · exact s11_67_paid pe
  · exact s11_68_paid pe
  · exact s11_69_paid pe
#print axioms paid11
def s12_0 := job12.block.steps[0]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00544845549, Lean charge ≤ 0.00544845549. -/
def b012_35 : PairBlock :=
  ⟨.square (26657/83200) (64079326923076923/200000000000000000) (133197274792383489/100000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(326004772117/1000000000000), (1051/3200), (500000000000000003/500000000000000000), (21/50), (2443/15625), (81928937830969131/62500000000000000), (440354056343623/250000000000000000), 3, 182984381, (81662465522295107/500000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (26657/83200), 700, (2724227746135307/500000000000000000)⟩

theorem b012_35_check : b012_35.check r 236 = true := by decide +kernel

theorem b012_35_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((133197274792383489/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26657/83200):ℚ)*ℓ)) (Real.exp (((26657/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26657/83200) (3042/25) (332993186980958722656147819351/250000000000000000000000000000) (2271006347092447950726883/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26657/83200) (3042/25) (332993186980958722656147819351/250000000000000000000000000000) (2271006347092447950726883/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  LocalHeight.absolute pe context job12 s12_0 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(181334749884813481/1000000000000000000),(1509432189312607091/500000000000000000),(6844976742593489/500000000000000000)⟩ ⟨(26657/83200),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  LocalHeight.absolute pe context job12 s12_1 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(19579041385212141/100000000000000000),(1509432189312607091/500000000000000000),(14781290735414231/1000000000000000000)⟩ ⟨(26657/83200),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  LocalHeight.absolute pe context job12 s12_2 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(211398456063910681/1000000000000000000),(1509432189312607091/500000000000000000),(15959627331185083/1000000000000000000)⟩ ⟨(26657/83200),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  LocalHeight.absolute pe context job12 s12_3 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(228250741938563819/1000000000000000000),(1509432189312607091/500000000000000000),(17231898696103409/1000000000000000000)⟩ ⟨(26657/83200),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  LocalHeight.absolute pe context job12 s12_4 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(123223230116104289/500000000000000000),(1509432189312607091/500000000000000000),(14884474506121/800000000000000)⟩ ⟨(26657/83200),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  LocalHeight.absolute pe context job12 s12_5 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(33261588355172403/125000000000000000),(1509432189312607091/500000000000000000),(4017759179329869/200000000000000000)⟩ ⟨(26657/83200),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  LocalHeight.absolute pe context job12 s12_6 b012_35 (26657/83200) (1000255066830769743/1000000000000000000) ⟨(64079326923076923/200000000000000000),(133197274792383489/100000000000000000),(5746102302906479/20000000000000000),(1509432189312607091/500000000000000000),(21690236785250463/1000000000000000000)⟩ ⟨(26657/83200),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00328862844, Lean charge ≤ 0.00328862844. -/
def b012_36 : PairBlock :=
  ⟨.square (26497/83200) (79618389423076923/250000000000000000) (1331970537162962097/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(326004772117/1000000000000), (1051/3200), (500000000000000003/500000000000000000), (21/50), (157313/1000000), (327917759093503167/250000000000000000), (1694080302165611/1000000000000000000), 3, 205682821, (40831218025559221/250000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (26497/83200), 700, (3288628435696099/1000000000000000000)⟩

theorem b012_36_check : b012_36.check r 236 = true := by decide +kernel

theorem b012_36_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79618389423076923/250000000000000000):ℚ):ℝ)*ℓ + (((1331970537162962097/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26497/83200):ℚ)*ℓ)) (Real.exp (((26497/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26497/83200) (3042/25) (83248158572685131084352473121/62500000000000000000000000000) (613809104956305215842293/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26497/83200) (3042/25) (83248158572685131084352473121/62500000000000000000000000000) (613809104956305215842293/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  LocalHeight.absolute pe context job12 s12_7 b012_36 (26497/83200) (1000255066830769743/1000000000000000000) ⟨(79618389423076923/250000000000000000),(1331970537162962097/1000000000000000000),(30173088230457869/250000000000000000),(3036492929029485529/1000000000000000000),(921842255925973/100000000000000000)⟩ ⟨(26497/83200),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00481162755, Lean charge ≤ 0.00481162755. -/
def b012_37 : PairBlock :=
  ⟨.square (26553/83200) (63829326923076923/200000000000000000) (1331971330618466669/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(1051/3200), (1059/3200), (200000000000000001/200000000000000000), (21/50), (155727/1000000), (327580083292843071/250000000000000000), (1806638902385643/1000000000000000000), 3, 169584410, (163324973247992029/1000000000000000000), 20, [((1051/6400), (-346573590279972143/500000000000000000))]⟩,
   (26553/83200), 700, (1202906887712247/250000000000000000)⟩

theorem b012_37_check : b012_37.check r 236 = true := by decide +kernel

theorem b012_37_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331971330618466669/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26553/83200):ℚ)*ℓ)) (Real.exp (((26553/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26553/83200) (3042/25) (332992832654616667263159475599/250000000000000000000000000000) (2389115127777578946841467/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26553/83200) (3042/25) (332992832654616667263159475599/250000000000000000000000000000) (2389115127777578946841467/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  LocalHeight.absolute pe context job12 s12_8 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(181334749884813481/1000000000000000000),(1515149781769130543/500000000000000000),(13793833271744399/1000000000000000000)⟩ ⟨(26553/83200),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  LocalHeight.absolute pe context job12 s12_9 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(19579041385212141/100000000000000000),(1515149781769130543/500000000000000000),(14893451622469067/1000000000000000000)⟩ ⟨(26553/83200),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_10 := job12.block.steps[10]'(by decide +kernel)
theorem s12_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_10 :=
  LocalHeight.absolute pe context job12 s12_10 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(211398456063910681/1000000000000000000),(1515149781769130543/500000000000000000),(16080729472437307/1000000000000000000)⟩ ⟨(26553/83200),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_11 := job12.block.steps[11]'(by decide +kernel)
theorem s12_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_11 :=
  LocalHeight.absolute pe context job12 s12_11 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(228250741938563819/1000000000000000000),(1515149781769130543/500000000000000000),(4340663717864957/250000000000000000)⟩ ⟨(26553/83200),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_12 := job12.block.steps[12]'(by decide +kernel)
theorem s12_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_12 :=
  LocalHeight.absolute pe context job12 s12_12 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(123223230116104289/500000000000000000),(1515149781769130543/500000000000000000),(9373386471743687/500000000000000000)⟩ ⟨(26553/83200),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_13 := job12.block.steps[13]'(by decide +kernel)
theorem s12_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_13 :=
  LocalHeight.absolute pe context job12 s12_13 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(33261588355172403/125000000000000000),(1515149781769130543/500000000000000000),(10120615147754807/500000000000000000)⟩ ⟨(26553/83200),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_14 := job12.block.steps[14]'(by decide +kernel)
theorem s12_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_14 :=
  LocalHeight.absolute pe context job12 s12_14 b012_37 (26553/83200) (1000255066830769743/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331971330618466669/1000000000000000000),(5746102302906479/20000000000000000),(1515149781769130543/500000000000000000),(5463705741661907/250000000000000000)⟩ ⟨(26553/83200),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_15 := job12.block.steps[15]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00264807656, Lean charge ≤ 0.00264807656. -/
def b012_38 : PairBlock :=
  ⟨.square (26393/83200) (79305889423076923/250000000000000000) (665984502441007129/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(1051/3200), (1059/3200), (200000000000000001/200000000000000000), (21/50), (9793/62500), (327787277418759597/250000000000000000), (1737574193746801/1000000000000000000), 3, 190620641, (10207806853013211/62500000000000000), 20, [((1051/6400), (-346573590279972143/500000000000000000))]⟩,
   (26393/83200), 700, (2648076557213337/1000000000000000000)⟩

theorem b012_38_check : b012_38.check r 236 = true := by decide +kernel

theorem b012_38_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79305889423076923/250000000000000000):ℚ):ℝ)*ℓ + (((665984502441007129/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26393/83200):ℚ)*ℓ)) (Real.exp (((26393/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26393/83200) (3042/25) (166496125610251782282824789811/125000000000000000000000000000) (1291463249405905725070063/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26393/83200) (3042/25) (166496125610251782282824789811/125000000000000000000000000000) (1291463249405905725070063/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_15 :=
  LocalHeight.absolute pe context job12 s12_15 b012_38 (26393/83200) (1000255066830769743/1000000000000000000) ⟨(79305889423076923/250000000000000000),(665984502441007129/500000000000000000),(30173088230457869/250000000000000000),(609612463838383333/200000000000000000),(185775659477379/20000000000000000)⟩ ⟨(26393/83200),0,(801598691863287047/1000000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_16 := job12.block.steps[16]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00416763882, Lean charge ≤ 0.00416763882. -/
def b012_39 : PairBlock :=
  ⟨.square (26449/83200) (63579326923076923/200000000000000000) (41624057487592271/31250000000000000) (1000255066830769743/1000000000000000000),
   ⟨(1059/3200), (1067/3200), (250000000000000001/250000000000000000), (21/50), (77551/500000), (163720466057431209/125000000000000000), (926511314189597/500000000000000000), 3, 157165721, (81662509393081411/500000000000000000), 20, [((1059/6400), (-346573590279972143/500000000000000000))]⟩,
   (26449/83200), 700, (4167638815056023/1000000000000000000)⟩

theorem b012_39_check : b012_39.check r 236 = true := by decide +kernel

theorem b012_39_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63579326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((41624057487592271/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26449/83200):ℚ)*ℓ)) (Real.exp (((26449/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26449/83200) (3042/25) (33299245990073816822959533477/25000000000000000000000000000) (251336642061059013488841/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26449/83200) (3042/25) (33299245990073816822959533477/25000000000000000000000000000) (251336642061059013488841/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_16 :=
  LocalHeight.absolute pe context job12 s12_16 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(181334749884813481/1000000000000000000),(1520910857148265157/500000000000000000),(2779779995114661/200000000000000000)⟩ ⟨(26449/83200),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_17 := job12.block.steps[17]'(by decide +kernel)
theorem s12_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_17 :=
  LocalHeight.absolute pe context job12 s12_17 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(19579041385212141/100000000000000000),(1520910857148265157/500000000000000000),(7503447022799903/500000000000000000)⟩ ⟨(26449/83200),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_18 := job12.block.steps[18]'(by decide +kernel)
theorem s12_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_18 :=
  LocalHeight.absolute pe context job12 s12_18 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(211398456063910681/1000000000000000000),(1520910857148265157/500000000000000000),(8101607655701167/500000000000000000)⟩ ⟨(26449/83200),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_19 := job12.block.steps[19]'(by decide +kernel)
theorem s12_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_19 :=
  LocalHeight.absolute pe context job12 s12_19 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(228250741938563819/1000000000000000000),(1520910857148265157/500000000000000000),(17494905050298801/1000000000000000000)⟩ ⟨(26449/83200),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_20 := job12.block.steps[20]'(by decide +kernel)
theorem s12_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_20 :=
  LocalHeight.absolute pe context job12 s12_20 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(123223230116104289/500000000000000000),(1520910857148265157/500000000000000000),(377791317138871/20000000000000000)⟩ ⟨(26449/83200),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_21 := job12.block.steps[21]'(by decide +kernel)
theorem s12_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_21 :=
  LocalHeight.absolute pe context job12 s12_21 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(33261588355172403/125000000000000000),(1520910857148265157/500000000000000000),(20395406390485861/1000000000000000000)⟩ ⟨(26449/83200),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_22 := job12.block.steps[22]'(by decide +kernel)
theorem s12_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_22 :=
  LocalHeight.absolute pe context job12 s12_22 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(5746102302906479/20000000000000000),(1520910857148265157/500000000000000000),(22021289688887453/1000000000000000000)⟩ ⟨(26449/83200),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_23 := job12.block.steps[23]'(by decide +kernel)
theorem s12_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_23 :=
  LocalHeight.absolute pe context job12 s12_23 b012_39 (26449/83200) (1000255066830769743/1000000000000000000) ⟨(63579326923076923/200000000000000000),(41624057487592271/31250000000000000),(62041707319602241/200000000000000000),(1520910857148265157/500000000000000000),(23776785334766191/1000000000000000000)⟩ ⟨(26449/83200),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_24 := job12.block.steps[24]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0035268394, Lean charge ≤ 0.0035268394. -/
def b012_40 : PairBlock :=
  ⟨.square (5269/16640) (63329326923076923/200000000000000000) (665984135521915691/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(1067/3200), (43/128), (1000000000000000003/1000000000000000000), (21/50), (154477/1000000), (32729820836346789/25000000000000000), (190059721217737/100000000000000000), 3, 145656455, (408312669806507/2500000000000000), 20, [((1067/6400), (-346573590279972143/500000000000000000))]⟩,
   (5269/16640), 700, (3526839397161363/1000000000000000000)⟩

theorem b012_40_check : b012_40.check r 236 = true := by decide +kernel

theorem b012_40_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63329326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665984135521915691/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5269/16640):ℚ)*ℓ)) (Real.exp (((5269/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5269/16640) (3042/25) (332992067760957845742359930907/250000000000000000000000000000) (2644079680718085880023031/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5269/16640) (3042/25) (332992067760957845742359930907/250000000000000000000000000000) (2644079680718085880023031/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_24 :=
  LocalHeight.absolute pe context job12 s12_24 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(181334749884813481/1000000000000000000),(7633579567638463/2500000000000000),(14005171750760969/1000000000000000000)⟩ ⟨(5269/16640),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_25 := job12.block.steps[25]'(by decide +kernel)
theorem s12_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_25 :=
  LocalHeight.absolute pe context job12 s12_25 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(19579041385212141/100000000000000000),(7633579567638463/2500000000000000),(15121637606103291/1000000000000000000)⟩ ⟨(5269/16640),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_26 := job12.block.steps[26]'(by decide +kernel)
theorem s12_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_26 :=
  LocalHeight.absolute pe context job12 s12_26 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(211398456063910681/1000000000000000000),(7633579567638463/2500000000000000),(8163553005977697/500000000000000000)⟩ ⟨(5269/16640),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_27 := job12.block.steps[27]'(by decide +kernel)
theorem s12_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_27 :=
  LocalHeight.absolute pe context job12 s12_27 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(228250741938563819/1000000000000000000),(7633579567638463/2500000000000000),(881433604181987/50000000000000000)⟩ ⟨(5269/16640),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_28 := job12.block.steps[28]'(by decide +kernel)
theorem s12_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_28 :=
  LocalHeight.absolute pe context job12 s12_28 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(123223230116104289/500000000000000000),(7633579567638463/2500000000000000),(761359861827173/40000000000000000)⟩ ⟨(5269/16640),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_29 := job12.block.steps[29]'(by decide +kernel)
theorem s12_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_29 :=
  LocalHeight.absolute pe context job12 s12_29 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(33261588355172403/125000000000000000),(7633579567638463/2500000000000000),(5137837705273869/250000000000000000)⟩ ⟨(5269/16640),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_30 := job12.block.steps[30]'(by decide +kernel)
theorem s12_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_30 :=
  LocalHeight.absolute pe context job12 s12_30 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(5746102302906479/20000000000000000),(7633579567638463/2500000000000000),(2218966571513937/100000000000000000)⟩ ⟨(5269/16640),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_31 := job12.block.steps[31]'(by decide +kernel)
theorem s12_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_31 :=
  LocalHeight.absolute pe context job12 s12_31 b012_40 (5269/16640) (1000255066830769743/1000000000000000000) ⟨(63329326923076923/200000000000000000),(665984135521915691/500000000000000000),(62041707319602241/200000000000000000),(7633579567638463/2500000000000000),(23958583979998719/1000000000000000000)⟩ ⟨(5269/16640),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_32 := job12.block.steps[32]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00287551087, Lean charge ≤ 0.00287551087. -/
def b012_41 : PairBlock :=
  ⟨.square (26241/83200) (63079326923076923/200000000000000000) (166495827613534189/125000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(43/128), (1083/3200), (500000000000000001/500000000000000000), (21/50), (38463/250000), (163575910158126903/125000000000000000), (974696613957699/500000000000000000), 3, 134990013, (163325120941644149/1000000000000000000), 20, [((43/256), (-346573590279972143/500000000000000000))]⟩,
   (26241/83200), 700, (575102174214199/200000000000000000)⟩

theorem b012_41_check : b012_41.check r 236 = true := by decide +kernel

theorem b012_41_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((166495827613534189/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26241/83200):ℚ)*ℓ)) (Real.exp (((26241/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26241/83200) (3042/25) (332991655227068378064467867847/250000000000000000000000000000) (2781590977207311844044051/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26241/83200) (3042/25) (332991655227068378064467867847/250000000000000000000000000000) (2781590977207311844044051/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_32 :=
  LocalHeight.absolute pe context job12 s12_32 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(181334749884813481/1000000000000000000),(191570682078611831/62500000000000000),(7056333549988743/500000000000000000)⟩ ⟨(26241/83200),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_33 := job12.block.steps[33]'(by decide +kernel)
theorem s12_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_33 :=
  LocalHeight.absolute pe context job12 s12_33 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(19579041385212141/100000000000000000),(191570682078611831/62500000000000000),(15237702281647549/1000000000000000000)⟩ ⟨(26241/83200),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_34 := job12.block.steps[34]'(by decide +kernel)
theorem s12_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_34 :=
  LocalHeight.absolute pe context job12 s12_34 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(211398456063910681/1000000000000000000),(191570682078611831/62500000000000000),(3290484628869299/200000000000000000)⟩ ⟨(26241/83200),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_35 := job12.block.steps[35]'(by decide +kernel)
theorem s12_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_35 :=
  LocalHeight.absolute pe context job12 s12_35 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(228250741938563819/1000000000000000000),(191570682078611831/62500000000000000),(1776397926127227/100000000000000000)⟩ ⟨(26241/83200),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_36 := job12.block.steps[36]'(by decide +kernel)
theorem s12_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_36 :=
  LocalHeight.absolute pe context job12 s12_36 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(123223230116104289/500000000000000000),(191570682078611831/62500000000000000),(4795022539025597/250000000000000000)⟩ ⟨(26241/83200),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_37 := job12.block.steps[37]'(by decide +kernel)
theorem s12_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_37 :=
  LocalHeight.absolute pe context job12 s12_37 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(33261588355172403/125000000000000000),(191570682078611831/62500000000000000),(4141818147674061/200000000000000000)⟩ ⟨(26241/83200),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_38 := job12.block.steps[38]'(by decide +kernel)
theorem s12_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_38 :=
  LocalHeight.absolute pe context job12 s12_38 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(5746102302906479/20000000000000000),(191570682078611831/62500000000000000),(22359980360864229/1000000000000000000)⟩ ⟨(26241/83200),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_39 := job12.block.steps[39]'(by decide +kernel)
theorem s12_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_39 :=
  LocalHeight.absolute pe context job12 s12_39 b012_41 (26241/83200) (1000255066830769743/1000000000000000000) ⟨(63079326923076923/200000000000000000),(166495827613534189/125000000000000000),(62041707319602241/200000000000000000),(191570682078611831/62500000000000000),(2414247578778917/100000000000000000)⟩ ⟨(26241/83200),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b012_41_check rfl (b012_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_40 := job12.block.steps[40]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00224073267, Lean charge ≤ 0.00224073267. -/
def b012_42 : PairBlock :=
  ⟨.square (26137/83200) (62829326923076923/200000000000000000) (665982442476856719/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(1083/3200), (1091/3200), (500000000000000001/500000000000000000), (21/50), (153227/1000000), (65400334779185889/50000000000000000), (399888406938037/200000000000000000), 3, 125104676, (163325178150072289/1000000000000000000), 20, [((1083/6400), (-346573590279972143/500000000000000000))]⟩,
   (26137/83200), 700, (1120366333750611/500000000000000000)⟩

theorem b012_42_check : b012_42.check r 236 = true := by decide +kernel

theorem b012_42_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((62829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665982442476856719/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26137/83200):ℚ)*ℓ)) (Real.exp (((26137/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26137/83200) (3042/25) (66598244247685671902337280449/50000000000000000000000000000) (585250771442699220906517/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26137/83200) (3042/25) (66598244247685671902337280449/50000000000000000000000000000) (585250771442699220906517/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_40 :=
  LocalHeight.absolute pe context job12 s12_40 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(181334749884813481/1000000000000000000),(3076919999929501129/1000000000000000000),(1777675610318497/125000000000000000)⟩ ⟨(26137/83200),0,(982556745610543361/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_41 := job12.block.steps[41]'(by decide +kernel)
theorem s12_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_41 :=
  LocalHeight.absolute pe context job12 s12_41 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(19579041385212141/100000000000000000),(3076919999929501129/1000000000000000000),(15355108434987501/1000000000000000000)⟩ ⟨(26137/83200),0,(255242414148458897/250000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_42 := job12.block.steps[42]'(by decide +kernel)
theorem s12_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_42 :=
  LocalHeight.absolute pe context job12 s12_42 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(211398456063910681/1000000000000000000),(3076919999929501129/1000000000000000000),(8289594347305473/500000000000000000)⟩ ⟨(26137/83200),0,(1060884314663799587/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_43 := job12.block.steps[43]'(by decide +kernel)
theorem s12_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_43 :=
  LocalHeight.absolute pe context job12 s12_43 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(228250741938563819/1000000000000000000),(3076919999929501129/1000000000000000000),(17900850321916931/1000000000000000000)⟩ ⟨(26137/83200),0,(137794928800148821/125000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_44 := job12.block.steps[44]'(by decide +kernel)
theorem s12_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_44 :=
  LocalHeight.absolute pe context job12 s12_44 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(123223230116104289/500000000000000000),(3076919999929501129/1000000000000000000),(2415984039917409/125000000000000000)⟩ ⟨(26137/83200),0,(1145456009668255011/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_45 := job12.block.steps[45]'(by decide +kernel)
theorem s12_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_45 :=
  LocalHeight.absolute pe context job12 s12_45 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(33261588355172403/125000000000000000),(3076919999929501129/1000000000000000000),(10434326908350951/500000000000000000)⟩ ⟨(26137/83200),0,(1190237443342421883/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_46 := job12.block.steps[46]'(by decide +kernel)
theorem s12_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_46 :=
  LocalHeight.absolute pe context job12 s12_46 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(5746102302906479/20000000000000000),(3076919999929501129/1000000000000000000),(5633065876650961/250000000000000000)⟩ ⟨(26137/83200),0,(1236769600558119259/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_47 := job12.block.steps[47]'(by decide +kernel)
theorem s12_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_47 :=
  LocalHeight.absolute pe context job12 s12_47 b012_42 (26137/83200) (1000255066830769743/1000000000000000000) ⟨(62829326923076923/200000000000000000),(665982442476856719/500000000000000000),(62041707319602241/200000000000000000),(3076919999929501129/1000000000000000000),(24328493020699747/1000000000000000000)⟩ ⟨(26137/83200),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b012_42_check rfl (b012_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_48 := job12.block.steps[48]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00107155569, Lean charge ≤ 0.00107155569. -/
def b012_43 : PairBlock :=
  ⟨.square (467420033333333333333334143/1503892000000000000000002600) (155403457606441597/500000000000000000) (332989947771355447/250000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(326004772117/1000000000000), (173808469403/500000000000), (500000000000000003/500000000000000000), (21/50), (151557/1000000), (163290649863074583/125000000000000000), (1069783378975139/500000000000000000), 3, 102099231, (163325354176730209/1000000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (467420033333333333333334143/1503892000000000000000002600), 700, (1071555693149843/1000000000000000000)⟩

theorem b012_43_check : b012_43.check r 236 = true := by decide +kernel

theorem b012_43_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((155403457606441597/500000000000000000):ℚ):ℝ)*ℓ + (((332989947771355447/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ)) (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (467420033333333333333334143/1503892000000000000000002600) (3042/25) (66597989554271089404638141769/50000000000000000000000000000) (670148576303531787286077/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (467420033333333333333334143/1503892000000000000000002600) (3042/25) (66597989554271089404638141769/50000000000000000000000000000) (670148576303531787286077/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_48 :=
  LocalHeight.absolute pe context job12 s12_48 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(4063133961255741/62500000000000000),(1554433635355072359/500000000000000000),(40663241629271/7812500000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(588311969909970099/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_49 := job12.block.steps[49]'(by decide +kernel)
theorem s12_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_49 :=
  LocalHeight.absolute pe context job12 s12_49 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(35096314647521173/500000000000000000),(1554433635355072359/500000000000000000),(1404954831829381/250000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(4775874527829057/7812500000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_50 := job12.block.steps[50]'(by decide +kernel)
theorem s12_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_50 :=
  LocalHeight.absolute pe context job12 s12_50 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(9473531650562473/125000000000000000),(1554433635355072359/500000000000000000),(1213564143186653/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(635211089633937223/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_51 := job12.block.steps[51]'(by decide +kernel)
theorem s12_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_51 :=
  LocalHeight.absolute pe context job12 s12_51 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(5114371855595827/62500000000000000),(1554433635355072359/500000000000000000),(6551535929587121/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(660044573451247511/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_52 := job12.block.steps[52]'(by decide +kernel)
theorem s12_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_52 :=
  LocalHeight.absolute pe context job12 s12_52 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(88353278813846171/1000000000000000000),(1554433635355072359/500000000000000000),(3536906003498263/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(685848918653959631/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_53 := job12.block.steps[53]'(by decide +kernel)
theorem s12_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_53 :=
  LocalHeight.absolute pe context job12 s12_53 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(95396635422296161/1000000000000000000),(1554433635355072359/500000000000000000),(76377229474313/10000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(712662080924675287/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_54 := job12.block.steps[54]'(by decide +kernel)
theorem s12_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_54 :=
  LocalHeight.absolute pe context job12 s12_54 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(5150073756214871/50000000000000000),(1554433635355072359/500000000000000000),(329863512143219/40000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(148104699963561349/200000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_55 := job12.block.steps[55]'(by decide +kernel)
theorem s12_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_55 :=
  LocalHeight.absolute pe context job12 s12_55 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(1390156978652421/12500000000000000),(1554433635355072359/500000000000000000),(4451995108374147/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(384737078385663153/500000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_56 := job12.block.steps[56]'(by decide +kernel)
theorem s12_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_56 :=
  LocalHeight.absolute pe context job12 s12_56 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(24015642702144149/200000000000000000),(1554433635355072359/500000000000000000),(1201724938669897/125000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(399778317693238283/500000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_57 := job12.block.steps[57]'(by decide +kernel)
theorem s12_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_57 :=
  LocalHeight.absolute pe context job12 s12_57 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(64825311014081457/500000000000000000),(1554433635355072359/500000000000000000),(10380193458917351/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(830815184064107051/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_58 := job12.block.steps[58]'(by decide +kernel)
theorem s12_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_58 :=
  LocalHeight.absolute pe context job12 s12_58 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(17498265610427331/125000000000000000),(1554433635355072359/500000000000000000),(11207682887463577/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(172659156217953839/200000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_59 := job12.block.steps[59]'(by decide +kernel)
theorem s12_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_59 :=
  LocalHeight.absolute pe context job12 s12_59 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(6045822180666247/40000000000000000),(1554433635355072359/500000000000000000),(302528455281423/25000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(448523101131651747/500000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_60 := job12.block.steps[60]'(by decide +kernel)
theorem s12_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_60 :=
  LocalHeight.absolute pe context job12 s12_60 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(163194592815344593/1000000000000000000),(1554433635355072359/500000000000000000),(13065818106947061/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(466058045586197699/500000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_61 := job12.block.steps[61]'(by decide +kernel)
theorem s12_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_61 :=
  LocalHeight.absolute pe context job12 s12_61 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(137659498205499/781250000000000),(1554433635355072359/500000000000000000),(14107400462959741/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1937114064426931/2000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_62 := job12.block.steps[62]'(by decide +kernel)
theorem s12_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_62 :=
  LocalHeight.absolute pe context job12 s12_62 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(190250820546292133/1000000000000000000),(1554433635355072359/500000000000000000),(15232015798268229/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(201284525293460129/200000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_63 := job12.block.steps[63]'(by decide +kernel)
theorem s12_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_63 :=
  LocalHeight.absolute pe context job12 s12_63 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(102708628418230699/500000000000000000),(1554433635355072359/500000000000000000),(4111570836311543/250000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(261442142635257913/250000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_64 := job12.block.steps[64]'(by decide +kernel)
theorem s12_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_64 :=
  LocalHeight.absolute pe context job12 s12_64 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(110896366399506509/500000000000000000),(1554433635355072359/500000000000000000),(8878675004488679/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(271663184623106627/250000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_65 := job12.block.steps[65]'(by decide +kernel)
theorem s12_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_65 :=
  LocalHeight.absolute pe context job12 s12_65 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(239473630794405787/1000000000000000000),(1554433635355072359/500000000000000000),(19172932432328123/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(282283816739250433/250000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_66 := job12.block.steps[66]'(by decide +kernel)
theorem s12_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_66 :=
  LocalHeight.absolute pe context job12 s12_66 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(258564016602939723/1000000000000000000),(1554433635355072359/500000000000000000),(20701362414367913/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1173278643603165579/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_67 := job12.block.steps[67]'(by decide +kernel)
theorem s12_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_67 :=
  LocalHeight.absolute pe context job12 s12_67 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(279176251932482331/1000000000000000000),(1554433635355072359/500000000000000000),(174622155855161/7812500000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1219147799045502027/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_68 := job12.block.steps[68]'(by decide +kernel)
theorem s12_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_68 :=
  LocalHeight.absolute pe context job12 s12_68 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(75357913938538653/250000000000000000),(1554433635355072359/500000000000000000),(24133466175659641/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(316702550587847759/250000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_69 := job12.block.steps[69]'(by decide +kernel)
theorem s12_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_69 :=
  LocalHeight.absolute pe context job12 s12_69 b012_43 (467420033333333333333334143/1503892000000000000000002600) (1000255066830769743/1000000000000000000) ⟨(155403457606441597/500000000000000000),(332989947771355447/250000000000000000),(62041707319602241/200000000000000000),(1554433635355072359/500000000000000000),(12418083971072429/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b012_43_check rfl (b012_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job12.block.steps, PrimeHeightJob r job12 s := by
  intro s hs
  change s∈[s12_0,s12_1,s12_2,s12_3,s12_4,s12_5,s12_6,s12_7,s12_8,s12_9,s12_10,s12_11,s12_12,s12_13,s12_14,s12_15,s12_16,s12_17,s12_18,s12_19,s12_20,s12_21,s12_22,s12_23,s12_24,s12_25,s12_26,s12_27,s12_28,s12_29,s12_30,s12_31,s12_32,s12_33,s12_34,s12_35,s12_36,s12_37,s12_38,s12_39,s12_40,s12_41,s12_42,s12_43,s12_44,s12_45,s12_46,s12_47,s12_48,s12_49,s12_50,s12_51,s12_52,s12_53,s12_54,s12_55,s12_56,s12_57,s12_58,s12_59,s12_60,s12_61,s12_62,s12_63,s12_64,s12_65,s12_66,s12_67,s12_68,s12_69] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s12_0_paid pe
  · exact s12_1_paid pe
  · exact s12_2_paid pe
  · exact s12_3_paid pe
  · exact s12_4_paid pe
  · exact s12_5_paid pe
  · exact s12_6_paid pe
  · exact s12_7_paid pe
  · exact s12_8_paid pe
  · exact s12_9_paid pe
  · exact s12_10_paid pe
  · exact s12_11_paid pe
  · exact s12_12_paid pe
  · exact s12_13_paid pe
  · exact s12_14_paid pe
  · exact s12_15_paid pe
  · exact s12_16_paid pe
  · exact s12_17_paid pe
  · exact s12_18_paid pe
  · exact s12_19_paid pe
  · exact s12_20_paid pe
  · exact s12_21_paid pe
  · exact s12_22_paid pe
  · exact s12_23_paid pe
  · exact s12_24_paid pe
  · exact s12_25_paid pe
  · exact s12_26_paid pe
  · exact s12_27_paid pe
  · exact s12_28_paid pe
  · exact s12_29_paid pe
  · exact s12_30_paid pe
  · exact s12_31_paid pe
  · exact s12_32_paid pe
  · exact s12_33_paid pe
  · exact s12_34_paid pe
  · exact s12_35_paid pe
  · exact s12_36_paid pe
  · exact s12_37_paid pe
  · exact s12_38_paid pe
  · exact s12_39_paid pe
  · exact s12_40_paid pe
  · exact s12_41_paid pe
  · exact s12_42_paid pe
  · exact s12_43_paid pe
  · exact s12_44_paid pe
  · exact s12_45_paid pe
  · exact s12_46_paid pe
  · exact s12_47_paid pe
  · exact s12_48_paid pe
  · exact s12_49_paid pe
  · exact s12_50_paid pe
  · exact s12_51_paid pe
  · exact s12_52_paid pe
  · exact s12_53_paid pe
  · exact s12_54_paid pe
  · exact s12_55_paid pe
  · exact s12_56_paid pe
  · exact s12_57_paid pe
  · exact s12_58_paid pe
  · exact s12_59_paid pe
  · exact s12_60_paid pe
  · exact s12_61_paid pe
  · exact s12_62_paid pe
  · exact s12_63_paid pe
  · exact s12_64_paid pe
  · exact s12_65_paid pe
  · exact s12_66_paid pe
  · exact s12_67_paid pe
  · exact s12_68_paid pe
  · exact s12_69_paid pe
#print axioms paid12
def s13_0 := job13.block.steps[0]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00211762374, Lean charge ≤ 0.00211762374. -/
def b013_44 : PairBlock :=
  ⟨.square (9921677700000000000000017189/32083029333333333333333388800) (30925002738727249/100000000000000000) (332989292528853491/250000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (36733/250000), (162628436358808851/125000000000000000), (1290521213730383/500000000000000000), 3, 58158683, (163326077400419309/1000000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9921677700000000000000017189/32083029333333333333333388800), 700, (529405936176963/250000000000000000)⟩

theorem b013_44_check : b013_44.check r 236 = true := by decide +kernel

theorem b013_44_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((30925002738727249/100000000000000000):ℚ):ℝ)*ℓ + (((332989292528853491/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9921677700000000000000017189/32083029333333333333333388800) (3042/25) (166494646264426745552887316373/125000000000000000000000000000) (1784578524418149037561209/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9921677700000000000000017189/32083029333333333333333388800) (3042/25) (166494646264426745552887316373/125000000000000000000000000000) (1784578524418149037561209/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  LocalHeight.absolute pe context job13 s13_0 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(151562520120623189/1000000000000000000),(1561994036381373823/500000000000000000),(95725103888963/7812500000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(449141345914707769/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  LocalHeight.absolute pe context job13 s13_1 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(32728959626036341/200000000000000000),(1561994036381373823/500000000000000000),(13229584445068663/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(466700460557818921/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  LocalHeight.absolute pe context job13 s13_2 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(176690252535752111/1000000000000000000),(1561994036381373823/500000000000000000),(14284221944425607/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(969892092393749137/1000000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  LocalHeight.absolute pe context job13 s13_3 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(3815513318830013/20000000000000000),(1561994036381373823/500000000000000000),(385573328861561/25000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(251952470157082653/250000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  LocalHeight.absolute pe context job13 s13_4 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(2059839419158603/10000000000000000),(1561994036381373823/500000000000000000),(16652420272694229/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1047210059198783467/1000000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_5 := job13.block.steps[5]'(by decide +kernel)
theorem s13_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_5 :=
  LocalHeight.absolute pe context job13 s13_5 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(222404592943247983/1000000000000000000),(1561994036381373823/500000000000000000),(17979919783170649/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(34004705685517083/31250000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_6 := job13.block.steps[6]'(by decide +kernel)
theorem s13_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_6 :=
  LocalHeight.absolute pe context job13 s13_6 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(240134267274371591/1000000000000000000),(1561994036381373823/500000000000000000),(1941324504878999/100000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(565345834184773777/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_7 := job13.block.steps[7]'(by decide +kernel)
theorem s13_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_7 :=
  LocalHeight.absolute pe context job13 s13_7 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(259277317776048993/1000000000000000000),(1561994036381373823/500000000000000000),(10480416149496013/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(587447946149635923/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_8 := job13.block.steps[8]'(by decide +kernel)
theorem s13_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_8 :=
  LocalHeight.absolute pe context job13 s13_8 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(69986604032165209/250000000000000000),(1561994036381373823/500000000000000000),(4526358056700593/200000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1220828273840740893/1000000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_9 := job13.block.steps[9]'(by decide +kernel)
theorem s13_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_9 :=
  LocalHeight.absolute pe context job13 s13_9 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(302263215986264897/1000000000000000000),(1561994036381373823/500000000000000000),(24435953884383209/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(317139093765194607/250000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_10 := job13.block.steps[10]'(by decide +kernel)
theorem s13_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_10 :=
  LocalHeight.absolute pe context job13 s13_10 b013_44 (9921677700000000000000017189/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(30925002738727249/100000000000000000),(332989292528853491/250000000000000000),(326359069002582953/1000000000000000000),(1561994036381373823/500000000000000000),(26383942001926363/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(659075199677620591/500000000000000000),(1000000),(5)⟩
    b013_44_check rfl (b013_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_11 := job13.block.steps[11]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000801754593, Lean charge ≤ 0.000801754593. -/
def b013_45 : PairBlock :=
  ⟨.square (9859979566666666666666683749/32083029333333333333333388800) (307326950464195567/1000000000000000000) (332988423910326453/250000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73947/500000), (325553181250910061/250000000000000000), (2482272916363313/1000000000000000000), 3, 65380978, (16332589176805801/100000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9859979566666666666666683749/32083029333333333333333388800), 700, (801754592862851/1000000000000000000)⟩

theorem b013_45_check : b013_45.check r 236 = true := by decide +kernel

theorem b013_45_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((307326950464195567/1000000000000000000):ℚ):ℝ)*ℓ + (((332988423910326453/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9859979566666666666666683749/32083029333333333333333388800) (3042/25) (166494211955163226550632444443/125000000000000000000000000000) (1929348278924483122518519/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9859979566666666666666683749/32083029333333333333333388800) (3042/25) (166494211955163226550632444443/125000000000000000000000000000) (1929348278924483122518519/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_11 :=
  LocalHeight.absolute pe context job13 s13_11 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(137098303715812459/1000000000000000000),(1571434836304180459/500000000000000000),(5608911321842799/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(854344766660988817/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_12 := job13.block.steps[12]'(by decide +kernel)
theorem s13_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_12 :=
  LocalHeight.absolute pe context job13 s13_12 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(5921100867868631/40000000000000000),(1571434836304180459/500000000000000000),(605604314485241/50000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(443872624623122087/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_13 := job13.block.steps[13]'(by decide +kernel)
theorem s13_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_13 :=
  LocalHeight.absolute pe context job13 s13_13 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(6393119852188043/40000000000000000),(1571434836304180459/500000000000000000),(13077638945542871/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(3603326245193693/3906250000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_14 := job13.block.steps[14]'(by decide +kernel)
theorem s13_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_14 :=
  LocalHeight.absolute pe context job13 s13_14 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(21571147809183291/125000000000000000),(1571434836304180459/500000000000000000),(2824032727299/200000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(479257312389337349/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_15 := job13.block.steps[15]'(by decide +kernel)
theorem s13_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_15 :=
  LocalHeight.absolute pe context job13 s13_15 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(186326071952918459/1000000000000000000),(1571434836304180459/500000000000000000),(1905724553488191/125000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(199197522519141437/200000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_16 := job13.block.steps[16]'(by decide +kernel)
theorem s13_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_16 :=
  LocalHeight.absolute pe context job13 s13_16 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(4023592693874201/20000000000000000),(1571434836304180459/500000000000000000),(823058127033269/50000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(20698512026838437/20000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_17 := job13.block.steps[17]'(by decide +kernel)
theorem s13_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_17 :=
  LocalHeight.absolute pe context job13 s13_17 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(217217295418118133/1000000000000000000),(1571434836304180459/500000000000000000),(8886707672884461/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1075385865012469119/1000000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_18 := job13.block.steps[18]'(by decide +kernel)
theorem s13_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_18 :=
  LocalHeight.absolute pe context job13 s13_18 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(234533448182253851/1000000000000000000),(1571434836304180459/500000000000000000),(9595139233721623/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(558713958360444227/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_19 := job13.block.steps[19]'(by decide +kernel)
theorem s13_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_19 :=
  LocalHeight.absolute pe context job13 s13_19 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(126615005979100081/500000000000000000),(1571434836304180459/500000000000000000),(1036004562132973/50000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(290278399059277843/250000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_20 := job13.block.steps[20]'(by decide +kernel)
theorem s13_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_20 :=
  LocalHeight.absolute pe context job13 s13_20 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(54683406101221767/200000000000000000),(1571434836304180459/500000000000000000),(11185928902295199/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(120650716094774977/100000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_21 := job13.block.steps[21]'(by decide +kernel)
theorem s13_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_21 :=
  LocalHeight.absolute pe context job13 s13_21 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(11808532802678747/40000000000000000),(1571434836304180459/500000000000000000),(2415530007890893/100000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(19588677818319739/15625000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_22 := job13.block.steps[22]'(by decide +kernel)
theorem s13_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_22 :=
  LocalHeight.absolute pe context job13 s13_22 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(318747168688218621/1000000000000000000),(1571434836304180459/500000000000000000),(1304045750242557/50000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(260537526875086033/200000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_23 := job13.block.steps[23]'(by decide +kernel)
theorem s13_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_23 :=
  LocalHeight.absolute pe context job13 s13_23 b013_45 (9859979566666666666666683749/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(332988423910326453/250000000000000000),(172078545649139329/500000000000000000),(1571434836304180459/500000000000000000),(7040009079458659/250000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(676808007608190463/500000000000000000),(1000000),(5)⟩
    b013_45_check rfl (b013_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_24 := job13.block.steps[24]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000223062157, Lean charge ≤ 0.000223062157. -/
def b013_46 : PairBlock :=
  ⟨.square (9798281433333333333333350309/32083029333333333333333388800) (76350968385279661/250000000000000000) (665974969654310263/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (29771/200000), (32583786036775683/25000000000000000), (238737987741439/100000000000000000), 3, 73491212, (16332572680342241/100000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9798281433333333333333350309/32083029333333333333333388800), 700, (223062157336577/1000000000000000000)⟩

theorem b013_46_check : b013_46.check r 236 = true := by decide +kernel

theorem b013_46_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((76350968385279661/250000000000000000):ℚ):ℝ)*ℓ + (((665974969654310263/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9798281433333333333333350309/32083029333333333333333388800) (3042/25) (332987484827155131682333968951/250000000000000000000000000000) (4171724281622772555343683/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9798281433333333333333350309/32083029333333333333333388800) (3042/25) (332987484827155131682333968951/250000000000000000000000000000) (4171724281622772555343683/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_24 :=
  LocalHeight.absolute pe context job13 s13_24 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(14457497250792983/100000000000000000),(790495231678470057/250000000000000000),(374182814017881/31250000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(219332854436467117/250000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_25 := job13.block.steps[25]'(by decide +kernel)
theorem s13_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_25 :=
  LocalHeight.absolute pe context job13 s13_25 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(78050108205865939/500000000000000000),(790495231678470057/250000000000000000),(161604784652581/12500000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(911630560063370443/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_26 := job13.block.steps[26]'(by decide +kernel)
theorem s13_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_26 :=
  LocalHeight.absolute pe context job13 s13_26 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(168544231004111027/1000000000000000000),(790495231678470057/250000000000000000),(13959009042761153/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(947270622288583993/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_27 := job13.block.steps[27]'(by decide +kernel)
theorem s13_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_27 :=
  LocalHeight.absolute pe context job13 s13_27 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(181980258950058513/1000000000000000000),(790495231678470057/250000000000000000),(15071794894159993/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(49215201374371729/50000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_28 := job13.block.steps[28]'(by decide +kernel)
theorem s13_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_28 :=
  LocalHeight.absolute pe context job13 s13_28 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(196487381681563379/1000000000000000000),(790495231678470057/250000000000000000),(8136644966550369/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1022785248197874459/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_29 := job13.block.steps[29]'(by decide +kernel)
theorem s13_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_29 :=
  LocalHeight.absolute pe context job13 s13_29 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(53037746213274023/250000000000000000),(790495231678470057/250000000000000000),(8785282944281907/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1062770886553689147/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_30 := job13.block.steps[30]'(by decide +kernel)
theorem s13_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_30 :=
  LocalHeight.absolute pe context job13 s13_30 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(114531630451162351/500000000000000000),(790495231678470057/250000000000000000),(9485629117207567/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1104319757540732277/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_31 := job13.block.steps[31]'(by decide +kernel)
theorem s13_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_31 :=
  LocalHeight.absolute pe context job13 s13_31 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(247323751674022639/1000000000000000000),(790495231678470057/250000000000000000),(5120902782521057/250000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(45899719020322027/40000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_32 := job13.block.steps[32]'(by decide +kernel)
theorem s13_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_32 :=
  LocalHeight.absolute pe context job13 s13_32 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(2086249486726017/7812500000000000),(790495231678470057/250000000000000000),(55291314859571/2500000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1192354044061149101/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_33 := job13.block.steps[33]'(by decide +kernel)
theorem s13_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_33 :=
  LocalHeight.absolute pe context job13 s13_33 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(4505122715467691/15625000000000000),(790495231678470057/250000000000000000),(4775922728835981/200000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(247793789893923783/200000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_34 := job13.block.steps[34]'(by decide +kernel)
theorem s13_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_34 :=
  LocalHeight.absolute pe context job13 s13_34 b013_46 (9798281433333333333333350309/32083029333333333333333388800) (1000255066830769743/1000000000000000000) ⟨(76350968385279661/250000000000000000),(665974969654310263/500000000000000000),(62041707319602241/200000000000000000),(790495231678470057/250000000000000000),(12845897310503979/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b013_46_check rfl (b013_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job13.block.steps, PrimeHeightJob r job13 s := by
  intro s hs
  change s∈[s13_0,s13_1,s13_2,s13_3,s13_4,s13_5,s13_6,s13_7,s13_8,s13_9,s13_10,s13_11,s13_12,s13_13,s13_14,s13_15,s13_16,s13_17,s13_18,s13_19,s13_20,s13_21,s13_22,s13_23,s13_24,s13_25,s13_26,s13_27,s13_28,s13_29,s13_30,s13_31,s13_32,s13_33,s13_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_0_paid pe
  · exact s13_1_paid pe
  · exact s13_2_paid pe
  · exact s13_3_paid pe
  · exact s13_4_paid pe
  · exact s13_5_paid pe
  · exact s13_6_paid pe
  · exact s13_7_paid pe
  · exact s13_8_paid pe
  · exact s13_9_paid pe
  · exact s13_10_paid pe
  · exact s13_11_paid pe
  · exact s13_12_paid pe
  · exact s13_13_paid pe
  · exact s13_14_paid pe
  · exact s13_15_paid pe
  · exact s13_16_paid pe
  · exact s13_17_paid pe
  · exact s13_18_paid pe
  · exact s13_19_paid pe
  · exact s13_20_paid pe
  · exact s13_21_paid pe
  · exact s13_22_paid pe
  · exact s13_23_paid pe
  · exact s13_24_paid pe
  · exact s13_25_paid pe
  · exact s13_26_paid pe
  · exact s13_27_paid pe
  · exact s13_28_paid pe
  · exact s13_29_paid pe
  · exact s13_30_paid pe
  · exact s13_31_paid pe
  · exact s13_32_paid pe
  · exact s13_33_paid pe
  · exact s13_34_paid pe
#print axioms paid13
def s14_0 := job14.block.steps[0]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.00102188919, Lean charge ≤ 0.00102188919. -/
def b014_47 : PairBlock :=
  ⟨.square (14668771233333333333333358751/48124544000000000000000083200) (304808524177046401/1000000000000000000) (1331948715761301101/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (23/160), (16209508753660221/12500000000000000), (146830415446593/50000000000000000), 3, 39487708, (10207929498518309/62500000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14668771233333333333333358751/48124544000000000000000083200), 700, (1021889192933807/1000000000000000000)⟩

theorem b014_47_check : b014_47.check r 236 = true := by decide +kernel

theorem b014_47_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((304808524177046401/1000000000000000000):ℚ):ℝ)*ℓ + (((1331948715761301101/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14668771233333333333333358751/48124544000000000000000083200) (3042/25) (5202924670942582427905810551/3906250000000000000000000000) (66776352472524031396483/15625000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14668771233333333333333358751/48124544000000000000000083200) (3042/25) (5202924670942582427905810551/3906250000000000000000000000) (66776352472524031396483/15625000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_0 :=
  LocalHeight.absolute pe context job14 s14_0 b014_47 (14668771233333333333333358751/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331948715761301101/1000000000000000000),(232421635837195447/1000000000000000000),(1583972314776738197/500000000000000000),(19322060726350053/1000000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1112385705837105913/1000000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  LocalHeight.absolute pe context job14 s14_1 b014_47 (14668771233333333333333358751/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331948715761301101/1000000000000000000),(125474924959660487/500000000000000000),(1583972314776738197/500000000000000000),(1043118946724487/50000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(57793713043142871/50000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  LocalHeight.absolute pe context job14 s14_2 b014_47 (14668771233333333333333358751/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331948715761301101/1000000000000000000),(67738774563399989/250000000000000000),(1583972314776738197/500000000000000000),(5631372100656601/250000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1201062994530157173/1000000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000589883163, Lean charge ≤ 0.000589883163. -/
def b014_48 : PairBlock :=
  ⟨.square (14622497633333333333333358671/48124544000000000000000083200) (303846985715507939/1000000000000000000) (20811666815036319/15625000000000000) (1000255066830769743/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144231/1000000), (324360383392925169/250000000000000000), (2879872202358277/1000000000000000000), 3, 41867820, (32665346254858693/200000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14622497633333333333333358671/48124544000000000000000083200), 700, (7373539541913/12500000000000000)⟩

theorem b014_48_check : b014_48.check r 236 = true := by decide +kernel

theorem b014_48_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((303846985715507939/1000000000000000000):ℚ):ℝ)*ℓ + (((20811666815036319/15625000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14622497633333333333333358671/48124544000000000000000083200) (3042/25) (332986669040581104052937962419/250000000000000000000000000000) (4443653139631982354012527/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14622497633333333333333358671/48124544000000000000000083200) (3042/25) (332986669040581104052937962419/250000000000000000000000000000) (4443653139631982354012527/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  LocalHeight.absolute pe context job14 s14_3 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(182482288327143653/1000000000000000000),(3177624159735231041/1000000000000000000),(3815809896472859/250000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(985660793344978487/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  LocalHeight.absolute pe context job14 s14_4 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(12314339493308899/62500000000000000),(3177624159735231041/1000000000000000000),(16479996234279639/1000000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(102419505661641429/100000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_5 := job14.block.steps[5]'(by decide +kernel)
theorem s14_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_5 :=
  LocalHeight.absolute pe context job14 s14_5 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(212736246284134211/1000000000000000000),(3177624159735231041/1000000000000000000),(17793750425887003/1000000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1064235811224320063/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_6 := job14.block.steps[6]'(by decide +kernel)
theorem s14_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_6 :=
  LocalHeight.absolute pe context job14 s14_6 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(114847589134943111/500000000000000000),(3177624159735231041/1000000000000000000),(9606117310881583/500000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1105841953225196809/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_7 := job14.block.steps[7]'(by decide +kernel)
theorem s14_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_7 :=
  LocalHeight.absolute pe context job14 s14_7 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(62001511075324477/250000000000000000),(3177624159735231041/1000000000000000000),(5185949425039149/250000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1149074681208183721/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_8 := job14.block.steps[8]'(by decide +kernel)
theorem s14_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_8 :=
  LocalHeight.absolute pe context job14 s14_8 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(267776618008533557/1000000000000000000),(3177624159735231041/1000000000000000000),(5599363524032527/250000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1193997586312231907/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_9 := job14.block.steps[9]'(by decide +kernel)
theorem s14_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_9 :=
  LocalHeight.absolute pe context job14 s14_9 b014_48 (14622497633333333333333358671/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(20811666815036319/15625000000000000),(289123264532117061/1000000000000000000),(3177624159735231041/1000000000000000000),(12091468429246887/500000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1240676745762486243/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_10 := job14.block.steps[10]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000309501988, Lean charge ≤ 0.000309501988. -/
def b014_49 : PairBlock :=
  ⟨.square (14576224033333333333333358591/48124544000000000000000083200) (151442723626984739/500000000000000000) (53277782217900399/40000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144711/1000000), (64905391916003397/50000000000000000), (564869361332201/200000000000000000), 3, 44385991, (10207912427432879/62500000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14576224033333333333333358591/48124544000000000000000083200), 700, (9671937122209/31250000000000000)⟩

theorem b014_49_check : b014_49.check r 236 = true := by decide +kernel

theorem b014_49_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((151442723626984739/500000000000000000):ℚ):ℝ)*ℓ + (((53277782217900399/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14576224033333333333333358591/48124544000000000000000083200) (3042/25) (332986138861877493934242036333/250000000000000000000000000000) (4620379374168688585987889/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14576224033333333333333358591/48124544000000000000000083200) (3042/25) (332986138861877493934242036333/250000000000000000000000000000) (4620379374168688585987889/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_10 :=
  LocalHeight.absolute pe context job14 s14_10 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(24339768498770919/125000000000000000),(3187363028766414623/1000000000000000000),(163866302062877/10000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(254542524222740349/250000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_11 := job14.block.steps[11]'(by decide +kernel)
theorem s14_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_11 :=
  LocalHeight.absolute pe context job14 s14_11 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(26280088898935797/125000000000000000),(3187363028766414623/1000000000000000000),(1105808839649023/62500000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1057975306587445353/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_12 := job14.block.steps[12]'(by decide +kernel)
theorem s14_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_12 :=
  LocalHeight.absolute pe context job14 s14_12 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(56750175957576901/250000000000000000),(3187363028766414623/1000000000000000000),(19103389327748349/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1099336695083345321/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_13 := job14.block.steps[13]'(by decide +kernel)
theorem s14_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_13 :=
  LocalHeight.absolute pe context job14 s14_13 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(245096771445575717/1000000000000000000),(3187363028766414623/1000000000000000000),(10313137732381459/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(228463020191838857/200000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_14 := job14.block.steps[14]'(by decide +kernel)
theorem s14_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_14 :=
  LocalHeight.absolute pe context job14 s14_14 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(264635423412393467/1000000000000000000),(3187363028766414623/1000000000000000000),(347977550155777/15625000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1186973741270853807/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_15 := job14.block.steps[15]'(by decide +kernel)
theorem s14_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_15 :=
  LocalHeight.absolute pe context job14 s14_15 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(142865829916098077/500000000000000000),(3187363028766414623/1000000000000000000),(480918609408243/20000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(38543072016739251/31250000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_16 := job14.block.steps[16]'(by decide +kernel)
theorem s14_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_16 :=
  LocalHeight.absolute pe context job14 s14_16 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(7712741209935687/25000000000000000),(3187363028766414623/1000000000000000000),(25962826657614709/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1281597047353825187/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_17 := job14.block.steps[17]'(by decide +kernel)
theorem s14_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_17 :=
  LocalHeight.absolute pe context job14 s14_17 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(333103455214589693/1000000000000000000),(3187363028766414623/1000000000000000000),(28032534190464011/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1331700894807299303/1000000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_18 := job14.block.steps[18]'(by decide +kernel)
theorem s14_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_18 :=
  LocalHeight.absolute pe context job14 s14_18 b014_49 (14576224033333333333333358591/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(151442723626984739/500000000000000000),(53277782217900399/40000000000000000),(71931566777425553/200000000000000000),(3187363028766414623/1000000000000000000),(6053446980196647/200000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(345940886195907269/250000000000000000),(1000000),(5)⟩
    b014_49_check rfl (b014_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_19 := job14.block.steps[19]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 3.669196e-05, Lean charge ≤ 3.669196e-05. -/
def b014_50 : PairBlock :=
  ⟨.square (14483676833333333333333358431/48124544000000000000000083200) (60192474066178511/200000000000000000) (1331940057638003211/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (145673/1000000), (324851199914420943/250000000000000000), (2716266695193019/1000000000000000000), 3, 49897958, (81663177802882573/500000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14483676833333333333333358431/48124544000000000000000083200), 700, (36691959963771/1000000000000000000)⟩

theorem b014_50_check : b014_50.check r 236 = true := by decide +kernel

theorem b014_50_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((60192474066178511/200000000000000000):ℚ):ℝ)*ℓ + (((1331940057638003211/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14483676833333333333333358431/48124544000000000000000083200) (3042/25) (166492507204750401498958250037/125000000000000000000000000000) (2497598416532833680583321/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14483676833333333333333358431/48124544000000000000000083200) (3042/25) (166492507204750401498958250037/125000000000000000000000000000) (2497598416532833680583321/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_19 :=
  LocalHeight.absolute pe context job14 s14_19 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(151086590284513949/1000000000000000000),(128280839221490437/40000000000000000),(2574412270864591/200000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(224217802338871561/250000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_20 := job14.block.steps[20]'(by decide +kernel)
theorem s14_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_20 :=
  LocalHeight.absolute pe context job14 s14_20 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(40782732016479709/250000000000000000),(128280839221490437/40000000000000000),(13898197787758137/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(232983564235667259/250000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_21 := job14.block.steps[21]'(by decide +kernel)
theorem s14_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_21 :=
  LocalHeight.absolute pe context job14 s14_21 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(88067708859982221/500000000000000000),(128280839221490437/40000000000000000),(7503067940348743/500000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(121046011150169937/125000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_22 := job14.block.steps[22]'(by decide +kernel)
theorem s14_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_22 :=
  LocalHeight.absolute pe context job14 s14_22 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(95088300370761527/500000000000000000),(128280839221490437/40000000000000000),(16202396707025139/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(503113148378008421/500000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_23 := job14.block.steps[23]'(by decide +kernel)
theorem s14_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_23 :=
  LocalHeight.absolute pe context job14 s14_23 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(205337120368955901/1000000000000000000),(128280839221490437/40000000000000000),(437350529708147/25000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(261391141337163919/250000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_24 := job14.block.steps[24]'(by decide +kernel)
theorem s14_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_24 :=
  LocalHeight.absolute pe context job14 s14_24 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(110853104001793123/500000000000000000),(128280839221490437/40000000000000000),(4722152883790639/250000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(1086440757747157657/1000000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_25 := job14.block.steps[25]'(by decide +kernel)
theorem s14_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_25 :=
  LocalHeight.absolute pe context job14 s14_25 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(239380208405614677/1000000000000000000),(128280839221490437/40000000000000000),(4078875198394779/200000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(564457499427888267/500000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_26 := job14.block.steps[26]'(by decide +kernel)
theorem s14_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_26 :=
  LocalHeight.absolute pe context job14 s14_26 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(64615786689415349/250000000000000000),(128280839221490437/40000000000000000),(2752522143618891/125000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(234609952830605161/200000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_27 := job14.block.steps[27]'(by decide +kernel)
theorem s14_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_27 :=
  LocalHeight.absolute pe context job14 s14_27 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(279067340933543693/1000000000000000000),(128280839221490437/40000000000000000),(23775584105246209/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(304727492896758139/250000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_28 := job14.block.steps[28]'(by decide +kernel)
theorem s14_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_28 :=
  LocalHeight.absolute pe context job14 s14_28 b014_50 (14483676833333333333333358431/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331940057638003211/1000000000000000000),(75328515643991153/250000000000000000),(128280839221490437/40000000000000000),(25670928790532537/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(316640769265881647/250000000000000000),(1000000),(5)⟩
    b014_50_check rfl (b014_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_29 := job14.block.steps[29]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b014_51 : PairBlock :=
  ⟨.square (14437403233333333333333358351/48124544000000000000000083200) (300000831869354093/1000000000000000000) (665968836850637733/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73077/500000), (32500863704646747/25000000000000000), (266378765117751/100000000000000000), 3, 52905545, (40831561064663861/250000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14437403233333333333333358351/48124544000000000000000083200), 700, (0)⟩

theorem b014_51_check : b014_51.check r 236 = true := by decide +kernel

theorem b014_51_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((300000831869354093/1000000000000000000):ℚ):ℝ)*ℓ + (((665968836850637733/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14437403233333333333333358351/48124544000000000000000083200) (3042/25) (332984418425318866723120613523/250000000000000000000000000000) (5193858227044425626462159/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14437403233333333333333358351/48124544000000000000000083200) (3042/25) (332984418425318866723120613523/250000000000000000000000000000) (5193858227044425626462159/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_29 :=
  LocalHeight.absolute pe context job14 s14_29 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(101464190927582309/500000000000000000),(1608470589442956577/500000000000000000),(17395896393649063/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1039413896727584973/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_30 := job14.block.steps[30]'(by decide +kernel)
theorem s14_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_30 :=
  LocalHeight.absolute pe context job14 s14_30 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(13694090587643157/62500000000000000),(1608470589442956577/500000000000000000),(4695666104269433/250000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1080049629643940601/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_31 := job14.block.steps[31]'(by decide +kernel)
theorem s14_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_31 :=
  LocalHeight.absolute pe context job14 s14_31 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(118286061118951073/500000000000000000),(1608470589442956577/500000000000000000),(4055996593924931/200000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(561137005271220441/500000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_32 := job14.block.steps[32]'(by decide +kernel)
theorem s14_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_32 :=
  LocalHeight.absolute pe context job14 s14_32 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(31928900657661967/125000000000000000),(1608470589442956577/500000000000000000),(21896664930792283/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(583074573690763207/500000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_33 := job14.block.steps[33]'(by decide +kernel)
theorem s14_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_33 :=
  LocalHeight.absolute pe context job14 s14_33 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(137896849392140723/500000000000000000),(1608470589442956577/500000000000000000),(4728445145240303/200000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1211739576221108363/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_34 := job14.block.steps[34]'(by decide +kernel)
theorem s14_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_34 :=
  LocalHeight.absolute pe context job14 s14_34 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(14888972592699953/50000000000000000),(1608470589442956577/500000000000000000),(5105387866648423/200000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1259112356148837163/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_35 := job14.block.steps[35]'(by decide +kernel)
theorem s14_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_35 :=
  LocalHeight.absolute pe context job14 s14_35 b014_51 (14437403233333333333333358351/48124544000000000000000083200) (1000255066830769743/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(665968836850637733/500000000000000000),(62041707319602241/200000000000000000),(1608470589442956577/500000000000000000),(26592414100734411/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b014_51_check rfl (b014_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid14 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job14.block.steps, PrimeHeightJob r job14 s := by
  intro s hs
  change s∈[s14_0,s14_1,s14_2,s14_3,s14_4,s14_5,s14_6,s14_7,s14_8,s14_9,s14_10,s14_11,s14_12,s14_13,s14_14,s14_15,s14_16,s14_17,s14_18,s14_19,s14_20,s14_21,s14_22,s14_23,s14_24,s14_25,s14_26,s14_27,s14_28,s14_29,s14_30,s14_31,s14_32,s14_33,s14_34,s14_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s14_0_paid pe
  · exact s14_1_paid pe
  · exact s14_2_paid pe
  · exact s14_3_paid pe
  · exact s14_4_paid pe
  · exact s14_5_paid pe
  · exact s14_6_paid pe
  · exact s14_7_paid pe
  · exact s14_8_paid pe
  · exact s14_9_paid pe
  · exact s14_10_paid pe
  · exact s14_11_paid pe
  · exact s14_12_paid pe
  · exact s14_13_paid pe
  · exact s14_14_paid pe
  · exact s14_15_paid pe
  · exact s14_16_paid pe
  · exact s14_17_paid pe
  · exact s14_18_paid pe
  · exact s14_19_paid pe
  · exact s14_20_paid pe
  · exact s14_21_paid pe
  · exact s14_22_paid pe
  · exact s14_23_paid pe
  · exact s14_24_paid pe
  · exact s14_25_paid pe
  · exact s14_26_paid pe
  · exact s14_27_paid pe
  · exact s14_28_paid pe
  · exact s14_29_paid pe
  · exact s14_30_paid pe
  · exact s14_31_paid pe
  · exact s14_32_paid pe
  · exact s14_33_paid pe
  · exact s14_34_paid pe
  · exact s14_35_paid pe
#print axioms paid14
def s15_0 := job15.block.steps[0]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.000202404393, Lean charge ≤ 0.000202404393. -/
def b015_52 : PairBlock :=
  ⟨.square (28817504633333333333333383277/96249088000000000000000166400) (5988109650105637/20000000000000000) (1331936150366826167/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (17631/125000), (161584893080427957/125000000000000000), (1638368973190681/500000000000000000), 3, 28423324, (40831958860397549/250000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28817504633333333333333383277/96249088000000000000000166400), 700, (202404392574513/1000000000000000000)⟩

theorem b015_52_check : b015_52.check r 236 = true := by decide +kernel

theorem b015_52_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((5988109650105637/20000000000000000):ℚ):ℝ)*ℓ + (((1331936150366826167/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28817504633333333333333383277/96249088000000000000000166400) (3042/25) (83246009397926635469894978031/62500000000000000000000000000) (1330200691121510035007323/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28817504633333333333333383277/96249088000000000000000166400) (3042/25) (83246009397926635469894978031/62500000000000000000000000000) (1330200691121510035007323/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_0 :=
  LocalHeight.absolute pe context job15 s15_0 b015_52 (28817504633333333333333383277/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(5988109650105637/20000000000000000),(1331936150366826167/1000000000000000000),(120020293580506163/500000000000000000),(644622845696886889/200000000000000000),(10328169641353713/500000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1130471096650506211/1000000000000000000),(1000000),(5)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  LocalHeight.absolute pe context job15 s15_1 b015_52 (28817504633333333333333383277/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(5988109650105637/20000000000000000),(1331936150366826167/1000000000000000000),(259176169660886427/1000000000000000000),(644622845696886889/200000000000000000),(2230302365873131/100000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1174666697361422207/1000000000000000000),(1000000),(5)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  LocalHeight.absolute pe context job15 s15_2 b015_52 (28817504633333333333333383277/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(5988109650105637/20000000000000000),(1331936150366826167/1000000000000000000),(279837204676688059/1000000000000000000),(644622845696886889/200000000000000000),(24080978604875581/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(305147529640154023/250000000000000000),(1000000),(5)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  LocalHeight.absolute pe context job15 s15_3 b015_52 (28817504633333333333333383277/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(5988109650105637/20000000000000000),(1331936150366826167/1000000000000000000),(151072649201746011/500000000000000000),(644622845696886889/200000000000000000),(1300033438159977/50000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1268308909135119409/1000000000000000000),(1000000),(5)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 7.06953549e-05, Lean charge ≤ 7.06953549e-05. -/
def b015_53 : PairBlock :=
  ⟨.square (28724957433333333333333383117/96249088000000000000000166400) (298443944043743389/1000000000000000000) (1331933611036033959/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (141529/1000000), (40419963585521307/31250000000000000), (401678804826231/125000000000000000), 3, 30136533, (16332763996797053/100000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28724957433333333333333383117/96249088000000000000000166400), 700, (70695354865483/1000000000000000000)⟩

theorem b015_53_check : b015_53.check r 236 = true := by decide +kernel

theorem b015_53_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((298443944043743389/1000000000000000000):ℚ):ℝ)*ℓ + (((1331933611036033959/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28724957433333333333333383117/96249088000000000000000166400) (3042/25) (332983402759008489759740359311/250000000000000000000000000000) (5532413663836746753213563/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28724957433333333333333383117/96249088000000000000000166400) (3042/25) (332983402759008489759740359311/250000000000000000000000000000) (5532413663836746753213563/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  LocalHeight.absolute pe context job15 s15_4 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(25436025108647471/125000000000000000),(3233134407102070577/1000000000000000000),(4404972849923407/250000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1040846626095295153/1000000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(219709896131369947/1000000000000000000),(3233134407102070577/1000000000000000000),(951225794109187/50000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1081538371354867459/1000000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_6 := job15.block.steps[6]'(by decide +kernel)
theorem s15_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_6 :=
  LocalHeight.absolute pe context job15 s15_6 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(237224754319250029/1000000000000000000),(3233134407102070577/1000000000000000000),(20541114377002039/1000000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(280955238597719319/250000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_7 := job15.block.steps[7]'(by decide +kernel)
theorem s15_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_7 :=
  LocalHeight.absolute pe context job15 s15_7 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(128067931970119317/500000000000000000),(3233134407102070577/1000000000000000000),(1386163327565341/62500000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(291939142192862489/250000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_8 := job15.block.steps[8]'(by decide +kernel)
theorem s15_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_8 :=
  LocalHeight.absolute pe context job15 s15_8 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(55310906304594499/200000000000000000),(3233134407102070577/1000000000000000000),(46770801608463/1953125000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(121340983951307941/100000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_9 := job15.block.steps[9]'(by decide +kernel)
theorem s15_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_9 :=
  LocalHeight.absolute pe context job15 s15_9 b015_53 (28724957433333333333333383117/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(1331933611036033959/1000000000000000000),(149300468371222679/500000000000000000),(3233134407102070577/1000000000000000000),(5171126438560547/200000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1260847918137743293/1000000000000000000),(1000000),(5)⟩
    b015_53_check rfl (b015_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_10 := job15.block.steps[10]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 9.23229431e-06, Lean charge ≤ 9.23229431e-06. -/
def b015_54 : PairBlock :=
  ⟨.square (28632410233333333333333382957/96249088000000000000000166400) (297482405582204927/1000000000000000000) (332982742678706999/250000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (14201/100000), (323545961850393447/250000000000000000), (3151346049868851/1000000000000000000), 3, 31953005, (32665491121355549/200000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28632410233333333333333382957/96249088000000000000000166400), 700, (9232294311209/1000000000000000000)⟩

theorem b015_54_check : b015_54.check r 236 = true := by decide +kernel

theorem b015_54_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((297482405582204927/1000000000000000000):ℚ):ℝ)*ℓ + (((332982742678706999/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28632410233333333333333382957/96249088000000000000000166400) (3042/25) (332982742678706999172485123619/250000000000000000000000000000) (5752440431000275838292127/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28632410233333333333333382957/96249088000000000000000166400) (3042/25) (332982742678706999172485123619/250000000000000000000000000000) (5752440431000275838292127/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_10 :=
  LocalHeight.absolute pe context job15 s15_10 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(40220230277705167/200000000000000000),(1621608545566505879/500000000000000000),(17521942952575271/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1034723711361342923/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_11 := job15.block.steps[11]'(by decide +kernel)
theorem s15_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_11 :=
  LocalHeight.absolute pe context job15 s15_11 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(54283138892998083/250000000000000000),(1621608545566505879/500000000000000000),(1182422448109491/62500000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1075176082172890401/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_12 := job15.block.steps[12]'(by decide +kernel)
theorem s15_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_12 :=
  LocalHeight.absolute pe context job15 s15_12 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(46888390607110531/200000000000000000),(1621608545566505879/500000000000000000),(1276682933692811/62500000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1117209932452152021/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_13 := job15.block.steps[13]'(by decide +kernel)
theorem s15_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_13 :=
  LocalHeight.absolute pe context job15 s15_13 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(25313122299111323/100000000000000000),(1621608545566505879/500000000000000000),(22055322996121653/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1160887089905554509/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_14 := job15.block.steps[14]'(by decide +kernel)
theorem s15_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_14 :=
  LocalHeight.absolute pe context job15 s15_14 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(68327591567260769/250000000000000000),(1621608545566505879/500000000000000000),(11906765856505349/500000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(120627179938458403/100000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_15 := job15.block.steps[15]'(by decide +kernel)
theorem s15_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_15 :=
  LocalHeight.absolute pe context job15 s15_15 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(295098152758266997/1000000000000000000),(1621608545566505879/500000000000000000),(25711901509956843/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(125343081738371561/100000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_16 := job15.block.steps[16]'(by decide +kernel)
theorem s15_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_16 :=
  LocalHeight.absolute pe context job15 s15_16 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(79655705114765223/250000000000000000),(1621608545566505879/500000000000000000),(27761605763689521/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1302433510232725173/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_17 := job15.block.steps[17]'(by decide +kernel)
theorem s15_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_17 :=
  LocalHeight.absolute pe context job15 s15_17 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(344022830263016331/1000000000000000000),(1621608545566505879/500000000000000000),(29974708571439797/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1353351956127815513/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_18 := job15.block.steps[18]'(by decide +kernel)
theorem s15_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_18 :=
  LocalHeight.absolute pe context job15 s15_18 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(185723840451319597/500000000000000000),(1621608545566505879/500000000000000000),(6472847151499481/200000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(703130525575817061/500000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_19 := job15.block.steps[19]'(by decide +kernel)
theorem s15_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_19 :=
  LocalHeight.absolute pe context job15 s15_19 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(100264697216797977/250000000000000000),(1621608545566505879/500000000000000000),(8736062885069119/250000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1461238619438127833/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_20 := job15.block.steps[20]'(by decide +kernel)
theorem s15_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_20 :=
  LocalHeight.absolute pe context job15 s15_20 b015_54 (28632410233333333333333382957/96249088000000000000000166400) (1000255066830769743/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(332982742678706999/250000000000000000),(433030438463765799/1000000000000000000),(1621608545566505879/500000000000000000),(37729941311135029/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1518365527644276451/1000000000000000000),(1000000),(5)⟩
    b015_54_check rfl (b015_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_21 := job15.block.steps[21]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b015_55 : PairBlock :=
  ⟨.square (2181136048717948717948721729/7403776000000000000000012800) (294597790197589543/1000000000000000000) (665961201419660251/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (35863/250000), (20255190353155431/15625000000000000), (185769882281523/62500000000000000), 3, 38081507, (16332696337006459/100000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (2181136048717948717948721729/7403776000000000000000012800), 700, (0)⟩

theorem b015_55_check : b015_55.check r 236 = true := by decide +kernel

theorem b015_55_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((294597790197589543/1000000000000000000):ℚ):ℝ)*ℓ + (((665961201419660251/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ)) (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (2181136048717948717948721729/7403776000000000000000012800) (3042/25) (41622575088728765693596413939/31250000000000000000000000000) (808303757078102134528687/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (2181136048717948717948721729/7403776000000000000000012800) (3042/25) (41622575088728765693596413939/31250000000000000000000000000) (808303757078102134528687/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_21 :=
  LocalHeight.absolute pe context job15 s15_21 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(28366635865695659/250000000000000000),(3273846083113848173/1000000000000000000),(2518474445128277/250000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(777232648538007913/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_22 := job15.block.steps[22]'(by decide +kernel)
theorem s15_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_22 :=
  LocalHeight.absolute pe context job15 s15_22 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(15313985265551453/125000000000000000),(3273846083113848173/1000000000000000000),(679810618484429/62500000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(161523688848786269/200000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_23 := job15.block.steps[23]'(by decide +kernel)
theorem s15_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_23 :=
  LocalHeight.absolute pe context job15 s15_23 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(16534787263732919/125000000000000000),(3273846083113848173/1000000000000000000),(293601535102743/25000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(104899021018655153/125000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_24 := job15.block.steps[24]'(by decide +kernel)
theorem s15_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_24 :=
  LocalHeight.absolute pe context job15 s15_24 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(28564654868452683/200000000000000000),(3273846083113848173/1000000000000000000),(12680275810764153/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(872000262131601541/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_25 := job15.block.steps[25]'(by decide +kernel)
theorem s15_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_25 :=
  LocalHeight.absolute pe context job15 s15_25 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(19276109521857787/125000000000000000),(3273846083113848173/1000000000000000000),(6845561731343801/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(181218196741406117/200000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_26 := job15.block.steps[26]'(by decide +kernel)
theorem s15_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_26 :=
  LocalHeight.absolute pe context job15 s15_26 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(33300423338742997/200000000000000000),(3273846083113848173/1000000000000000000),(3695638495328179/250000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(470757238506007243/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_27 := job15.block.steps[27]'(by decide +kernel)
theorem s15_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_27 :=
  LocalHeight.absolute pe context job15 s15_27 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(280898986158751/1562500000000000),(3273846083113848173/1000000000000000000),(15960991280662051/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(978322846560656017/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_28 := job15.block.steps[28]'(by decide +kernel)
theorem s15_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_28 :=
  LocalHeight.absolute pe context job15 s15_28 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(48526675696168153/250000000000000000),(3273846083113848173/1000000000000000000),(3446674275411609/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(508285116942674121/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_29 := job15.block.steps[29]'(by decide +kernel)
theorem s15_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_29 :=
  LocalHeight.absolute pe context job15 s15_29 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(209580522728393917/1000000000000000000),(3273846083113848173/1000000000000000000),(4651795803237927/250000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1056312897173703991/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_30 := job15.block.steps[30]'(by decide +kernel)
theorem s15_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_30 :=
  LocalHeight.absolute pe context job15 s15_30 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(22628788638913113/100000000000000000),(3273846083113848173/1000000000000000000),(10045256367574933/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(219521858803775869/200000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_31 := job15.block.steps[31]'(by decide +kernel)
theorem s15_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_31 :=
  LocalHeight.absolute pe context job15 s15_31 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(122163564771763291/500000000000000000),(3273846083113848173/1000000000000000000),(4338418097375097/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(570260083702504401/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_32 := job15.block.steps[32]'(by decide +kernel)
theorem s15_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_32 :=
  LocalHeight.absolute pe context job15 s15_32 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(131902213555357323/500000000000000000),(3273846083113848173/1000000000000000000),(23421342993777199/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(296277158763557087/250000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_33 := job15.block.steps[33]'(by decide +kernel)
theorem s15_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_33 :=
  LocalHeight.absolute pe context job15 s15_33 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(11393376722958551/40000000000000000),(3273846083113848173/1000000000000000000),(25288448246334529/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(615720141133353601/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_34 := job15.block.steps[34]'(by decide +kernel)
theorem s15_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_34 :=
  LocalHeight.absolute pe context job15 s15_34 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(307540880219892223/1000000000000000000),(3273846083113848173/1000000000000000000),(27304395605215711/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(639791629195123459/500000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_35 := job15.block.steps[35]'(by decide +kernel)
theorem s15_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_35 :=
  LocalHeight.absolute pe context job15 s15_35 b015_55 (2181136048717948717948721729/7403776000000000000000012800) (1000255066830769743/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(665961201419660251/500000000000000000),(62041707319602241/200000000000000000),(3273846083113848173/1000000000000000000),(27541238086237609/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1285120925593866011/1000000000000000000),(1000000),(5)⟩
    b015_55_check rfl (b015_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid15 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job15.block.steps, PrimeHeightJob r job15 s := by
  intro s hs
  change s∈[s15_0,s15_1,s15_2,s15_3,s15_4,s15_5,s15_6,s15_7,s15_8,s15_9,s15_10,s15_11,s15_12,s15_13,s15_14,s15_15,s15_16,s15_17,s15_18,s15_19,s15_20,s15_21,s15_22,s15_23,s15_24,s15_25,s15_26,s15_27,s15_28,s15_29,s15_30,s15_31,s15_32,s15_33,s15_34,s15_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s15_0_paid pe
  · exact s15_1_paid pe
  · exact s15_2_paid pe
  · exact s15_3_paid pe
  · exact s15_4_paid pe
  · exact s15_5_paid pe
  · exact s15_6_paid pe
  · exact s15_7_paid pe
  · exact s15_8_paid pe
  · exact s15_9_paid pe
  · exact s15_10_paid pe
  · exact s15_11_paid pe
  · exact s15_12_paid pe
  · exact s15_13_paid pe
  · exact s15_14_paid pe
  · exact s15_15_paid pe
  · exact s15_16_paid pe
  · exact s15_17_paid pe
  · exact s15_18_paid pe
  · exact s15_19_paid pe
  · exact s15_20_paid pe
  · exact s15_21_paid pe
  · exact s15_22_paid pe
  · exact s15_23_paid pe
  · exact s15_24_paid pe
  · exact s15_25_paid pe
  · exact s15_26_paid pe
  · exact s15_27_paid pe
  · exact s15_28_paid pe
  · exact s15_29_paid pe
  · exact s15_30_paid pe
  · exact s15_31_paid pe
  · exact s15_32_paid pe
  · exact s15_33_paid pe
  · exact s15_34_paid pe
  · exact s15_35_paid pe
#print axioms paid15
def s16_0 := job16.block.steps[0]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_56 : PairBlock :=
  ⟨.square (786040744444444444444445807/2673585777777777777777782400) (2940024408335173/10000000000000000) (166490063283184409/125000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(76007037767/200000000000), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (138347/1000000), (80507914159276347/62500000000000000), (914028613574551/250000000000000000), 3, 20461649, (163329173378318509/1000000000000000000), 20, [((76007037767/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (786040744444444444444445807/2673585777777777777777782400), 700, (0)⟩

theorem b016_56_check : b016_56.check r 236 = true := by decide +kernel

theorem b016_56_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((2940024408335173/10000000000000000):ℚ):ℝ)*ℓ + (((166490063283184409/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (786040744444444444444445807/2673585777777777777777782400) (3042/25) (16649006328318440911181471949/12500000000000000000000000000) (331223893853029606176017/50000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (786040744444444444444445807/2673585777777777777777782400) (3042/25) (16649006328318440911181471949/12500000000000000000000000000) (331223893853029606176017/50000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_0 :=
  LocalHeight.absolute pe context job16 s16_0 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(49581858657052321/200000000000000000),(1640119852924145153/500000000000000000),(5524038074653899/250000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(114885052338971633/100000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_1 := job16.block.steps[1]'(by decide +kernel)
theorem s16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_1 :=
  LocalHeight.absolute pe context job16 s16_1 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(133836077092064639/500000000000000000),(1640119852924145153/500000000000000000),(23857615850428707/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(47750586603077133/40000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_2 := job16.block.steps[2]'(by decide +kernel)
theorem s16_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_2 :=
  LocalHeight.absolute pe context job16 s16_2 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(57802094609764133/200000000000000000),(1640119852924145153/500000000000000000),(25759499951595131/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1240434718505858391/1000000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_3 := job16.block.steps[3]'(by decide +kernel)
theorem s16_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_3 :=
  LocalHeight.absolute pe context job16 s16_3 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(312049842414484339/1000000000000000000),(1640119852924145153/500000000000000000),(27812998663246811/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1288929330786946161/1000000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_4 := job16.block.steps[4]'(by decide +kernel)
theorem s16_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_4 :=
  LocalHeight.absolute pe context job16 s16_4 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(168462933408049133/500000000000000000),(1640119852924145153/500000000000000000),(15015099207969423/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(669659916389642159/500000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_5 := job16.block.steps[5]'(by decide +kernel)
theorem s16_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_5 :=
  LocalHeight.absolute pe context job16 s16_5 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(363784960926197237/1000000000000000000),(1640119852924145153/500000000000000000),(32424149147655441/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1391680344011376199/1000000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_6 := job16.block.steps[6]'(by decide +kernel)
theorem s16_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_6 :=
  LocalHeight.absolute pe context job16 s16_6 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(392785211318633271/1000000000000000000),(1640119852924145153/500000000000000000),(35008941112803401/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(723043940851877403/500000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_7 := job16.block.steps[7]'(by decide +kernel)
theorem s16_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_7 :=
  LocalHeight.absolute pe context job16 s16_7 b016_56 (786040744444444444444445807/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(2940024408335173/10000000000000000),(166490063283184409/125000000000000000),(53012163366314553/125000000000000000),(1640119852924145153/500000000000000000),(37799787814273611/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1502622474053825267/1000000000000000000),(1000000),(5)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_8 := job16.block.steps[8]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_57 : PairBlock :=
  ⟨.square (1519/5200) (58423076923076923/200000000000000000) (1331914182992646649/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(153/400), (77/200), (1000000000000000001/1000000000000000000), (21/50), (142211/1000000), (323622723137992773/250000000000000000), (3125758954002409/1000000000000000000), 3, 32744136, (32665476341205591/200000000000000000), 20, [((153/800), (-346573590279972143/500000000000000000))]⟩,
   (1519/5200), 700, (0)⟩

theorem b016_57_check : b016_57.check r 236 = true := by decide +kernel

theorem b016_57_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58423076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331914182992646649/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1519/5200):ℚ)*ℓ)) (Real.exp (((1519/5200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1519/5200) (3042/25) (332978545748161662273779668887/250000000000000000000000000000) (7151417279445908740110371/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1519/5200) (3042/25) (332978545748161662273779668887/250000000000000000000000000000) (7151417279445908740110371/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_8 :=
  LocalHeight.absolute pe context job16 s16_8 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(22662310140276797/125000000000000000),(3300671408961242321/1000000000000000000),(4090249471647311/250000000000000000)⟩ ⟨(1519/5200),0,(982556745610543361/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_9 := job16.block.steps[9]'(by decide +kernel)
theorem s16_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_9 :=
  LocalHeight.absolute pe context job16 s16_9 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(48937813453057507/250000000000000000),(3300671408961242321/1000000000000000000),(1766526575454397/100000000000000000)⟩ ⟨(1519/5200),0,(255242414148458897/250000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_10 := job16.block.steps[10]'(by decide +kernel)
theorem s16_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_10 :=
  LocalHeight.absolute pe context job16 s16_10 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(211356174259558953/1000000000000000000),(3300671408961242321/1000000000000000000),(19073507394952609/1000000000000000000)⟩ ⟨(1519/5200),0,(1060884314663799587/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_11 := job16.block.steps[11]'(by decide +kernel)
theorem s16_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_11 :=
  LocalHeight.absolute pe context job16 s16_11 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(14262818094286357/62500000000000000),(3300671408961242321/1000000000000000000),(20594011400690833/1000000000000000000)⟩ ⟨(1519/5200),0,(137794928800148821/125000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_12 := job16.block.steps[12]'(by decide +kernel)
theorem s16_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_12 :=
  LocalHeight.absolute pe context job16 s16_12 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(49279433695336669/200000000000000000),(3300671408961242321/1000000000000000000),(11117863557806269/500000000000000000)⟩ ⟨(1519/5200),0,(1145456009668255011/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_13 := job16.block.steps[13]'(by decide +kernel)
theorem s16_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_13 :=
  LocalHeight.absolute pe context job16 s16_13 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(266039485640148277/1000000000000000000),(3300671408961242321/1000000000000000000),(960332692334823/40000000000000000)⟩ ⟨(1519/5200),0,(1190237443342421883/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_14 := job16.block.steps[14]'(by decide +kernel)
theorem s16_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_14 :=
  LocalHeight.absolute pe context job16 s16_14 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(287247651250392983/1000000000000000000),(3300671408961242321/1000000000000000000),(25922215045295037/1000000000000000000)⟩ ⟨(1519/5200),0,(1236769600558119259/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_15 := job16.block.steps[15]'(by decide +kernel)
theorem s16_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_15 :=
  LocalHeight.absolute pe context job16 s16_15 b016_57 (1519/5200) (1000255066830769743/1000000000000000000) ⟨(58423076923076923/200000000000000000),(1331914182992646649/1000000000000000000),(155073245894923551/500000000000000000),(3300671408961242321/1000000000000000000),(13994342548535023/500000000000000000)⟩ ⟨(1519/5200),0,(1285120925593866011/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_16 := job16.block.steps[16]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_58 : PairBlock :=
  ⟨.square (121/416) (58173076923076923/200000000000000000) (1331909719886626039/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(77/200), (31/80), (1000000000000000001/1000000000000000000), (21/50), (70793/500000), (32338197052275867/25000000000000000), (320600982574711/100000000000000000), 3, 30346279, (163327617552863343/1000000000000000000), 20, [((77/400), (-346573590279972143/500000000000000000))]⟩,
   (121/416), 700, (0)⟩

theorem b016_58_check : b016_58.check r 236 = true := by decide +kernel

theorem b016_58_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58173076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331909719886626039/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((121/416):ℚ)*ℓ)) (Real.exp (((121/416):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (121/416) (3042/25) (66595485994331301968646168843/50000000000000000000000000000) (1504668556232677117943719/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (121/416) (3042/25) (66595485994331301968646168843/50000000000000000000000000000) (1504668556232677117943719/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_16 :=
  LocalHeight.absolute pe context job16 s16_16 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(22662310140276797/125000000000000000),(3314346266766325233/1000000000000000000),(3299361177973093/200000000000000000)⟩ ⟨(121/416),0,(982556745610543361/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_17 := job16.block.steps[17]'(by decide +kernel)
theorem s16_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_17 :=
  LocalHeight.absolute pe context job16 s16_17 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(48937813453057507/250000000000000000),(3314346266766325233/1000000000000000000),(3562380023097133/200000000000000000)⟩ ⟨(121/416),0,(255242414148458897/250000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_18 := job16.block.steps[18]'(by decide +kernel)
theorem s16_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_18 :=
  LocalHeight.absolute pe context job16 s16_18 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(211356174259558953/1000000000000000000),(3314346266766325233/1000000000000000000),(4807957792589169/250000000000000000)⟩ ⟨(121/416),0,(1060884314663799587/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_19 := job16.block.steps[19]'(by decide +kernel)
theorem s16_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_19 :=
  LocalHeight.absolute pe context job16 s16_19 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(14262818094286357/62500000000000000),(3314346266766325233/1000000000000000000),(20764956448612883/1000000000000000000)⟩ ⟨(121/416),0,(137794928800148821/125000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_20 := job16.block.steps[20]'(by decide +kernel)
theorem s16_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_20 :=
  LocalHeight.absolute pe context job16 s16_20 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(49279433695336669/200000000000000000),(3314346266766325233/1000000000000000000),(5605074895018343/250000000000000000)⟩ ⟨(121/416),0,(1145456009668255011/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_21 := job16.block.steps[21]'(by decide +kernel)
theorem s16_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_21 :=
  LocalHeight.absolute pe context job16 s16_21 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(266039485640148277/1000000000000000000),(3314346266766325233/1000000000000000000),(242076035412931/10000000000000000)⟩ ⟨(121/416),0,(1190237443342421883/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_22 := job16.block.steps[22]'(by decide +kernel)
theorem s16_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_22 :=
  LocalHeight.absolute pe context job16 s16_22 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(287247651250392983/1000000000000000000),(3314346266766325233/1000000000000000000),(26137388000526819/1000000000000000000)⟩ ⟨(121/416),0,(1236769600558119259/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_23 := job16.block.steps[23]'(by decide +kernel)
theorem s16_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_23 :=
  LocalHeight.absolute pe context job16 s16_23 b016_58 (121/416) (1000255066830769743/1000000000000000000) ⟨(58173076923076923/200000000000000000),(1331909719886626039/1000000000000000000),(155073245894923551/500000000000000000),(3314346266766325233/1000000000000000000),(14110505617062637/500000000000000000)⟩ ⟨(121/416),0,(1285120925593866011/1000000000000000000),(1000000),(4)⟩
    b016_58_check rfl (b016_58_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_24 := job16.block.steps[24]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_59 : PairBlock :=
  ⟨.square (753/2600) (57923076923076923/200000000000000000) (665952512333381333/500000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(31/80), (39/100), (1000000000000000001/1000000000000000000), (21/50), (140961/1000000), (10097969900449323/7812500000000000), (102760033183559/31250000000000000), 3, 28124017, (20415984004457571/125000000000000000), 20, [((31/160), (-346573590279972143/500000000000000000))]⟩,
   (753/2600), 700, (0)⟩

theorem b016_59_check : b016_59.check r 236 = true := by decide +kernel

theorem b016_59_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((57923076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665952512333381333/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((753/2600):ℚ)*ℓ)) (Real.exp (((753/2600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (753/2600) (3042/25) (166488128083345333337380421673/125000000000000000000000000000) (3957305551555554206526109/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (753/2600) (3042/25) (166488128083345333337380421673/125000000000000000000000000000) (3957305551555554206526109/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_24 :=
  LocalHeight.absolute pe context job16 s16_24 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(22662310140276797/125000000000000000),(1664067464130487267/500000000000000000),(415857802618203/25000000000000000)⟩ ⟨(753/2600),0,(982556745610543361/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_25 := job16.block.steps[25]'(by decide +kernel)
theorem s16_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_25 :=
  LocalHeight.absolute pe context job16 s16_25 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(48937813453057507/250000000000000000),(1664067464130487267/500000000000000000),(8980184033117931/500000000000000000)⟩ ⟨(753/2600),0,(255242414148458897/250000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_26 := job16.block.steps[26]'(by decide +kernel)
theorem s16_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_26 :=
  LocalHeight.absolute pe context job16 s16_26 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(211356174259558953/1000000000000000000),(1664067464130487267/500000000000000000),(19392134705887633/1000000000000000000)⟩ ⟨(753/2600),0,(1060884314663799587/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_27 := job16.block.steps[27]'(by decide +kernel)
theorem s16_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_27 :=
  LocalHeight.absolute pe context job16 s16_27 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(14262818094286357/62500000000000000),(1664067464130487267/500000000000000000),(20938039079402079/1000000000000000000)⟩ ⟨(753/2600),0,(137794928800148821/125000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_28 := job16.block.steps[28]'(by decide +kernel)
theorem s16_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_28 :=
  LocalHeight.absolute pe context job16 s16_28 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(49279433695336669/200000000000000000),(1664067464130487267/500000000000000000),(5651795007868137/250000000000000000)⟩ ⟨(753/2600),0,(1145456009668255011/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_29 := job16.block.steps[29]'(by decide +kernel)
theorem s16_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_29 :=
  LocalHeight.absolute pe context job16 s16_29 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(266039485640148277/1000000000000000000),(1664067464130487267/500000000000000000),(12204690874758029/500000000000000000)⟩ ⟨(753/2600),0,(1190237443342421883/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_30 := job16.block.steps[30]'(by decide +kernel)
theorem s16_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_30 :=
  LocalHeight.absolute pe context job16 s16_30 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(287247651250392983/1000000000000000000),(1664067464130487267/500000000000000000),(26355251586626049/1000000000000000000)⟩ ⟨(753/2600),0,(1236769600558119259/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_31 := job16.block.steps[31]'(by decide +kernel)
theorem s16_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_31 :=
  LocalHeight.absolute pe context job16 s16_31 b016_59 (753/2600) (1000255066830769743/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665952512333381333/500000000000000000),(155073245894923551/500000000000000000),(1664067464130487267/500000000000000000),(28456242494061779/1000000000000000000)⟩ ⟨(753/2600),0,(1285120925593866011/1000000000000000000),(1000000),(4)⟩
    b016_59_check rfl (b016_59_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_32 := job16.block.steps[32]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_60 : PairBlock :=
  ⟨.square (773186966666666666666668007/2673585777777777777777782400) (9037335891432031/31250000000000000) (1331903390391075001/1000000000000000000) (1000255066830769743/1000000000000000000),
   ⟨(39/100), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (140751/1000000), (32305065213665463/25000000000000000), (331644928778179/100000000000000000), 3, 27414473, (163327961978831761/1000000000000000000), 20, [((39/200), (-346573590279972143/500000000000000000))]⟩,
   (773186966666666666666668007/2673585777777777777777782400), 700, (0)⟩

theorem b016_60_check : b016_60.check r 236 = true := by decide +kernel

theorem b016_60_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((9037335891432031/31250000000000000):ℚ):ℝ)*ℓ + (((1331903390391075001/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3042/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (773186966666666666666668007/2673585777777777777777782400) (3042/25) (66595169519553750056940302829/50000000000000000000000000000) (1610160148749981019899057/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (773186966666666666666668007/2673585777777777777777782400) (3042/25) (66595169519553750056940302829/50000000000000000000000000000) (1610160148749981019899057/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_32 :=
  LocalHeight.absolute pe context job16 s16_32 b016_60 (773186966666666666666668007/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331903390391075001/1000000000000000000),(136198818075563621/500000000000000000),(333280077596868283/100000000000000000),(25062852400035199/1000000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(75273523118468803/62500000000000000),(1000000),(4)⟩
    b016_60_check rfl (b016_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_33 := job16.block.steps[33]'(by decide +kernel)
theorem s16_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_33 :=
  LocalHeight.absolute pe context job16 s16_33 b016_60 (773186966666666666666668007/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331903390391075001/1000000000000000000),(294112661518250663/1000000000000000000),(333280077596868283/100000000000000000),(13530407841945813/500000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(250292257271689367/200000000000000000),(1000000),(4)⟩
    b016_60_check rfl (b016_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_34 := job16.block.steps[34]'(by decide +kernel)
theorem s16_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_34 :=
  LocalHeight.absolute pe context job16 s16_34 b016_60 (773186966666666666666668007/2673585777777777777777782400) (1000255066830769743/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331903390391075001/1000000000000000000),(155073245894923551/500000000000000000),(333280077596868283/100000000000000000),(7134015419470353/250000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(1285120925593866011/1000000000000000000),(1000000),(4)⟩
    b016_60_check rfl (b016_60_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid16 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job16.block.steps, PrimeHeightJob r job16 s := by
  intro s hs
  change s∈[s16_0,s16_1,s16_2,s16_3,s16_4,s16_5,s16_6,s16_7,s16_8,s16_9,s16_10,s16_11,s16_12,s16_13,s16_14,s16_15,s16_16,s16_17,s16_18,s16_19,s16_20,s16_21,s16_22,s16_23,s16_24,s16_25,s16_26,s16_27,s16_28,s16_29,s16_30,s16_31,s16_32,s16_33,s16_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s16_0_paid pe
  · exact s16_1_paid pe
  · exact s16_2_paid pe
  · exact s16_3_paid pe
  · exact s16_4_paid pe
  · exact s16_5_paid pe
  · exact s16_6_paid pe
  · exact s16_7_paid pe
  · exact s16_8_paid pe
  · exact s16_9_paid pe
  · exact s16_10_paid pe
  · exact s16_11_paid pe
  · exact s16_12_paid pe
  · exact s16_13_paid pe
  · exact s16_14_paid pe
  · exact s16_15_paid pe
  · exact s16_16_paid pe
  · exact s16_17_paid pe
  · exact s16_18_paid pe
  · exact s16_19_paid pe
  · exact s16_20_paid pe
  · exact s16_21_paid pe
  · exact s16_22_paid pe
  · exact s16_23_paid pe
  · exact s16_24_paid pe
  · exact s16_25_paid pe
  · exact s16_26_paid pe
  · exact s16_27_paid pe
  · exact s16_28_paid pe
  · exact s16_29_paid pe
  · exact s16_30_paid pe
  · exact s16_31_paid pe
  · exact s16_32_paid pe
  · exact s16_33_paid pe
  · exact s16_34_paid pe
#print axioms paid16
end
end ClosedCusp.Medium293Row234.Point8

namespace ClosedCusp.Medium293Row234
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[9, 10, 11, 12, 13, 14, 15, 16],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Point8.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Point8.paid10 pe
  rcases listed with rfl | listed
  · have e : job11=b := Option.some.inj atJob
    exact e ▸ Point8.paid11 pe
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Point8.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Point8.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Point8.paid14 pe
  rcases listed with rfl | listed
  · have e : job15=b := Option.some.inj atJob
    exact e ▸ Point8.paid15 pe
  subst j
  have e : job16=b := Option.some.inj atJob
  exact e ▸ Point8.paid16 pe
end
end ClosedCusp.Medium293Row234
