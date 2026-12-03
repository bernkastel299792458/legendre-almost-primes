import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor00
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor01
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor02
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor03
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor04
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor05
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R232Cofactor06
import RowWheel
import S8.Medium293.R232Ledger
import S9High.Substep
import SmoothPrices.Restore

namespace ClosedCusp.Medium293Row232.Point0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s1_0 := job1.block.steps[0]'(by decide +kernel)
theorem s1_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_0 :=
  S8FlexTree.price_substep r job1 _ s1_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
def s1_1 := job1.block.steps[1]'(by decide +kernel)
theorem s1_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_1 :=
  S8FlexTree.price_substep r job1 _ s1_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
def s1_2 := job1.block.steps[2]'(by decide +kernel)
theorem s1_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_2 :=
  S8FlexTree.price_substep r job1 _ s1_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
def s1_3 := job1.block.steps[3]'(by decide +kernel)
theorem s1_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_3 :=
  S8FlexTree.price_substep r job1 _ s1_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
def s1_4 := job1.block.steps[4]'(by decide +kernel)
theorem s1_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_4 :=
  S8FlexTree.price_substep r job1 _ s1_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
def s1_5 := job1.block.steps[5]'(by decide +kernel)
theorem s1_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job1 s1_5 :=
  S8FlexTree.price_substep r job1 _ s1_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J1K0End5MixedD2.paid pe)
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
  S8FlexTree.price_substep r job2 _ s2_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_1 := job2.block.steps[1]'(by decide +kernel)
theorem s2_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_1 :=
  S8FlexTree.price_substep r job2 _ s2_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_2 := job2.block.steps[2]'(by decide +kernel)
theorem s2_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_2 :=
  S8FlexTree.price_substep r job2 _ s2_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_3 := job2.block.steps[3]'(by decide +kernel)
theorem s2_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_3 :=
  S8FlexTree.price_substep r job2 _ s2_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_4 := job2.block.steps[4]'(by decide +kernel)
theorem s2_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_4 :=
  S8FlexTree.price_substep r job2 _ s2_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_5 := job2.block.steps[5]'(by decide +kernel)
theorem s2_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_5 :=
  S8FlexTree.price_substep r job2 _ s2_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K0End5MixedD2.paid pe)
def s2_6 := job2.block.steps[6]'(by decide +kernel)
theorem s2_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_6 :=
  S8FlexTree.price_substep r job2 _ s2_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K6End8MixedD2.paid pe)
def s2_7 := job2.block.steps[7]'(by decide +kernel)
theorem s2_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_7 :=
  S8FlexTree.price_substep r job2 _ s2_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K6End8MixedD2.paid pe)
def s2_8 := job2.block.steps[8]'(by decide +kernel)
theorem s2_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_8 :=
  S8FlexTree.price_substep r job2 _ s2_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J2K6End8MixedD2.paid pe)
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
  S8FlexTree.price_substep r job3 _ s3_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_1 := job3.block.steps[1]'(by decide +kernel)
theorem s3_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_1 :=
  S8FlexTree.price_substep r job3 _ s3_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_2 := job3.block.steps[2]'(by decide +kernel)
theorem s3_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_2 :=
  S8FlexTree.price_substep r job3 _ s3_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_3 := job3.block.steps[3]'(by decide +kernel)
theorem s3_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_3 :=
  S8FlexTree.price_substep r job3 _ s3_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_4 := job3.block.steps[4]'(by decide +kernel)
theorem s3_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_4 :=
  S8FlexTree.price_substep r job3 _ s3_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_5 := job3.block.steps[5]'(by decide +kernel)
theorem s3_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_5 :=
  S8FlexTree.price_substep r job3 _ s3_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K0End5MixedD2.paid pe)
def s3_6 := job3.block.steps[6]'(by decide +kernel)
theorem s3_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_6 :=
  S8FlexTree.price_substep r job3 _ s3_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K6End9MixedD2.paid pe)
def s3_7 := job3.block.steps[7]'(by decide +kernel)
theorem s3_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_7 :=
  S8FlexTree.price_substep r job3 _ s3_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K6End9MixedD2.paid pe)
def s3_8 := job3.block.steps[8]'(by decide +kernel)
theorem s3_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_8 :=
  S8FlexTree.price_substep r job3 _ s3_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K6End9MixedD2.paid pe)
def s3_9 := job3.block.steps[9]'(by decide +kernel)
theorem s3_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_9 :=
  S8FlexTree.price_substep r job3 _ s3_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J3K6End9MixedD2.paid pe)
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
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K0End5MixedD2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K6End11MixedD2.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K12End17MixedD2.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K18End23MixedD2.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K24End29MixedD2.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K30End35MixedD2.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K36End41MixedD2.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K42End47MixedD2.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K48End53MixedD2.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J4K54End59MixedD2.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
/-- plan block 4 (absolute), plan cells all; engine pair fee 0.134555729, Lean charge ≤ 0.134555729. -/
def b004_0 : PairBlock :=
  ⟨.square (11693338366666666666666686889/32083029333333333333333388800) (329476786291909761/1000000000000000000) (63241050079990571/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(727/3200), (228750022027/1000000000000), (250000000000312493/250000000000000000), (21/50), (158/625), (332884624482294747/250000000000000000), (38458505901751/1000000000000000000), 4, 17580158076806, (163357069988828103/1000000000000000000), 20, [((133033/500000), (157968730577862511/1000000000000000000)), ((292597/1000000), (253020567900635319/1000000000000000000)), ((319129/1000000), (21238733876791309/62500000000000000))]⟩,
   (727/3200), 700, (13455572854697809/100000000000000000)⟩

theorem b004_0_check : b004_0.check r 234 = true := by decide +kernel

def b004_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4726717114045589245969/10000000000000000000000), (21/50), (250000000000312492989021043963/250000000000000000000000000000), (332998706278059226285898896209/250000000000000000000000000000), (431240646924571367034597/1000000000000000000000000000000)⟩
theorem b004_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329476786291909761/1000000000000000000):ℚ):ℝ)*ℓ + (((63241050079990571/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((11693338366666666666666686889/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((727/3200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3016/25) b004_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3016/25) b004_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329476786291909761/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3016/25) b004_0_w := by decide +kernel
  have ed : ((63241050079990571/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (11693338366666666666666686889/32083029333333333333333388800) (727/3200) (3016/25) b004_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  LocalHeight.absolute pe context job4 s4_60 b004_0 (11693338366666666666666686889/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(329476786291909761/1000000000000000000),(63241050079990571/100000000000000000),(4641070702302031/250000000000000000),(2987981341811864577/1000000000000000000),(692666544695841/500000000000000000)⟩ ⟨(11693338366666666666666686889/32083029333333333333333388800),0,(157190470923619449/500000000000000000),(1000000),(5)⟩
    b004_0_check rfl (b004_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  LocalHeight.absolute pe context job4 s4_61 b004_0 (11693338366666666666666686889/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(329476786291909761/1000000000000000000),(63241050079990571/100000000000000000),(3712876293786231/200000000000000000),(2987981341811864577/1000000000000000000),(692670225866299/500000000000000000)⟩ ⟨(11693338366666666666666686889/32083029333333333333333388800),0,(157190888616774607/500000000000000000),(1000000),(5)⟩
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
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K0End5MixedD2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K6End11MixedD2.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K12End17MixedD2.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K18End23MixedD2.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K24End29MixedD2.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K30End35MixedD2.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J5K36End41MixedD2.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
/-- plan block 5 (absolute), plan cells all; engine pair fee 0.101456537, Lean charge ≤ 0.101456537. -/
def b005_1 : PairBlock :=
  ⟨.square (138460248833333333333333572823/384996352000000000000000665600) (167217423190237723/500000000000000000) (741047492625982789/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(193/800), (121128813103/500000000000), (20000000000004583/20000000000000000), (21/50), (47803/200000), (66559831019535387/50000000000000000), (13389660154871/200000000000000000), 4, 3332585683011, (163357070012600157/1000000000000000000), 20, [((51063/200000), (566643367089517/10000000000000000)), ((56689/200000), (32236872120051391/200000000000000000)), ((12463/40000), (15987896218334137/62500000000000000))]⟩,
   (193/800), 700, (12682067100476737/125000000000000000)⟩

theorem b005_1_check : b005_1.check r 234 = true := by decide +kernel

def b005_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (798541904485877312313/2000000000000000000000), (21/50), (250000000000057287476165876601/250000000000000000000000000000), (16649921444462689704115972461/12500000000000000000000000000), (26185179103431961342513/50000000000000000000000000000)⟩
theorem b005_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((167217423190237723/500000000000000000):ℚ):ℝ)*ℓ + (((741047492625982789/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((138460248833333333333333572823/384996352000000000000000665600):ℚ)*ℓ)) (Real.exp (((193/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3016/25) b005_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3016/25) b005_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((167217423190237723/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3016/25) b005_1_w := by decide +kernel
  have ed : ((741047492625982789/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (138460248833333333333333572823/384996352000000000000000665600) (193/800) (3016/25) b005_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  LocalHeight.absolute pe context job5 s5_42 b005_1 (138460248833333333333333572823/384996352000000000000000665600) (1000273763414840269/1000000000000000000) ⟨(167217423190237723/500000000000000000),(741047492625982789/1000000000000000000),(46169745263150729/1000000000000000000),(2936642120011906723/1000000000000000000),(1663918949044489/500000000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(49578782993429331/100000000000000000),(1000000),(5)⟩
    b005_1_check rfl (b005_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  LocalHeight.absolute pe context job5 s5_43 b005_1 (138460248833333333333333572823/384996352000000000000000665600) (1000273763414840269/1000000000000000000) ⟨(167217423190237723/500000000000000000),(741047492625982789/1000000000000000000),(9391517211974309/200000000000000000),(2936642120011906723/1000000000000000000),(10576950446807/3125000000000000)⟩ ⟨(138460248833333333333333572823/384996352000000000000000665600),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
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
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K0End5MixedD2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K6End11MixedD2.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K12End17MixedD2.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K18End23MixedD2.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K24End29MixedD2.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K30End34MixedD2.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K30End34MixedD2.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K30End34MixedD2.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K30End34MixedD2.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J6K30End34MixedD2.paid pe)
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
  S8FlexTree.price_substep r job7 _ s7_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K0End5MixedD2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K6End11MixedD2.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K12End17MixedD2.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K18End23MixedD2.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K24End29MixedD2.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J7K30End35MixedD2.paid pe)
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
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K0End5MixedD2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K6End11MixedD2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K12End17MixedD2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K18End23MixedD2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K24End29MixedD2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K30End34MixedD2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K30End34MixedD2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K30End34MixedD2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K30End34MixedD2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J8K30End34MixedD2.paid pe)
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
end ClosedCusp.Medium293Row232.Point0

namespace ClosedCusp.Medium293Row232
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
end ClosedCusp.Medium293Row232

namespace ClosedCusp.Medium293Row232.Point8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K0End5MixedD2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K6End11MixedD2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K12End17MixedD2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K18End23MixedD2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (PackedActualCoupon232J9K24End29MixedD2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0335166842, Lean charge ≤ 0.0335166842. -/
def b009_0 : PairBlock :=
  ⟨.square (2833/8320) (2678322528811463/8000000000000000) (1052301634699497241/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(451/1600), (91/320), (200000000000000341/200000000000000000), (21/50), (49411/250000), (41492476862659533/31250000000000000), (44174379113489/125000000000000000), 4, 22657848930, (163357074297576837/1000000000000000000), 20, [((285659/1000000), (6667540753143427/500000000000000000)), ((73307/250000), (19743376574765347/500000000000000000)), ((300797/1000000), (64971908364752863/1000000000000000000))]⟩,
   (451/1600), 700, (33516684196117679/1000000000000000000)⟩

theorem b009_0_check : b009_0.check r 234 = true := by decide +kernel

def b009_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (944827673702282664029/5000000000000000000000), (21/50), (500000000000000852339134938817/500000000000000000000000000000), (1664983042208126777781832701/1250000000000000000000000000), (5652597291074072722433/5000000000000000000000000000)⟩
theorem b009_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((2678322528811463/8000000000000000):ℚ):ℝ)*ℓ + (((1052301634699497241/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2833/8320):ℚ)*ℓ)) (Real.exp (((451/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2833/8320) (451/1600) (3016/25) b009_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2833/8320) (451/1600) (3016/25) b009_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((2678322528811463/8000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2833/8320) (451/1600) (3016/25) b009_0_w := by decide +kernel
  have ed : ((1052301634699497241/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2833/8320) (451/1600) (3016/25) b009_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  LocalHeight.absolute pe context job9 s9_30 b009_0 (2833/8320) (1000273763414840269/1000000000000000000) ⟨(2678322528811463/8000000000000000),(1052301634699497241/1000000000000000000),(22192554674124259/200000000000000000),(181983132443573769/62500000000000000),(7861900699820099/1000000000000000000)⟩ ⟨(2833/8320),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  LocalHeight.absolute pe context job9 s9_31 b009_0 (2833/8320) (1000273763414840269/1000000000000000000) ⟨(2678322528811463/8000000000000000),(1052301634699497241/1000000000000000000),(119730665975234789/1000000000000000000),(181983132443573769/62500000000000000),(1696624152456247/200000000000000000)⟩ ⟨(2833/8320),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b009_0_check rfl (b009_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0340719626, Lean charge ≤ 0.0340719626. -/
def b009_1 : PairBlock :=
  ⟨.square (14193/41600) (67169640617201121/200000000000000000) (265612073697577043/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(91/320), (459/1600), (1000000000000001261/1000000000000000000), (21/50), (24393/125000), (20739230574711453/15625000000000000), (24423141762849/62500000000000000), 4, 16758512247, (163357075816301291/1000000000000000000), 20, [((143767/500000), (5523662204745579/500000000000000000)), ((293853/1000000), (32785852591785459/1000000000000000000)), ((75043/250000), (27030926995779151/500000000000000000))]⟩,
   (91/320), 700, (17035981285311913/500000000000000000)⟩

theorem b009_1_check : b009_1.check r 234 = true := by decide +kernel

def b009_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1821102073268253050447/10000000000000000000000), (21/50), (50000000000000063041888378201/50000000000000000000000000000), (332996699008603182643157981703/250000000000000000000000000000), (1100330465605785614006099/1000000000000000000000000000000)⟩
theorem b009_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((67169640617201121/200000000000000000):ℚ):ℝ)*ℓ + (((265612073697577043/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14193/41600):ℚ)*ℓ)) (Real.exp (((91/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14193/41600) (91/320) (3016/25) b009_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14193/41600) (91/320) (3016/25) b009_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((67169640617201121/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14193/41600) (91/320) (3016/25) b009_1_w := by decide +kernel
  have ed : ((265612073697577043/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14193/41600) (91/320) (3016/25) b009_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  LocalHeight.absolute pe context job9 s9_32 b009_1 (14193/41600) (1000273763414840269/1000000000000000000) ⟨(67169640617201121/200000000000000000),(265612073697577043/250000000000000000),(44817577120019409/250000000000000000),(1451043120003137833/500000000000000000),(6308786414451931/500000000000000000)⟩ ⟨(14193/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b009_1_check rfl (b009_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0307249093, Lean charge ≤ 0.0307249093. -/
def b009_2 : PairBlock :=
  ⟨.square (14113/41600) (334269928101558099/1000000000000000000) (535406486476601959/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(91/320), (459/1600), (1000000000000001261/1000000000000000000), (21/50), (24393/125000), (20739230574711453/15625000000000000), (24423141762849/62500000000000000), 4, 16758512247, (163357075816301291/1000000000000000000), 20, [((143767/500000), (5523662204745579/500000000000000000)), ((293853/1000000), (32785852591785459/1000000000000000000)), ((75043/250000), (27030926995779151/500000000000000000))]⟩,
   (91/320), 700, (15362454625426241/500000000000000000)⟩

theorem b009_2_check : b009_2.check r 234 = true := by decide +kernel

def b009_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1764576804416069826799/10000000000000000000000), (21/50), (50000000000000063041888378201/50000000000000000000000000000), (332996433601796337271614177627/250000000000000000000000000000), (1188799401220909461940791/1000000000000000000000000000000)⟩
theorem b009_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334269928101558099/1000000000000000000):ℚ):ℝ)*ℓ + (((535406486476601959/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14113/41600):ℚ)*ℓ)) (Real.exp (((91/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14113/41600) (91/320) (3016/25) b009_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14113/41600) (91/320) (3016/25) b009_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334269928101558099/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14113/41600) (91/320) (3016/25) b009_2_w := by decide +kernel
  have ed : ((535406486476601959/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14113/41600) (91/320) (3016/25) b009_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  LocalHeight.absolute pe context job9 s9_33 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(75864190148853623/1000000000000000000),(2914855614084043661/1000000000000000000),(1077321699336073/200000000000000000)⟩ ⟨(14113/41600),0,(317764619312423597/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  LocalHeight.absolute pe context job9 s9_34 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(40929357361389607/500000000000000000),(2914855614084043661/1000000000000000000),(5812239574269279/1000000000000000000)⟩ ⟨(14113/41600),0,(330080286687578213/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  LocalHeight.absolute pe context job9 s9_35 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(8832690578937929/100000000000000000),(2914855614084043661/1000000000000000000),(6271502539960167/1000000000000000000)⟩ ⟨(14113/41600),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  LocalHeight.absolute pe context job9 s9_36 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(95306190828267241/1000000000000000000),(2914855614084043661/1000000000000000000),(169176371715853/25000000000000000)⟩ ⟨(14113/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  LocalHeight.absolute pe context job9 s9_37 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(10283695470838391/100000000000000000),(2914855614084043661/1000000000000000000),(3650882009799489/500000000000000000)⟩ ⟨(14113/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  LocalHeight.absolute pe context job9 s9_38 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(22192554674124259/200000000000000000),(2914855614084043661/1000000000000000000),(6302979223063/800000000000000)⟩ ⟨(14113/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  LocalHeight.absolute pe context job9 s9_39 b009_2 (14113/41600) (1000273763414840269/1000000000000000000) ⟨(334269928101558099/1000000000000000000),(535406486476601959/500000000000000000),(119730665975234789/1000000000000000000),(2914855614084043661/1000000000000000000),(8501273412264113/1000000000000000000)⟩ ⟨(14113/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b009_2_check rfl (b009_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0286615752, Lean charge ≤ 0.0286615752. -/
def b009_3 : PairBlock :=
  ⟨.square (65179991633333333333333446139/192498176000000000000000332800) (66838849829672747/200000000000000000) (6791400016836301/6250000000000000) (1000273763414840269/1000000000000000000),
   ⟨(459/1600), (9005733763/31250000000), (1000000000000000933/1000000000000000000), (21/50), (193239/1000000), (41466794157626397/31250000000000000), (52735280791201/125000000000000000), 4, 13317608714, (81678538661698317/500000000000000000), 20, [((289509/1000000), (9139803797918561/1000000000000000000)), ((36847/125000), (1086766602404803/40000000000000000)), ((75011/250000), (2805159359597193/62500000000000000))]⟩,
   (459/1600), 700, (28661575239146377/1000000000000000000)⟩

theorem b009_3_check : b009_3.check r 234 = true := by decide +kernel

def b009_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1657745648561119674781/10000000000000000000000), (21/50), (781250000000000728561174951/781250000000000000000000000), (332996338527607595241850089777/250000000000000000000000000000), (1220490797468252716636741/1000000000000000000000000000000)⟩
theorem b009_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66838849829672747/200000000000000000):ℚ):ℝ)*ℓ + (((6791400016836301/6250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((65179991633333333333333446139/192498176000000000000000332800):ℚ)*ℓ)) (Real.exp (((459/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3016/25) b009_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3016/25) b009_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66838849829672747/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3016/25) b009_3_w := by decide +kernel
  have ed : ((6791400016836301/6250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (65179991633333333333333446139/192498176000000000000000332800) (459/1600) (3016/25) b009_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  LocalHeight.absolute pe context job9 s9_40 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000273763414840269/1000000000000000000) ⟨(66838849829672747/200000000000000000),(6791400016836301/6250000000000000),(93959418980661169/1000000000000000000),(2914394669188545679/1000000000000000000),(1667319179233949/250000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(5525572917667529/7812500000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  LocalHeight.absolute pe context job9 s9_41 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000273763414840269/1000000000000000000) ⟨(66838849829672747/200000000000000000),(6791400016836301/6250000000000000),(101383765631250901/1000000000000000000),(2914394669188545679/1000000000000000000),(899532472283253/125000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(734685268550616803/1000000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  LocalHeight.absolute pe context job9 s9_42 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000273763414840269/1000000000000000000) ⟨(66838849829672747/200000000000000000),(6791400016836301/6250000000000000),(27348689586107323/250000000000000000),(2914394669188545679/1000000000000000000),(1941220802279237/250000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(381579806765552637/500000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  LocalHeight.absolute pe context job9 s9_43 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000273763414840269/1000000000000000000) ⟨(66838849829672747/200000000000000000),(6791400016836301/6250000000000000),(118038751852666093/1000000000000000000),(2914394669188545679/1000000000000000000),(4189218643365479/500000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(792737544437125351/1000000000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_44 := job9.block.steps[44]'(by decide +kernel)
theorem s9_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_44 :=
  LocalHeight.absolute pe context job9 s9_44 b009_3 (65179991633333333333333446139/192498176000000000000000332800) (1000273763414840269/1000000000000000000) ⟨(66838849829672747/200000000000000000),(6791400016836301/6250000000000000),(119730665975234789/1000000000000000000),(2914394669188545679/1000000000000000000),(1699706004048837/200000000000000000)⟩ ⟨(65179991633333333333333446139/192498176000000000000000332800),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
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
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0300125133, Lean charge ≤ 0.0300125133. -/
def b010_4 : PairBlock :=
  ⟨.square (2823/8320) (335015038053872189/1000000000000000000) (1090293169049314513/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(57636696083/200000000000), (93/320), (1000000000000000797/1000000000000000000), (21/50), (47841/250000), (331635233642048703/250000000000000000), (454922119317099/1000000000000000000), 4, 10621573015, (163357079186515197/1000000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (30012513284113459/1000000000000000000)⟩

theorem b010_4_check : b010_4.check r 234 = true := by decide +kernel

def b010_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1632958113604196486371/10000000000000000000000), (21/50), (250000000000000199095027413323/250000000000000000000000000000), (33299644049017195565380855839/25000000000000000000000000000), (118650327601478206381387/100000000000000000000000000000)⟩
theorem b010_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335015038053872189/1000000000000000000):ℚ):ℝ)*ℓ + (((1090293169049314513/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2823/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335015038053872189/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_4_w := by decide +kernel
  have ed : ((1090293169049314513/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2823/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_4 (2823/8320) (1000273763414840269/1000000000000000000) ⟨(335015038053872189/1000000000000000000),(1090293169049314513/1000000000000000000),(44817577120019409/250000000000000000),(2907184896782989953/1000000000000000000),(12661792322849383/1000000000000000000)⟩ ⟨(2823/8320),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0267883198, Lean charge ≤ 0.0267883198. -/
def b010_5 : PairBlock :=
  ⟨.square (2807/8320) (83350137673206243/250000000000000000) (1098704125079918077/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(57636696083/200000000000), (93/320), (1000000000000000797/1000000000000000000), (21/50), (47841/250000), (331635233642048703/250000000000000000), (454922119317099/1000000000000000000), 4, 10621573015, (163357079186515197/1000000000000000000), 20, [((72599/250000), (1529629338639377/200000000000000000)), ((14741/50000), (4553527712246987/200000000000000000)), ((59849/200000), (9416318450709189/250000000000000000))]⟩,
   (27737397166666666666666714501/96249088000000000000000166400), 700, (13394159885247531/500000000000000000)⟩

theorem b010_5_check : b010_5.check r 234 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (31522391893762021367/200000000000000000000), (21/50), (250000000000000199095027413323/250000000000000000000000000000), (332996154297927314599825849233/250000000000000000000000000000), (1281900690895133391383589/1000000000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83350137673206243/250000000000000000):ℚ):ℝ)*ℓ + (((1098704125079918077/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2807/8320):ℚ)*ℓ)) (Real.exp (((27737397166666666666666714501/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83350137673206243/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_5_w := by decide +kernel
  have ed : ((1098704125079918077/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2807/8320) (27737397166666666666666714501/96249088000000000000000166400) (3016/25) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  LocalHeight.absolute pe context job10 s10_1 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(75864190148853623/1000000000000000000),(2920304828428884109/1000000000000000000),(1351675149118499/250000000000000000)⟩ ⟨(2807/8320),0,(317764619312423597/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  LocalHeight.absolute pe context job10 s10_2 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(40929357361389607/500000000000000000),(2920304828428884109/1000000000000000000),(1458479820485281/250000000000000000)⟩ ⟨(2807/8320),0,(330080286687578213/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  LocalHeight.absolute pe context job10 s10_3 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(8832690578937929/100000000000000000),(2920304828428884109/1000000000000000000),(6294895302765659/1000000000000000000)⟩ ⟨(2807/8320),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  LocalHeight.absolute pe context job10 s10_4 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(95306190828267241/1000000000000000000),(2920304828428884109/1000000000000000000),(6792296046234713/1000000000000000000)⟩ ⟨(2807/8320),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  LocalHeight.absolute pe context job10 s10_5 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(10283695470838391/100000000000000000),(2920304828428884109/1000000000000000000),(7328999667306017/1000000000000000000)⟩ ⟨(2807/8320),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  LocalHeight.absolute pe context job10 s10_6 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(22192554674124259/200000000000000000),(2920304828428884109/1000000000000000000),(7908111742736539/1000000000000000000)⟩ ⟨(2807/8320),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  LocalHeight.absolute pe context job10 s10_7 b010_5 (2807/8320) (1000273763414840269/1000000000000000000) ⟨(83350137673206243/250000000000000000),(1098704125079918077/1000000000000000000),(119730665975234789/1000000000000000000),(2920304828428884109/1000000000000000000),(8532983241162467/1000000000000000000)⟩ ⟨(2807/8320),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0275371489, Lean charge ≤ 0.0275371489. -/
def b010_6 : PairBlock :=
  ⟨.square (14063/41600) (334377335811780023/1000000000000000000) (221648224312574791/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(93/320), (469/1600), (500000000000000297/500000000000000000), (21/50), (94447/500000), (331492714756169829/250000000000000000), (502428414610057/1000000000000000000), 4, 7884559261, (40839270595323263/250000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (27537148882744579/1000000000000000000)⟩

theorem b010_6_check : b010_6.check r 234 = true := by decide +kernel

def b010_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (151168570261409361787/1000000000000000000000), (21/50), (250000000000000148300009436203/250000000000000000000000000000), (41624532124024771207360932711/31250000000000000000000000000), (155958658409597546355763/125000000000000000000000000000)⟩
theorem b010_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334377335811780023/1000000000000000000):ℚ):ℝ)*ℓ + (((221648224312574791/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14063/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14063/41600) (93/320) (3016/25) b010_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14063/41600) (93/320) (3016/25) b010_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334377335811780023/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14063/41600) (93/320) (3016/25) b010_6_w := by decide +kernel
  have ed : ((221648224312574791/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14063/41600) (93/320) (3016/25) b010_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  LocalHeight.absolute pe context job10 s10_8 b010_6 (14063/41600) (1000273763414840269/1000000000000000000) ⟨(334377335811780023/1000000000000000000),(221648224312574791/200000000000000000),(44817577120019409/250000000000000000),(1455666926476786239/500000000000000000),(12697856250302461/1000000000000000000)⟩ ⟨(14063/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  LocalHeight.absolute pe context job10 s10_9 b010_6 (14063/41600) (1000273763414840269/1000000000000000000) ⟨(334377335811780023/1000000000000000000),(221648224312574791/200000000000000000),(96717812523548389/500000000000000000),(1455666926476786239/500000000000000000),(1370119670881473/100000000000000000)⟩ ⟨(14063/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b010_6_check rfl (b010_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0243910667, Lean charge ≤ 0.0243910667. -/
def b010_7 : PairBlock :=
  ⟨.square (13983/41600) (4159243826563293/12500000000000000) (1116683212446876313/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(93/320), (469/1600), (500000000000000297/500000000000000000), (21/50), (94447/500000), (331492714756169829/250000000000000000), (502428414610057/1000000000000000000), 4, 7884559261, (40839270595323263/250000000000000000), 20, [((146111/500000), (5480011037408161/1000000000000000000)), ((36927/125000), (408768903362113/25000000000000000)), ((29861/100000), (5420919564184751/200000000000000000))]⟩,
   (93/320), 700, (24391066741083263/1000000000000000000)⟩

theorem b010_7_check : b010_7.check r 234 = true := by decide +kernel

def b010_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (363659103580030696971/2500000000000000000000), (21/50), (250000000000000148300009436203/250000000000000000000000000000), (83248989011580459300217796739/62500000000000000000000000000), (336996139846899927401087/250000000000000000000000000000)⟩
theorem b010_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((4159243826563293/12500000000000000):ℚ):ℝ)*ℓ + (((1116683212446876313/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13983/41600):ℚ)*ℓ)) (Real.exp (((93/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13983/41600) (93/320) (3016/25) b010_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13983/41600) (93/320) (3016/25) b010_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((4159243826563293/12500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13983/41600) (93/320) (3016/25) b010_7_w := by decide +kernel
  have ed : ((1116683212446876313/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13983/41600) (93/320) (3016/25) b010_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  LocalHeight.absolute pe context job10 s10_10 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(40929357361389607/500000000000000000),(146234440382251563/50000000000000000),(9142813560603/1562500000000000)⟩ ⟨(13983/41600),0,(330080286687578213/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  LocalHeight.absolute pe context job10 s10_11 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(8832690578937929/100000000000000000),(146234440382251563/50000000000000000),(6313758018817409/1000000000000000000)⟩ ⟨(13983/41600),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  LocalHeight.absolute pe context job10 s10_12 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(95306190828267241/1000000000000000000),(146234440382251563/50000000000000000),(3406324614267591/500000000000000000)⟩ ⟨(13983/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  LocalHeight.absolute pe context job10 s10_13 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(10283695470838391/100000000000000000),(146234440382251563/50000000000000000),(7350961087316771/1000000000000000000)⟩ ⟨(13983/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  LocalHeight.absolute pe context job10 s10_14 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(22192554674124259/200000000000000000),(146234440382251563/50000000000000000),(12690893564497/1600000000000000)⟩ ⟨(13983/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  LocalHeight.absolute pe context job10 s10_15 b010_7 (13983/41600) (1000273763414840269/1000000000000000000) ⟨(4159243826563293/12500000000000000),(1116683212446876313/1000000000000000000),(119730665975234789/1000000000000000000),(146234440382251563/50000000000000000),(8558552409863601/1000000000000000000)⟩ ⟨(13983/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_7_check rfl (b010_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0251685258, Lean charge ≤ 0.0251685258. -/
def b010_8 : PairBlock :=
  ⟨.square (14011/41600) (83424717225417209/250000000000000000) (281600027975221771/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(469/1600), (473/1600), (1000000000000000439/1000000000000000000), (21/50), (93197/500000), (331333303515481731/250000000000000000), (555565494839423/1000000000000000000), 4, 5831686995, (81678543372824931/500000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (196629107737811/7812500000000000)⟩

theorem b010_8_check : b010_8.check r 234 = true := by decide +kernel

def b010_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1388987079036570953027/10000000000000000000000), (21/50), (250000000000000109687708309139/250000000000000000000000000000), (166498032017316797213649440553/125000000000000000000000000000), (655994227734262116853149/500000000000000000000000000000)⟩
theorem b010_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83424717225417209/250000000000000000):ℚ):ℝ)*ℓ + (((281600027975221771/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14011/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (14011/41600) (469/1600) (3016/25) b010_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (14011/41600) (469/1600) (3016/25) b010_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83424717225417209/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (14011/41600) (469/1600) (3016/25) b010_8_w := by decide +kernel
  have ed : ((281600027975221771/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (14011/41600) (469/1600) (3016/25) b010_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  LocalHeight.absolute pe context job10 s10_16 b010_8 (14011/41600) (1000273763414840269/1000000000000000000) ⟨(83424717225417209/250000000000000000),(281600027975221771/250000000000000000),(44817577120019409/250000000000000000),(364478308486653807/125000000000000000),(6368485636976871/500000000000000000)⟩ ⟨(14011/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  LocalHeight.absolute pe context job10 s10_17 b010_8 (14011/41600) (1000273763414840269/1000000000000000000) ⟨(83424717225417209/250000000000000000),(281600027975221771/250000000000000000),(96717812523548389/500000000000000000),(364478308486653807/125000000000000000),(549736098626273/40000000000000000)⟩ ⟨(14011/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b010_8_check rfl (b010_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0220997473, Lean charge ≤ 0.0220997473. -/
def b010_9 : PairBlock :=
  ⟨.square (13931/41600) (332037422472176791/1000000000000000000) (283718391701238459/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(469/1600), (473/1600), (1000000000000000439/1000000000000000000), (21/50), (93197/500000), (331333303515481731/250000000000000000), (555565494839423/1000000000000000000), 4, 5831686995, (81678543372824931/500000000000000000), 20, [((294097/1000000), (3310505695343169/1000000000000000000)), ((296041/1000000), (9898819044920197/1000000000000000000)), ((59597/200000), (16444010467514499/1000000000000000000))]⟩,
   (469/1600), 700, (11049873660586321/500000000000000000)⟩

theorem b010_9_check : b010_9.check r 234 = true := by decide +kernel

def b010_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1331725452385323582309/10000000000000000000000), (21/50), (250000000000000109687708309139/250000000000000000000000000000), (166497873787277064475260382107/125000000000000000000000000000), (708737574311841579872631/500000000000000000000000000000)⟩
theorem b010_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332037422472176791/1000000000000000000):ℚ):ℝ)*ℓ + (((283718391701238459/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13931/41600):ℚ)*ℓ)) (Real.exp (((469/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13931/41600) (469/1600) (3016/25) b010_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13931/41600) (469/1600) (3016/25) b010_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332037422472176791/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13931/41600) (469/1600) (3016/25) b010_9_w := by decide +kernel
  have ed : ((283718391701238459/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13931/41600) (469/1600) (3016/25) b010_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  LocalHeight.absolute pe context job10 s10_18 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(40929357361389607/500000000000000000),(2929423208407057569/1000000000000000000),(1467577863630077/250000000000000000)⟩ ⟨(13931/41600),0,(330080286687578213/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  LocalHeight.absolute pe context job10 s10_19 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(8832690578937929/100000000000000000),(2929423208407057569/1000000000000000000),(1583540764577391/250000000000000000)⟩ ⟨(13931/41600),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  LocalHeight.absolute pe context job10 s10_20 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(95306190828267241/1000000000000000000),(2929423208407057569/1000000000000000000),(1708666650828159/250000000000000000)⟩ ⟨(13931/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  LocalHeight.absolute pe context job10 s10_21 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(10283695470838391/100000000000000000),(2929423208407057569/1000000000000000000),(7374718198508703/1000000000000000000)⟩ ⟨(13931/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  LocalHeight.absolute pe context job10 s10_22 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(22192554674124259/200000000000000000),(2929423208407057569/1000000000000000000),(3978721396670273/500000000000000000)⟩ ⟨(13931/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  LocalHeight.absolute pe context job10 s10_23 b010_9 (13931/41600) (1000273763414840269/1000000000000000000) ⟨(332037422472176791/1000000000000000000),(283718391701238459/250000000000000000),(119730665975234789/1000000000000000000),(2929423208407057569/1000000000000000000),(2146553064973113/250000000000000000)⟩ ⟨(13931/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_9_check rfl (b010_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0229345259, Lean charge ≤ 0.0229345259. -/
def b010_10 : PairBlock :=
  ⟨.square (13959/41600) (3329699381158193/10000000000000000) (572235888433446129/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(473/1600), (477/1600), (40000000000000013/40000000000000000), (21/50), (91947/500000), (331157032862309013/250000000000000000), (614322379230329/1000000000000000000), 4, 4313313158, (40839273161587243/250000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (11467262942058647/500000000000000000)⟩

theorem b010_10_check : b010_10.check r 234 = true := by decide +kernel

def b010_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158359767499178990079/1250000000000000000000), (21/50), (1000000000000000324514972044867/1000000000000000000000000000000), (4162448264122779918432399579/3125000000000000000000000000), (17245292406693855866807/12500000000000000000000000000)⟩
theorem b010_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((3329699381158193/10000000000000000):ℚ):ℝ)*ℓ + (((572235888433446129/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13959/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13959/41600) (473/1600) (3016/25) b010_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13959/41600) (473/1600) (3016/25) b010_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((3329699381158193/10000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13959/41600) (473/1600) (3016/25) b010_10_w := by decide +kernel
  have ed : ((572235888433446129/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13959/41600) (473/1600) (3016/25) b010_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  LocalHeight.absolute pe context job10 s10_24 b010_10 (13959/41600) (1000273763414840269/1000000000000000000) ⟨(3329699381158193/10000000000000000),(572235888433446129/500000000000000000),(44817577120019409/250000000000000000),(2920769528852669039/1000000000000000000),(12780086991609637/1000000000000000000)⟩ ⟨(13959/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  LocalHeight.absolute pe context job10 s10_25 b010_10 (13959/41600) (1000273763414840269/1000000000000000000) ⟨(3329699381158193/10000000000000000),(572235888433446129/500000000000000000),(96717812523548389/500000000000000000),(2920769528852669039/1000000000000000000),(2757985007487181/200000000000000000)⟩ ⟨(13959/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  LocalHeight.absolute pe context job10 s10_26 b010_10 (13959/41600) (1000273763414840269/1000000000000000000) ⟨(3329699381158193/10000000000000000),(572235888433446129/500000000000000000),(208720235685427043/1000000000000000000),(2920769528852669039/1000000000000000000),(14879556975077441/1000000000000000000)⟩ ⟨(13959/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b010_10_check rfl (b010_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0199407441, Lean charge ≤ 0.0199407441. -/
def b010_11 : PairBlock :=
  ⟨.square (13879/41600) (82821247052043281/250000000000000000) (115297682740288103/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(473/1600), (477/1600), (40000000000000013/40000000000000000), (21/50), (91947/500000), (331157032862309013/250000000000000000), (614322379230329/1000000000000000000), 4, 4313313158, (40839273161587243/250000000000000000), 20, [((73993/250000), (586548004459307/500000000000000000)), ((148333/500000), (1757583809171633/500000000000000000)), ((3717/12500), (5851766742800249/1000000000000000000))]⟩,
   (473/1600), 700, (4985186025837377/250000000000000000)⟩

theorem b010_11_check : b010_11.check r 234 = true := by decide +kernel

def b010_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302350647106061965137/2500000000000000000000), (21/50), (1000000000000000324514972044867/1000000000000000000000000000000), (16649776417787988772133123649/12500000000000000000000000000), (74527404003742622292117/50000000000000000000000000000)⟩
theorem b010_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82821247052043281/250000000000000000):ℚ):ℝ)*ℓ + (((115297682740288103/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13879/41600):ℚ)*ℓ)) (Real.exp (((473/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13879/41600) (473/1600) (3016/25) b010_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13879/41600) (473/1600) (3016/25) b010_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82821247052043281/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13879/41600) (473/1600) (3016/25) b010_11_w := by decide +kernel
  have ed : ((115297682740288103/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13879/41600) (473/1600) (3016/25) b010_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  LocalHeight.absolute pe context job10 s10_27 b010_11 (13879/41600) (1000273763414840269/1000000000000000000) ⟨(82821247052043281/250000000000000000),(115297682740288103/100000000000000000),(8832690578937929/100000000000000000),(1467306338532748859/500000000000000000),(6356571713969323/1000000000000000000)⟩ ⟨(13879/41600),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  LocalHeight.absolute pe context job10 s10_28 b010_11 (13879/41600) (1000273763414840269/1000000000000000000) ⟨(82821247052043281/250000000000000000),(115297682740288103/100000000000000000),(95306190828267241/1000000000000000000),(1467306338532748859/500000000000000000),(1714711478260489/250000000000000000)⟩ ⟨(13879/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  LocalHeight.absolute pe context job10 s10_29 b010_11 (13879/41600) (1000273763414840269/1000000000000000000) ⟨(82821247052043281/250000000000000000),(115297682740288103/100000000000000000),(10283695470838391/100000000000000000),(1467306338532748859/500000000000000000),(7400808073236721/1000000000000000000)⟩ ⟨(13879/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_11 (13879/41600) (1000273763414840269/1000000000000000000) ⟨(82821247052043281/250000000000000000),(115297682740288103/100000000000000000),(22192554674124259/200000000000000000),(1467306338532748859/500000000000000000),(3992797099635819/500000000000000000)⟩ ⟨(13879/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  LocalHeight.absolute pe context job10 s10_31 b010_11 (13879/41600) (1000273763414840269/1000000000000000000) ⟨(82821247052043281/250000000000000000),(115297682740288103/100000000000000000),(119730665975234789/1000000000000000000),(1467306338532748859/500000000000000000),(269268377876739/31250000000000000)⟩ ⟨(13879/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_11_check rfl (b010_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0208309979, Lean charge ≤ 0.0208309979. -/
def b010_12 : PairBlock :=
  ⟨.square (13907/41600) (10380975269972469/31250000000000000) (1162458080329839151/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(477/1600), (481/1600), (1000000000000000241/1000000000000000000), (21/50), (90697/500000), (330962119736761419/250000000000000000), (679293421079527/1000000000000000000), 4, 3190272457, (163357100624214127/1000000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (10415498974613807/500000000000000000)⟩

theorem b010_12_check : b010_12.check r 234 = true := by decide +kernel

def b010_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (229069121137612214523/2000000000000000000000), (21/50), (1000000000000000240022261164579/1000000000000000000000000000000), (332995647764969353766546617353/250000000000000000000000000000), (1450745010215411151127549/1000000000000000000000000000000)⟩
theorem b010_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((10380975269972469/31250000000000000):ℚ):ℝ)*ℓ + (((1162458080329839151/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13907/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13907/41600) (477/1600) (3016/25) b010_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13907/41600) (477/1600) (3016/25) b010_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((10380975269972469/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13907/41600) (477/1600) (3016/25) b010_12_w := by decide +kernel
  have ed : ((1162458080329839151/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13907/41600) (477/1600) (3016/25) b010_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  LocalHeight.absolute pe context job10 s10_32 b010_12 (13907/41600) (1000273763414840269/1000000000000000000) ⟨(10380975269972469/31250000000000000),(1162458080329839151/1000000000000000000),(44817577120019409/250000000000000000),(731540429507109583/250000000000000000),(6413605853345571/500000000000000000)⟩ ⟨(13907/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_12 (13907/41600) (1000273763414840269/1000000000000000000) ⟨(10380975269972469/31250000000000000),(1162458080329839151/1000000000000000000),(96717812523548389/500000000000000000),(731540429507109583/250000000000000000),(13840773383680427/1000000000000000000)⟩ ⟨(13907/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_12 (13907/41600) (1000273763414840269/1000000000000000000) ⟨(10380975269972469/31250000000000000),(1162458080329839151/1000000000000000000),(208720235685427043/1000000000000000000),(731540429507109583/250000000000000000),(14934423180874779/1000000000000000000)⟩ ⟨(13907/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b010_12_check rfl (b010_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0179098829, Lean charge ≤ 0.0179098829. -/
def b010_13 : PairBlock :=
  ⟨.square (13827/41600) (330482865961881821/1000000000000000000) (117099496058681819/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(477/1600), (481/1600), (1000000000000000241/1000000000000000000), (21/50), (90697/500000), (330962119736761419/250000000000000000), (679293421079527/1000000000000000000), 4, 3190272457, (163357100624214127/1000000000000000000), 20, [((477/3200), (-346573590279972143/500000000000000000))]⟩,
   (477/1600), 700, (4477470722061843/250000000000000000)⟩

theorem b010_13_check : b010_13.check r 234 = true := by decide +kernel

def b010_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (271913631197012652311/2500000000000000000000), (21/50), (1000000000000000240022261164579/1000000000000000000000000000000), (166497648917956862893208831583/125000000000000000000000000000), (783694014379035597056139/500000000000000000000000000000)⟩
theorem b010_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((330482865961881821/1000000000000000000):ℚ):ℝ)*ℓ + (((117099496058681819/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13827/41600):ℚ)*ℓ)) (Real.exp (((477/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13827/41600) (477/1600) (3016/25) b010_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13827/41600) (477/1600) (3016/25) b010_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((330482865961881821/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13827/41600) (477/1600) (3016/25) b010_13_w := by decide +kernel
  have ed : ((117099496058681819/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13827/41600) (477/1600) (3016/25) b010_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  LocalHeight.absolute pe context job10 s10_35 b010_13 (13827/41600) (1000273763414840269/1000000000000000000) ⟨(330482865961881821/1000000000000000000),(117099496058681819/100000000000000000),(8832690578937929/100000000000000000),(2940256106092324227/1000000000000000000),(199405923671377/31250000000000000)⟩ ⟨(13827/41600),0,(342873274864600709/500000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  LocalHeight.absolute pe context job10 s10_36 b010_13 (13827/41600) (1000273763414840269/1000000000000000000) ⟨(330482865961881821/1000000000000000000),(117099496058681819/100000000000000000),(95306190828267241/1000000000000000000),(2940256106092324227/1000000000000000000),(6885193169665889/1000000000000000000)⟩ ⟨(13827/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_13 (13827/41600) (1000273763414840269/1000000000000000000) ⟨(330482865961881821/1000000000000000000),(117099496058681819/100000000000000000),(10283695470838391/100000000000000000),(2940256106092324227/1000000000000000000),(1857309299621597/250000000000000000)⟩ ⟨(13827/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_13 (13827/41600) (1000273763414840269/1000000000000000000) ⟨(330482865961881821/1000000000000000000),(117099496058681819/100000000000000000),(22192554674124259/200000000000000000),(2940256106092324227/1000000000000000000),(801626969516851/100000000000000000)⟩ ⟨(13827/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  LocalHeight.absolute pe context job10 s10_39 b010_13 (13827/41600) (1000273763414840269/1000000000000000000) ⟨(330482865961881821/1000000000000000000),(117099496058681819/100000000000000000),(119730665975234789/1000000000000000000),(2940256106092324227/1000000000000000000),(4324843729499531/500000000000000000)⟩ ⟨(13827/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_13_check rfl (b010_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0188536112, Lean charge ≤ 0.0188536112. -/
def b010_14 : PairBlock :=
  ⟨.square (2771/8320) (16568166458664973/50000000000000000) (1180360942312261653/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(481/1600), (97/320), (500000000000000089/500000000000000000), (21/50), (89447/500000), (82686648125410893/62500000000000000), (187783958196369/250000000000000000), 3, 2359633529, (163324438355250299/1000000000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (18853611150601783/1000000000000000000)⟩

theorem b010_14_check : b010_14.check r 234 = true := by decide +kernel

def b010_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (102437649169835563023/1000000000000000000000), (21/50), (1000000000000000177528591335969/1000000000000000000000000000000), (66599084680168782766969594293/50000000000000000000000000000), (305106610405744343468569/200000000000000000000000000000)⟩
theorem b010_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16568166458664973/50000000000000000):ℚ):ℝ)*ℓ + (((1180360942312261653/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2771/8320):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2771/8320) (481/1600) (3016/25) b010_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2771/8320) (481/1600) (3016/25) b010_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16568166458664973/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2771/8320) (481/1600) (3016/25) b010_14_w := by decide +kernel
  have ed : ((1180360942312261653/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2771/8320) (481/1600) (3016/25) b010_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  LocalHeight.absolute pe context job10 s10_40 b010_14 (2771/8320) (1000273763414840269/1000000000000000000) ⟨(16568166458664973/50000000000000000),(1180360942312261653/1000000000000000000),(44817577120019409/250000000000000000),(36650027634656399/12500000000000000),(3219589945878283/250000000000000000)⟩ ⟨(2771/8320),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_14 (2771/8320) (1000273763414840269/1000000000000000000) ⟨(16568166458664973/50000000000000000),(1180360942312261653/1000000000000000000),(96717812523548389/500000000000000000),(36650027634656399/12500000000000000),(3473990750930873/250000000000000000)⟩ ⟨(2771/8320),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_14 (2771/8320) (1000273763414840269/1000000000000000000) ⟨(16568166458664973/50000000000000000),(1180360942312261653/1000000000000000000),(208720235685427043/1000000000000000000),(36650027634656399/12500000000000000),(234280838950537/15625000000000000)⟩ ⟨(2771/8320),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  LocalHeight.absolute pe context job10 s10_43 b010_14 (2771/8320) (1000273763414840269/1000000000000000000) ⟨(16568166458664973/50000000000000000),(1180360942312261653/1000000000000000000),(45042516624301677/200000000000000000),(36650027634656399/12500000000000000),(16178745369512547/1000000000000000000)⟩ ⟨(2771/8320),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b010_14_check rfl (b010_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0160028355, Lean charge ≤ 0.0160028355. -/
def b010_15 : PairBlock :=
  ⟨.square (551/1664) (164815850967808433/500000000000000000) (37154059027719767/31250000000000000) (1000273763414840269/1000000000000000000),
   ⟨(481/1600), (97/320), (500000000000000089/500000000000000000), (21/50), (89447/500000), (82686648125410893/62500000000000000), (187783958196369/250000000000000000), 3, 2359633529, (163324438355250299/1000000000000000000), 20, [((481/3200), (-346573590279972143/500000000000000000))]⟩,
   (481/1600), 700, (8001417768157787/500000000000000000)⟩

theorem b010_15_check : b010_15.check r 234 = true := by decide +kernel

def b010_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (120808532367340013127/1250000000000000000000), (21/50), (1000000000000000177528591335969/1000000000000000000000000000000), (332995055432430121795422836811/250000000000000000000000000000), (1648189189959401525721063/1000000000000000000000000000000)⟩
theorem b010_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164815850967808433/500000000000000000):ℚ):ℝ)*ℓ + (((37154059027719767/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((551/1664):ℚ)*ℓ)) (Real.exp (((481/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (551/1664) (481/1600) (3016/25) b010_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (551/1664) (481/1600) (3016/25) b010_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164815850967808433/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (551/1664) (481/1600) (3016/25) b010_15_w := by decide +kernel
  have ed : ((37154059027719767/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (551/1664) (481/1600) (3016/25) b010_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  LocalHeight.absolute pe context job10 s10_44 b010_15 (551/1664) (1000273763414840269/1000000000000000000) ⟨(164815850967808433/500000000000000000),(37154059027719767/31250000000000000),(95306190828267241/1000000000000000000),(736588221629575393/250000000000000000),(1728429417444839/250000000000000000)⟩ ⟨(551/1664),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_15 (551/1664) (1000273763414840269/1000000000000000000) ⟨(164815850967808433/500000000000000000),(37154059027719767/31250000000000000),(10283695470838391/100000000000000000),(736588221629575393/250000000000000000),(186500390135931/25000000000000000)⟩ ⟨(551/1664),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_15 (551/1664) (1000273763414840269/1000000000000000000) ⟨(164815850967808433/500000000000000000),(37154059027719767/31250000000000000),(22192554674124259/200000000000000000),(736588221629575393/250000000000000000),(8049480104839633/1000000000000000000)⟩ ⟨(551/1664),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  LocalHeight.absolute pe context job10 s10_47 b010_15 (551/1664) (1000273763414840269/1000000000000000000) ⟨(164815850967808433/500000000000000000),(37154059027719767/31250000000000000),(119730665975234789/1000000000000000000),(736588221629575393/250000000000000000),(4342761019895441/500000000000000000)⟩ ⟨(551/1664),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b010_15_check rfl (b010_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0146934718, Lean charge ≤ 0.0146934718. -/
def b010_16 : PairBlock :=
  ⟨.square (7952484766666666666666680433/24062272000000000000000041600) (164647811694635327/500000000000000000) (1204022022016415599/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(97/320), (304392605431/1000000000000), (250000000000000033/250000000000000000), (21/50), (17701/100000), (330569236430034603/250000000000000000), (810254523321799/1000000000000000000), 3, 1879903720, (16332444892487689/100000000000000000), 20, [((97/640), (-346573590279972143/500000000000000000))]⟩,
   (97/320), 700, (918341986379093/62500000000000000)⟩

theorem b010_16_check : b010_16.check r 234 = true := by decide +kernel

def b010_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (864493097110938685233/10000000000000000000000), (21/50), (200000000000000026261231428133/200000000000000000000000000000), (332994927788919114772001490801/250000000000000000000000000000), (1690737026961742666169733/1000000000000000000000000000000)⟩
theorem b010_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164647811694635327/500000000000000000):ℚ):ℝ)*ℓ + (((1204022022016415599/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7952484766666666666666680433/24062272000000000000000041600):ℚ)*ℓ)) (Real.exp (((97/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3016/25) b010_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3016/25) b010_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164647811694635327/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3016/25) b010_16_w := by decide +kernel
  have ed : ((1204022022016415599/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7952484766666666666666680433/24062272000000000000000041600) (97/320) (3016/25) b010_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  LocalHeight.absolute pe context job10 s10_48 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000273763414840269/1000000000000000000) ⟨(164647811694635327/500000000000000000),(1204022022016415599/1000000000000000000),(94898728988677967/1000000000000000000),(1474097409062881873/500000000000000000),(6892723965418493/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(142159967773957073/200000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000273763414840269/1000000000000000000) ⟨(164647811694635327/500000000000000000),(1204022022016415599/1000000000000000000),(20479459330143297/200000000000000000),(1474097409062881873/500000000000000000),(3718681525769783/500000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(184587112859900927/250000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000273763414840269/1000000000000000000) ⟨(164647811694635327/500000000000000000),(1204022022016415599/1000000000000000000),(55244187530824499/500000000000000000),(1474097409062881873/500000000000000000),(8025037624881517/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(153392954227478623/200000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  LocalHeight.absolute pe context job10 s10_51 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000273763414840269/1000000000000000000) ⟨(164647811694635327/500000000000000000),(1204022022016415599/1000000000000000000),(465698368597927/3906250000000000),(1474097409062881873/500000000000000000),(1082393525004683/125000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(796690179303438183/1000000000000000000),(1000000),(5)⟩
    b010_16_check rfl (b010_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  LocalHeight.absolute pe context job10 s10_52 b010_16 (7952484766666666666666680433/24062272000000000000000041600) (1000273763414840269/1000000000000000000) ⟨(164647811694635327/500000000000000000),(1204022022016415599/1000000000000000000),(119730665975234789/1000000000000000000),(1474097409062881873/500000000000000000),(8696327543664757/1000000000000000000)⟩ ⟨(7952484766666666666666680433/24062272000000000000000041600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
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
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.016110583, Lean charge ≤ 0.016110583. -/
def b011_17 : PairBlock :=
  ⟨.square (13777/41600) (82508070896754947/250000000000000000) (1207148483525207529/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (1000000000000000113/1000000000000000000), (21/50), (35027/200000), (66075774046228287/50000000000000000), (174741984590571/200000000000000000), 3, 1499333330, (163324462120937703/1000000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (16110583027344571/1000000000000000000)⟩

theorem b011_17_check : b011_17.check r 234 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (843373133618956014681/10000000000000000000000), (21/50), (1000000000000000112686289038151/1000000000000000000000000000000), (332995064982692528503767313569/250000000000000000000000000000), (1645005769157165410895477/1000000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82508070896754947/250000000000000000):ℚ):ℝ)*ℓ + (((1207148483525207529/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13777/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82508070896754947/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_17_w := by decide +kernel
  have ed : ((1207148483525207529/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13777/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  LocalHeight.absolute pe context job11 s11_0 b011_17 (13777/41600) (1000273763414840269/1000000000000000000) ⟨(82508070896754947/250000000000000000),(1207148483525207529/1000000000000000000),(44817577120019409/250000000000000000),(735395851559003711/250000000000000000),(6481249820321391/500000000000000000)⟩ ⟨(13777/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  LocalHeight.absolute pe context job11 s11_1 b011_17 (13777/41600) (1000273763414840269/1000000000000000000) ⟨(82508070896754947/250000000000000000),(1207148483525207529/1000000000000000000),(96717812523548389/500000000000000000),(735395851559003711/250000000000000000),(13986751299862649/1000000000000000000)⟩ ⟨(13777/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  LocalHeight.absolute pe context job11 s11_2 b011_17 (13777/41600) (1000273763414840269/1000000000000000000) ⟨(82508070896754947/250000000000000000),(1207148483525207529/1000000000000000000),(208720235685427043/1000000000000000000),(735395851559003711/250000000000000000),(15091935764521161/1000000000000000000)⟩ ⟨(13777/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  LocalHeight.absolute pe context job11 s11_3 b011_17 (13777/41600) (1000273763414840269/1000000000000000000) ⟨(82508070896754947/250000000000000000),(1207148483525207529/1000000000000000000),(45042516624301677/200000000000000000),(735395851559003711/250000000000000000),(4071112015888021/250000000000000000)⟩ ⟨(13777/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0133589019, Lean charge ≤ 0.0133589019. -/
def b011_18 : PairBlock :=
  ⟨.square (13697/41600) (65653163167021827/200000000000000000) (1215765978759663063/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(30439260543/100000000000), (491/1600), (1000000000000000113/1000000000000000000), (21/50), (35027/200000), (66075774046228287/50000000000000000), (174741984590571/200000000000000000), 3, 1499333330, (163324462120937703/1000000000000000000), 20, [((30439260543/200000000000), (-346573590279972143/500000000000000000))]⟩,
   (281706833333333333333333819/925472000000000000000001600), 700, (13358901934058417/1000000000000000000)⟩

theorem b011_18_check : b011_18.check r 234 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (39256804526058883531/500000000000000000000), (21/50), (1000000000000000112686289038151/1000000000000000000000000000000), (332994668196688612988757308133/250000000000000000000000000000), (1777267770462337080897289/1000000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((65653163167021827/200000000000000000):ℚ):ℝ)*ℓ + (((1215765978759663063/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13697/41600):ℚ)*ℓ)) (Real.exp (((281706833333333333333333819/925472000000000000000001600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((65653163167021827/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_18_w := by decide +kernel
  have ed : ((1215765978759663063/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13697/41600) (281706833333333333333333819/925472000000000000000001600) (3016/25) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  LocalHeight.absolute pe context job11 s11_4 b011_18 (13697/41600) (1000273763414840269/1000000000000000000) ⟨(65653163167021827/200000000000000000),(1215765978759663063/1000000000000000000),(95306190828267241/1000000000000000000),(118253169631448741/40000000000000000),(6960526724421719/1000000000000000000)⟩ ⟨(13697/41600),0,(89040520865495387/125000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  LocalHeight.absolute pe context job11 s11_5 b011_18 (13697/41600) (1000273763414840269/1000000000000000000) ⟨(65653163167021827/200000000000000000),(1215765978759663063/1000000000000000000),(10283695470838391/100000000000000000),(118253169631448741/40000000000000000),(751052334885207/100000000000000000)⟩ ⟨(13697/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  LocalHeight.absolute pe context job11 s11_6 b011_18 (13697/41600) (1000273763414840269/1000000000000000000) ⟨(65653163167021827/200000000000000000),(1215765978759663063/1000000000000000000),(22192554674124259/200000000000000000),(118253169631448741/40000000000000000),(1012997349319467/125000000000000000)⟩ ⟨(13697/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  LocalHeight.absolute pe context job11 s11_7 b011_18 (13697/41600) (1000273763414840269/1000000000000000000) ⟨(65653163167021827/200000000000000000),(1215765978759663063/1000000000000000000),(119730665975234789/1000000000000000000),(118253169631448741/40000000000000000),(8744327026510999/1000000000000000000)⟩ ⟨(13697/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0144357726, Lean charge ≤ 0.0144357726. -/
def b011_19 : PairBlock :=
  ⟨.square (549/1664) (41135339225725799/125000000000000000) (122476526300708529/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(491/1600), (99/320), (250000000000000021/250000000000000000), (21/50), (43161/250000), (165051353507434707/125000000000000000), (482882164188431/500000000000000000), 3, 1110162413, (81662242485800061/500000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (902235784784961/62500000000000000)⟩

theorem b011_19_check : b011_19.check r 234 = true := by decide +kernel

def b011_19_w : Q5.RestrictedCheck.SlabWit := ⟨26, (144867201123457513077/2000000000000000000000), (21/50), (1000000000000000083523804402483/1000000000000000000000000000000), (66598962115056488983369610667/50000000000000000000000000000), (345961647837005543463111/200000000000000000000000000000)⟩
theorem b011_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41135339225725799/125000000000000000):ℚ):ℝ)*ℓ + (((122476526300708529/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((549/1664):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (549/1664) (491/1600) (3016/25) b011_19_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (549/1664) (491/1600) (3016/25) b011_19_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41135339225725799/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (549/1664) (491/1600) (3016/25) b011_19_w := by decide +kernel
  have ed : ((122476526300708529/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (549/1664) (491/1600) (3016/25) b011_19_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_19 (549/1664) (1000273763414840269/1000000000000000000) ⟨(41135339225725799/125000000000000000),(122476526300708529/100000000000000000),(44817577120019409/250000000000000000),(2948563710641366427/1000000000000000000),(3255995157745069/250000000000000000)⟩ ⟨(549/1664),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_19 (549/1664) (1000273763414840269/1000000000000000000) ⟨(41135339225725799/125000000000000000),(122476526300708529/100000000000000000),(96717812523548389/500000000000000000),(2948563710641366427/1000000000000000000),(1756636288040779/125000000000000000)⟩ ⟨(549/1664),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_19 (549/1664) (1000273763414840269/1000000000000000000) ⟨(41135339225725799/125000000000000000),(122476526300708529/100000000000000000),(208720235685427043/1000000000000000000),(2948563710641366427/1000000000000000000),(3790879161624711/250000000000000000)⟩ ⟨(549/1664),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_19 (549/1664) (1000273763414840269/1000000000000000000) ⟨(41135339225725799/125000000000000000),(122476526300708529/100000000000000000),(45042516624301677/200000000000000000),(2948563710641366427/1000000000000000000),(16361685017982351/1000000000000000000)⟩ ⟨(549/1664),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_19 (549/1664) (1000273763414840269/1000000000000000000) ⟨(41135339225725799/125000000000000000),(122476526300708529/100000000000000000),(243008098518564821/1000000000000000000),(2948563710641366427/1000000000000000000),(4413632122227389/250000000000000000)⟩ ⟨(549/1664),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_19_check rfl (b011_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0117537676, Lean charge ≤ 0.0117537676. -/
def b011_20 : PairBlock :=
  ⟨.square (2729/8320) (327293332669452477/1000000000000000000) (1233415427231691159/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(491/1600), (99/320), (250000000000000021/250000000000000000), (21/50), (43161/250000), (165051353507434707/125000000000000000), (482882164188431/500000000000000000), 3, 1110162413, (81662242485800061/500000000000000000), 20, [((491/3200), (-346573590279972143/500000000000000000))]⟩,
   (491/1600), 700, (5876883790982433/500000000000000000)⟩

theorem b011_20_check : b011_20.check r 234 = true := by decide +kernel

def b011_20_w : Q5.RestrictedCheck.SlabWit := ⟨26, (83234709158045277203/1250000000000000000000), (21/50), (1000000000000000083523804402483/1000000000000000000000000000000), (332994393334375674100105671357/250000000000000000000000000000), (1868888541441966631442881/1000000000000000000000000000000)⟩
theorem b011_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327293332669452477/1000000000000000000):ℚ):ℝ)*ℓ + (((1233415427231691159/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2729/8320):ℚ)*ℓ)) (Real.exp (((491/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2729/8320) (491/1600) (3016/25) b011_20_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2729/8320) (491/1600) (3016/25) b011_20_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327293332669452477/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2729/8320) (491/1600) (3016/25) b011_20_w := by decide +kernel
  have ed : ((1233415427231691159/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2729/8320) (491/1600) (3016/25) b011_20_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_20 (2729/8320) (1000273763414840269/1000000000000000000) ⟨(327293332669452477/1000000000000000000),(1233415427231691159/1000000000000000000),(10283695470838391/100000000000000000),(148178932986469349/50000000000000000),(1886834327639461/250000000000000000)⟩ ⟨(2729/8320),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_20 (2729/8320) (1000273763414840269/1000000000000000000) ⟨(327293332669452477/1000000000000000000),(1233415427231691159/1000000000000000000),(22192554674124259/200000000000000000),(148178932986469349/50000000000000000),(4071850833768361/500000000000000000)⟩ ⟨(2729/8320),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_20 (2729/8320) (1000273763414840269/1000000000000000000) ⟨(327293332669452477/1000000000000000000),(1233415427231691159/1000000000000000000),(119730665975234789/1000000000000000000),(148178932986469349/50000000000000000),(4393594331411863/500000000000000000)⟩ ⟨(2729/8320),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_20_check rfl (b011_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0128727584, Lean charge ≤ 0.0128727584. -/
def b011_21 : PairBlock :=
  ⟨.square (13673/41600) (328087692064933957/1000000000000000000) (1242390602032043163/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(99/320), (499/1600), (500000000000000031/500000000000000000), (21/50), (5317/31250), (32979628786077291/25000000000000000), (106790404640903/100000000000000000), 3, 821113710, (8166225798089927/50000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (6436379215824681/500000000000000000)⟩

theorem b011_21_check : b011_21.check r 234 = true := by decide +kernel

def b011_21_w : Q5.RestrictedCheck.SlabWit := ⟨26, (302620318594546548911/5000000000000000000000), (21/50), (1000000000000000061777033791157/1000000000000000000000000000000), (66598908610559140285320461919/50000000000000000000000000000), (363796480286571559846027/200000000000000000000000000000)⟩
theorem b011_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328087692064933957/1000000000000000000):ℚ):ℝ)*ℓ + (((1242390602032043163/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13673/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13673/41600) (99/320) (3016/25) b011_21_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13673/41600) (99/320) (3016/25) b011_21_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328087692064933957/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13673/41600) (99/320) (3016/25) b011_21_w := by decide +kernel
  have ed : ((1242390602032043163/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13673/41600) (99/320) (3016/25) b011_21_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_21 (13673/41600) (1000273763414840269/1000000000000000000) ⟨(328087692064933957/1000000000000000000),(1242390602032043163/1000000000000000000),(44817577120019409/250000000000000000),(184748356464333687/62500000000000000),(6544705103195923/500000000000000000)⟩ ⟨(13673/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_21 (13673/41600) (1000273763414840269/1000000000000000000) ⟨(328087692064933957/1000000000000000000),(1242390602032043163/1000000000000000000),(96717812523548389/500000000000000000),(184748356464333687/62500000000000000),(14123689897329719/1000000000000000000)⟩ ⟨(13673/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_21 (13673/41600) (1000273763414840269/1000000000000000000) ⟨(328087692064933957/1000000000000000000),(1242390602032043163/1000000000000000000),(208720235685427043/1000000000000000000),(184748356464333687/62500000000000000),(3809923693477873/250000000000000000)⟩ ⟨(13673/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_21 (13673/41600) (1000273763414840269/1000000000000000000) ⟨(328087692064933957/1000000000000000000),(1242390602032043163/1000000000000000000),(45042516624301677/200000000000000000),(184748356464333687/62500000000000000),(328877649524003/20000000000000000)⟩ ⟨(13673/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_21 (13673/41600) (1000273763414840269/1000000000000000000) ⟨(328087692064933957/1000000000000000000),(1242390602032043163/1000000000000000000),(243008098518564821/1000000000000000000),(184748356464333687/62500000000000000),(3548644180905467/200000000000000000)⟩ ⟨(13673/41600),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_21_check rfl (b011_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0102555238, Lean charge ≤ 0.0102555238. -/
def b011_22 : PairBlock :=
  ⟨.square (13593/41600) (326275386192057923/1000000000000000000) (125107368087215717/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(99/320), (499/1600), (500000000000000031/500000000000000000), (21/50), (5317/31250), (32979628786077291/25000000000000000), (106790404640903/100000000000000000), 3, 821113710, (8166225798089927/50000000000000000), 20, [((99/640), (-346573590279972143/500000000000000000))]⟩,
   (99/320), 700, (10255523754732539/1000000000000000000)⟩

theorem b011_22_check : b011_22.check r 234 = true := by decide +kernel

def b011_22_w : Q5.RestrictedCheck.SlabWit := ⟨26, (546559327450755420579/10000000000000000000000), (21/50), (1000000000000000061777033791157/1000000000000000000000000000000), (332994104302505708836031182767/250000000000000000000000000000), (1965232498097054656272411/1000000000000000000000000000000)⟩
theorem b011_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((326275386192057923/1000000000000000000):ℚ):ℝ)*ℓ + (((125107368087215717/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13593/41600):ℚ)*ℓ)) (Real.exp (((99/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13593/41600) (99/320) (3016/25) b011_22_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13593/41600) (99/320) (3016/25) b011_22_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((326275386192057923/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13593/41600) (99/320) (3016/25) b011_22_w := by decide +kernel
  have ed : ((125107368087215717/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13593/41600) (99/320) (3016/25) b011_22_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_22 (13593/41600) (1000273763414840269/1000000000000000000) ⟨(326275386192057923/1000000000000000000),(125107368087215717/100000000000000000),(10283695470838391/100000000000000000),(594252879126265459/200000000000000000),(7586467981573109/1000000000000000000)⟩ ⟨(13593/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_22 (13593/41600) (1000273763414840269/1000000000000000000) ⟨(326275386192057923/1000000000000000000),(125107368087215717/100000000000000000),(22192554674124259/200000000000000000),(594252879126265459/200000000000000000),(2046481077035777/250000000000000000)⟩ ⟨(13593/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_22 (13593/41600) (1000273763414840269/1000000000000000000) ⟨(326275386192057923/1000000000000000000),(125107368087215717/100000000000000000),(119730665975234789/1000000000000000000),(594252879126265459/200000000000000000),(4416373794854753/500000000000000000)⟩ ⟨(13593/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_22_check rfl (b011_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0114235443, Lean charge ≤ 0.0114235443. -/
def b011_23 : PairBlock :=
  ⟨.square (13621/41600) (327046249177902721/1000000000000000000) (629970318290395269/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(499/1600), (503/1600), (500000000000000023/500000000000000000), (21/50), (41911/250000), (82364365415949777/62500000000000000), (295211528016741/250000000000000000), 3, 607323502, (163324557861179343/1000000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (11423544339433083/1000000000000000000)⟩

theorem b011_23_check : b011_23.check r 234 = true := by decide +kernel

def b011_23_w : Q5.RestrictedCheck.SlabWit := ⟨26, (486653646743479809981/10000000000000000000000), (21/50), (1000000000000000045692385917233/1000000000000000000000000000000), (13319770469565231256794531159/10000000000000000000000000000), (76510144922914401822947/40000000000000000000000000000)⟩
theorem b011_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327046249177902721/1000000000000000000):ℚ):ℝ)*ℓ + (((629970318290395269/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13621/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13621/41600) (499/1600) (3016/25) b011_23_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13621/41600) (499/1600) (3016/25) b011_23_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327046249177902721/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13621/41600) (499/1600) (3016/25) b011_23_w := by decide +kernel
  have ed : ((629970318290395269/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13621/41600) (499/1600) (3016/25) b011_23_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_23 (13621/41600) (1000273763414840269/1000000000000000000) ⟨(327046249177902721/1000000000000000000),(629970318290395269/500000000000000000),(44817577120019409/250000000000000000),(74095854764932829/25000000000000000),(2631800396429607/200000000000000000)⟩ ⟨(13621/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_23 (13621/41600) (1000273763414840269/1000000000000000000) ⟨(327046249177902721/1000000000000000000),(629970318290395269/500000000000000000),(96717812523548389/500000000000000000),(74095854764932829/25000000000000000),(14198780573279729/1000000000000000000)⟩ ⟨(13621/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_23 (13621/41600) (1000273763414840269/1000000000000000000) ⟨(327046249177902721/1000000000000000000),(629970318290395269/500000000000000000),(208720235685427043/1000000000000000000),(74095854764932829/25000000000000000),(7660359427016227/500000000000000000)⟩ ⟨(13621/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_23 (13621/41600) (1000273763414840269/1000000000000000000) ⟨(327046249177902721/1000000000000000000),(629970318290395269/500000000000000000),(45042516624301677/200000000000000000),(74095854764932829/25000000000000000),(1653130879746297/100000000000000000)⟩ ⟨(13621/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_23 (13621/41600) (1000273763414840269/1000000000000000000) ⟨(327046249177902721/1000000000000000000),(629970318290395269/500000000000000000),(243008098518564821/1000000000000000000),(74095854764932829/25000000000000000),(3567511069954103/200000000000000000)⟩ ⟨(13621/41600),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_23_check rfl (b011_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00886558535, Lean charge ≤ 0.00886558535. -/
def b011_24 : PairBlock :=
  ⟨.square (13541/41600) (1300844464727903/4000000000000000) (253731375662846523/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(499/1600), (503/1600), (500000000000000023/500000000000000000), (21/50), (41911/250000), (82364365415949777/62500000000000000), (295211528016741/250000000000000000), 3, 607323502, (163324557861179343/1000000000000000000), 20, [((499/3200), (-346573590279972143/500000000000000000))]⟩,
   (499/1600), 700, (443279267339953/50000000000000000)⟩

theorem b011_24_check : b011_24.check r 234 = true := by decide +kernel

def b011_24_w : Q5.RestrictedCheck.SlabWit := ⟨26, (85549530419646687313/2000000000000000000000), (21/50), (1000000000000000045692385917233/1000000000000000000000000000000), (332993800370617184740665326343/250000000000000000000000000000), (2066543127605086444891219/1000000000000000000000000000000)⟩
theorem b011_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((1300844464727903/4000000000000000):ℚ):ℝ)*ℓ + (((253731375662846523/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13541/41600):ℚ)*ℓ)) (Real.exp (((499/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13541/41600) (499/1600) (3016/25) b011_24_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13541/41600) (499/1600) (3016/25) b011_24_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((1300844464727903/4000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13541/41600) (499/1600) (3016/25) b011_24_w := by decide +kernel
  have ed : ((253731375662846523/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13541/41600) (499/1600) (3016/25) b011_24_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_24 (13541/41600) (1000273763414840269/1000000000000000000) ⟨(1300844464727903/4000000000000000),(253731375662846523/200000000000000000),(10283695470838391/100000000000000000),(2979406724507089413/1000000000000000000),(1525607323424179/200000000000000000)⟩ ⟨(13541/41600),0,(369965929091652403/500000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_24 (13541/41600) (1000273763414840269/1000000000000000000) ⟨(1300844464727903/4000000000000000),(253731375662846523/200000000000000000),(22192554674124259/200000000000000000),(2979406724507089413/1000000000000000000),(8230777552764119/1000000000000000000)⟩ ⟨(13541/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_24 (13541/41600) (1000273763414840269/1000000000000000000) ⟨(1300844464727903/4000000000000000),(253731375662846523/200000000000000000),(119730665975234789/1000000000000000000),(2979406724507089413/1000000000000000000),(4440572490897103/500000000000000000)⟩ ⟨(13541/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_24_check rfl (b011_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0100816637, Lean charge ≤ 0.0100816637. -/
def b011_25 : PairBlock :=
  ⟨.square (13569/41600) (2037243450470511/6250000000000000) (2554834142432027/2000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(503/1600), (507/1600), (500000000000000017/500000000000000000), (21/50), (20643/125000), (164541400519448571/125000000000000000), (652866493517143/500000000000000000), 3, 449197025, (16332461450999899/100000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (157525995482353/15625000000000000)⟩

theorem b011_25_check : b011_25.check r 234 = true := by decide +kernel

def b011_25_w : Q5.RestrictedCheck.SlabWit := ⟨26, (18428175012365797221/500000000000000000000), (21/50), (250000000000000008448908933809/250000000000000000000000000000), (332993965923332139395920184487/250000000000000000000000000000), (2011358889286868026605171/1000000000000000000000000000000)⟩
theorem b011_25_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((2037243450470511/6250000000000000):ℚ):ℝ)*ℓ + (((2554834142432027/2000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13569/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13569/41600) (503/1600) (3016/25) b011_25_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13569/41600) (503/1600) (3016/25) b011_25_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((2037243450470511/6250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13569/41600) (503/1600) (3016/25) b011_25_w := by decide +kernel
  have ed : ((2554834142432027/2000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13569/41600) (503/1600) (3016/25) b011_25_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(44817577120019409/250000000000000000),(743036735294472777/250000000000000000),(3308200839002273/250000000000000000)⟩ ⟨(13569/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(96717812523548389/500000000000000000),(743036735294472777/250000000000000000),(446200421098211/31250000000000000)⟩ ⟨(13569/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(208720235685427043/1000000000000000000),(743036735294472777/250000000000000000),(7703322035483819/500000000000000000)⟩ ⟨(13569/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(45042516624301677/200000000000000000),(743036735294472777/250000000000000000),(16624023526332931/1000000000000000000)⟩ ⟨(13569/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(243008098518564821/1000000000000000000),(743036735294472777/250000000000000000),(4484399018551379/250000000000000000)⟩ ⟨(13569/41600),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_25 (13569/41600) (1000273763414840269/1000000000000000000) ⟨(2037243450470511/6250000000000000),(2554834142432027/2000000000000000),(32776219209823093/125000000000000000),(743036735294472777/250000000000000000),(19354962558352991/1000000000000000000)⟩ ⟨(13569/41600),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b011_25_check rfl (b011_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00758063253, Lean charge ≤ 0.00758063253. -/
def b011_26 : PairBlock :=
  ⟨.square (13489/41600) (324101087349318809/1000000000000000000) (321541681701484503/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(503/1600), (507/1600), (500000000000000017/500000000000000000), (21/50), (20643/125000), (164541400519448571/125000000000000000), (652866493517143/500000000000000000), 3, 449197025, (16332461450999899/100000000000000000), 20, [((503/3200), (-346573590279972143/500000000000000000))]⟩,
   (503/1600), 700, (7580632532882409/1000000000000000000)⟩

theorem b011_26_check : b011_26.check r 234 = true := by decide +kernel

def b011_26_w : Q5.RestrictedCheck.SlabWit := ⟨26, (77357773371146109759/2500000000000000000000), (21/50), (250000000000000008448908933809/250000000000000000000000000000), (166496740385296100798494936809/125000000000000000000000000000), (1086538234633067168354397/500000000000000000000000000000)⟩
theorem b011_26_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324101087349318809/1000000000000000000):ℚ):ℝ)*ℓ + (((321541681701484503/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13489/41600):ℚ)*ℓ)) (Real.exp (((503/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13489/41600) (503/1600) (3016/25) b011_26_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13489/41600) (503/1600) (3016/25) b011_26_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324101087349318809/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13489/41600) (503/1600) (3016/25) b011_26_w := by decide +kernel
  have ed : ((321541681701484503/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13489/41600) (503/1600) (3016/25) b011_26_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_26 (13489/41600) (1000273763414840269/1000000000000000000) ⟨(324101087349318809/1000000000000000000),(321541681701484503/250000000000000000),(22192554674124259/200000000000000000),(1494003834929228057/500000000000000000),(1034786647407533/125000000000000000)⟩ ⟨(13489/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_26 (13489/41600) (1000273763414840269/1000000000000000000) ⟨(324101087349318809/1000000000000000000),(321541681701484503/250000000000000000),(119730665975234789/1000000000000000000),(1494003834929228057/500000000000000000),(4466207563957201/500000000000000000)⟩ ⟨(13489/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_26_check rfl (b011_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00884346122, Lean charge ≤ 0.00884346122. -/
def b011_27 : PairBlock :=
  ⟨.square (13517/41600) (324826354279543113/1000000000000000000) (647410787774951009/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(507/1600), (511/1600), (40000000000000001/40000000000000000), (21/50), (40661/250000), (328668516119060241/250000000000000000), (1443827960313253/1000000000000000000), 3, 332241329, (2041558638754547/12500000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (8843461217250119/1000000000000000000)⟩

theorem b011_27_check : b011_27.check r 234 = true := by decide +kernel

def b011_27_w : Q5.RestrictedCheck.SlabWit := ⟨26, (62739724677906344717/2500000000000000000000), (21/50), (20000000000000000499927929707/20000000000000000000000000000), (332993654857793424447247719561/250000000000000000000000000000), (2115047402191850917426813/1000000000000000000000000000000)⟩
theorem b011_27_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324826354279543113/1000000000000000000):ℚ):ℝ)*ℓ + (((647410787774951009/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13517/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13517/41600) (507/1600) (3016/25) b011_27_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13517/41600) (507/1600) (3016/25) b011_27_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324826354279543113/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13517/41600) (507/1600) (3016/25) b011_27_w := by decide +kernel
  have ed : ((647410787774951009/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13517/41600) (507/1600) (3016/25) b011_27_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(44817577120019409/250000000000000000),(596182837019439277/200000000000000000),(1331086784568013/100000000000000000)⟩ ⟨(13517/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(96717812523548389/500000000000000000),(596182837019439277/200000000000000000),(7181323174703457/500000000000000000)⟩ ⟨(13517/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(208720235685427043/1000000000000000000),(596182837019439277/200000000000000000),(7748766367065957/500000000000000000)⟩ ⟨(13517/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(45042516624301677/200000000000000000),(596182837019439277/200000000000000000),(3344418779139651/200000000000000000)⟩ ⟨(13517/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(243008098518564821/1000000000000000000),(596182837019439277/200000000000000000),(18043415623229661/1000000000000000000)⟩ ⟨(13517/41600),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_27 (13517/41600) (1000273763414840269/1000000000000000000) ⟨(324826354279543113/1000000000000000000),(647410787774951009/500000000000000000),(32776219209823093/125000000000000000),(596182837019439277/200000000000000000),(19469143600273617/1000000000000000000)⟩ ⟨(13517/41600),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b011_27_check rfl (b011_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00640814553, Lean charge ≤ 0.00640814553. -/
def b011_28 : PairBlock :=
  ⟨.square (13437/41600) (16147292552065549/50000000000000000) (130360489867804793/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(507/1600), (511/1600), (40000000000000001/40000000000000000), (21/50), (40661/250000), (328668516119060241/250000000000000000), (1443827960313253/1000000000000000000), 3, 332241329, (2041558638754547/12500000000000000), 20, [((507/3200), (-346573590279972143/500000000000000000))]⟩,
   (507/1600), 700, (32040727643563/5000000000000000)⟩

theorem b011_28_check : b011_28.check r 234 = true := by decide +kernel

def b011_28_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2993723947303837397/156250000000000000000), (21/50), (20000000000000000499927929707/20000000000000000000000000000), (66598628938943050042037020773/50000000000000000000000000000), (457020352316652654326409/200000000000000000000000000000)⟩
theorem b011_28_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16147292552065549/50000000000000000):ℚ):ℝ)*ℓ + (((130360489867804793/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13437/41600):ℚ)*ℓ)) (Real.exp (((507/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13437/41600) (507/1600) (3016/25) b011_28_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13437/41600) (507/1600) (3016/25) b011_28_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16147292552065549/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13437/41600) (507/1600) (3016/25) b011_28_w := by decide +kernel
  have ed : ((130360489867804793/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13437/41600) (507/1600) (3016/25) b011_28_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_28 (13437/41600) (1000273763414840269/1000000000000000000) ⟨(16147292552065549/50000000000000000),(130360489867804793/100000000000000000),(22192554674124259/200000000000000000),(2997069724925800557/1000000000000000000),(8328506867952887/1000000000000000000)⟩ ⟨(13437/41600),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_28 (13437/41600) (1000273763414840269/1000000000000000000) ⟨(16147292552065549/50000000000000000),(130360489867804793/100000000000000000),(119730665975234789/1000000000000000000),(2997069724925800557/1000000000000000000),(8986596527726393/1000000000000000000)⟩ ⟨(13437/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_28_check rfl (b011_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00771519329, Lean charge ≤ 0.00771519329. -/
def b011_29 : PairBlock :=
  ⟨.square (2693/8320) (80912249077672767/250000000000000000) (1312155785419532009/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(511/1600), (103/320), (1000000000000000019/1000000000000000000), (21/50), (10009/62500), (82052604054763233/62500000000000000), (399131981745589/250000000000000000), 3, 245736937, (163324794652109971/1000000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (7715193291640029/1000000000000000000)⟩

theorem b011_29_check : b011_29.check r 234 = true := by decide +kernel

def b011_29_w : Q5.RestrictedCheck.SlabWit := ⟨26, (16728596275641004563/1250000000000000000000), (21/50), (1000000000000000018488181200313/1000000000000000000000000000000), (33299332775636807726452393461/25000000000000000000000000000), (222408121064091182535513/100000000000000000000000000000)⟩
theorem b011_29_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80912249077672767/250000000000000000):ℚ):ℝ)*ℓ + (((1312155785419532009/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2693/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2693/8320) (511/1600) (3016/25) b011_29_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2693/8320) (511/1600) (3016/25) b011_29_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((80912249077672767/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2693/8320) (511/1600) (3016/25) b011_29_w := by decide +kernel
  have ed : ((1312155785419532009/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2693/8320) (511/1600) (3016/25) b011_29_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(44817577120019409/250000000000000000),(1495069306525960189/500000000000000000),(837078448424449/62500000000000000)⟩ ⟨(2693/8320),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(96717812523548389/500000000000000000),(1495069306525960189/500000000000000000),(14451543638855873/1000000000000000000)⟩ ⟨(2693/8320),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(208720235685427043/1000000000000000000),(1495069306525960189/500000000000000000),(7796727189176839/500000000000000000)⟩ ⟨(2693/8320),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(45042516624301677/200000000000000000),(1495069306525960189/500000000000000000),(67302379739151/4000000000000000)⟩ ⟨(2693/8320),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(243008098518564821/1000000000000000000),(1495069306525960189/500000000000000000),(18155094954620589/1000000000000000000)⟩ ⟨(2693/8320),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_29 (2693/8320) (1000273763414840269/1000000000000000000) ⟨(80912249077672767/250000000000000000),(1312155785419532009/1000000000000000000),(32776219209823093/125000000000000000),(1495069306525960189/500000000000000000),(9794823722096453/500000000000000000)⟩ ⟨(2693/8320),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b011_29_check rfl (b011_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00533429376, Lean charge ≤ 0.00533429376. -/
def b011_30 : PairBlock :=
  ⟨.square (2677/8320) (321745945646355633/1000000000000000000) (26419460650392621/20000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(511/1600), (103/320), (1000000000000000019/1000000000000000000), (21/50), (10009/62500), (82052604054763233/62500000000000000), (399131981745589/250000000000000000), 3, 245736937, (163324794652109971/1000000000000000000), 20, [((511/3200), (-346573590279972143/500000000000000000))]⟩,
   (511/1600), 700, (5334293757595301/1000000000000000000)⟩

theorem b011_30_check : b011_30.check r 234 = true := by decide +kernel

def b011_30_w : Q5.RestrictedCheck.SlabWit := ⟨26, (37119138646335099051/5000000000000000000000), (21/50), (1000000000000000018488181200313/1000000000000000000000000000000), (332992791293631897354447168129/250000000000000000000000000000), (2402902122700881850943957/1000000000000000000000000000000)⟩
theorem b011_30_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321745945646355633/1000000000000000000):ℚ):ℝ)*ℓ + (((26419460650392621/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2677/8320):ℚ)*ℓ)) (Real.exp (((511/1600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2677/8320) (511/1600) (3016/25) b011_30_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2677/8320) (511/1600) (3016/25) b011_30_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321745945646355633/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2677/8320) (511/1600) (3016/25) b011_30_w := by decide +kernel
  have ed : ((26419460650392621/20000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2677/8320) (511/1600) (3016/25) b011_30_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_30 (2677/8320) (1000273763414840269/1000000000000000000) ⟨(321745945646355633/1000000000000000000),(26419460650392621/20000000000000000),(22192554674124259/200000000000000000),(3006595853173019297/1000000000000000000),(4190729131329953/500000000000000000)⟩ ⟨(2677/8320),0,(384304773147645421/500000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_30 (2677/8320) (1000273763414840269/1000000000000000000) ⟨(321745945646355633/1000000000000000000),(26419460650392621/20000000000000000),(119730665975234789/1000000000000000000),(3006595853173019297/1000000000000000000),(904373195756477/100000000000000000)⟩ ⟨(2677/8320),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_30_check rfl (b011_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00668757633, Lean charge ≤ 0.00668757633. -/
def b011_31 : PairBlock :=
  ⟨.square (13413/41600) (161213703038092023/500000000000000000) (1329421304017260337/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(103/320), (519/1600), (500000000000000007/500000000000000000), (21/50), (39411/250000), (8192596686116871/6250000000000000), (44134437961043/25000000000000000), 3, 181755359, (16332493465620931/100000000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (103/320), 700, (3343788162881777/500000000000000000)⟩

theorem b011_31_check : b011_31.check r 234 = true := by decide +kernel

def b011_31_w : Q5.RestrictedCheck.SlabWit := ⟨26, (17162262168721318907/10000000000000000000000), (21/50), (1000000000000000013674484812079/1000000000000000000000000000000), (332992983792382525633324280457/250000000000000000000000000000), (2338735872491455558573181/1000000000000000000000000000000)⟩
theorem b011_31_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((161213703038092023/500000000000000000):ℚ):ℝ)*ℓ + (((1329421304017260337/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13413/41600):ℚ)*ℓ)) (Real.exp (((103/320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (13413/41600) (103/320) (3016/25) b011_31_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (13413/41600) (103/320) (3016/25) b011_31_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((161213703038092023/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (13413/41600) (103/320) (3016/25) b011_31_w := by decide +kernel
  have ed : ((1329421304017260337/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (13413/41600) (103/320) (3016/25) b011_31_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(44817577120019409/250000000000000000),(2999823377605660357/1000000000000000000),(13480031379385771/1000000000000000000)⟩ ⟨(13413/41600),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(96717812523548389/500000000000000000),(2999823377605660357/1000000000000000000),(727258829873587/50000000000000000)⟩ ⟨(13413/41600),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(208720235685427043/1000000000000000000),(2999823377605660357/1000000000000000000),(3923621471964251/250000000000000000)⟩ ⟨(13413/41600),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(45042516624301677/200000000000000000),(2999823377605660357/1000000000000000000),(16934609602949597/1000000000000000000)⟩ ⟨(13413/41600),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(243008098518564821/1000000000000000000),(2999823377605660357/1000000000000000000),(18272723582885777/1000000000000000000)⟩ ⟨(13413/41600),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(32776219209823093/125000000000000000),(2999823377605660357/1000000000000000000),(1971657067774353/100000000000000000)⟩ ⟨(13413/41600),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_31 (13413/41600) (1000273763414840269/1000000000000000000) ⟨(161213703038092023/500000000000000000),(1329421304017260337/1000000000000000000),(11317146275095283/40000000000000000),(2999823377605660357/1000000000000000000),(5318626387674257/250000000000000000)⟩ ⟨(13413/41600),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b011_31_check rfl (b011_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00447291745, Lean charge ≤ 0.00447291745. -/
def b011_32 : PairBlock :=
  ⟨.square (13333/41600) (80126201923076923/250000000000000000) (1331969678696808951/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(103/320), (519/1600), (500000000000000007/500000000000000000), (21/50), (158329/1000000), (20490485276047587/15625000000000000), (107338241317471/62500000000000000), 3, 197413398, (163324892006405823/1000000000000000000), 20, [((103/640), (-346573590279972143/500000000000000000))]⟩,
   (13333/41600), 700, (2236458723936799/500000000000000000)⟩

theorem b011_32_check : b011_32.check r 234 = true := by decide +kernel

theorem b011_32_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80126201923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1331969678696808951/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((13333/41600):ℚ)*ℓ)) (Real.exp (((13333/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (13333/41600) (3016/25) (332992419674202237908137009377/250000000000000000000000000000) (2526775265920697287663541/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (13333/41600) (3016/25) (332992419674202237908137009377/250000000000000000000000000000) (2526775265920697287663541/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_32 (13333/41600) (1000273763414840269/1000000000000000000) ⟨(80126201923076923/250000000000000000),(1331969678696808951/1000000000000000000),(119730665975234789/1000000000000000000),(754258610340401927/250000000000000000),(9106578179165399/1000000000000000000)⟩ ⟨(13333/41600),0,(798398701343526309/1000000000000000000),(1000000),(5)⟩
    b011_32_check rfl (b011_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00622505321, Lean charge ≤ 0.00622505321. -/
def b011_33 : PairBlock :=
  ⟨.square (5159159633333333333333342267/16041514666666666666666694400) (64322599711282459/200000000000000000) (1331971000270786701/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(519/1600), (163002386059/500000000000), (1000000000000000011/1000000000000000000), (21/50), (981/6250), (81889042621958739/62500000000000000), (453652459347087/250000000000000000), 3, 167359441, (81662490454901129/500000000000000000), 20, [((519/3200), (-346573590279972143/500000000000000000))]⟩,
   (5159159633333333333333342267/16041514666666666666666694400), 700, (1245010641712847/200000000000000000)⟩

theorem b011_33_check : b011_33.check r 234 = true := by decide +kernel

theorem b011_33_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64322599711282459/200000000000000000):ℚ):ℝ)*ℓ + (((1331971000270786701/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ)) (Real.exp (((5159159633333333333333342267/16041514666666666666666694400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5159159633333333333333342267/16041514666666666666666694400) (3016/25) (166496375033848337682350883669/125000000000000000000000000000) (1208322050554105883038777/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5159159633333333333333342267/16041514666666666666666694400) (3016/25) (166496375033848337682350883669/125000000000000000000000000000) (1208322050554105883038777/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(44311113513372881/200000000000000000),(751745163337245987/250000000000000000),(33478349690037/2000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(21721431973319113/20000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(7470691197122337/31250000000000000),(751745163337245987/250000000000000000),(4515461562446393/250000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(1128164694441421611/1000000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(32243996978669719/125000000000000000),(751745163337245987/250000000000000000),(19489030550868387/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(585944600405469749/500000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(139167222112050131/500000000000000000),(751745163337245987/250000000000000000),(21028985994008809/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(121730834668360599/100000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(150163732207244913/500000000000000000),(751745163337245987/250000000000000000),(5672655840704637/250000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(31612195288602181/25000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_33 (5159159633333333333333342267/16041514666666666666666694400) (1000273763414840269/1000000000000000000) ⟨(64322599711282459/200000000000000000),(1331971000270786701/1000000000000000000),(305284695780472599/1000000000000000000),(751745163337245987/250000000000000000),(23065156774430299/1000000000000000000)⟩ ⟨(5159159633333333333333342267/16041514666666666666666694400),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b011_33_check rfl (b011_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00560415656, Lean charge ≤ 0.00560415656. -/
def b012_34 : PairBlock :=
  ⟨.square (26657/83200) (64079326923076923/200000000000000000) (266393909302369243/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(326004772117/1000000000000), (1051/3200), (1000000000000000009/1000000000000000000), (21/50), (2443/15625), (163710714991162119/125000000000000000), (929761669612627/500000000000000000), 3, 155523169, (20415628169226239/125000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (26657/83200), 700, (5604156558757761/1000000000000000000)⟩

theorem b012_34_check : b012_34.check r 234 = true := by decide +kernel

theorem b012_34_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((266393909302369243/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26657/83200):ℚ)*ℓ)) (Real.exp (((26657/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26657/83200) (3016/25) (332992386627961553929742167029/250000000000000000000000000000) (2537790679482023419277657/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26657/83200) (3016/25) (332992386627961553929742167029/250000000000000000000000000000) (2537790679482023419277657/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  LocalHeight.absolute pe context job12 s12_0 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(44817577120019409/250000000000000000),(3018019417800697843/1000000000000000000),(341099937152383/25000000000000000)⟩ ⟨(26657/83200),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  LocalHeight.absolute pe context job12 s12_1 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(96717812523548389/500000000000000000),(3018019417800697843/1000000000000000000),(3680524683981849/250000000000000000)⟩ ⟨(26657/83200),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  LocalHeight.absolute pe context job12 s12_2 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(208720235685427043/1000000000000000000),(3018019417800697843/1000000000000000000),(15885387798647447/1000000000000000000)⟩ ⟨(26657/83200),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  LocalHeight.absolute pe context job12 s12_3 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(45042516624301677/200000000000000000),(3018019417800697843/1000000000000000000),(685623836763437/40000000000000000)⟩ ⟨(26657/83200),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  LocalHeight.absolute pe context job12 s12_4 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(243008098518564821/1000000000000000000),(3018019417800697843/1000000000000000000),(115593663885247/6250000000000000)⟩ ⟨(26657/83200),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  LocalHeight.absolute pe context job12 s12_5 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(32776219209823093/125000000000000000),(3018019417800697843/1000000000000000000),(77954670849787/3906250000000000)⟩ ⟨(26657/83200),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  LocalHeight.absolute pe context job12 s12_6 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(11317146275095283/40000000000000000),(3018019417800697843/1000000000000000000),(1345830047062813/62500000000000000)⟩ ⟨(26657/83200),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  LocalHeight.absolute pe context job12 s12_7 b012_34 (26657/83200) (1000273763414840269/1000000000000000000) ⟨(64079326923076923/200000000000000000),(266393909302369243/200000000000000000),(305284695780472599/1000000000000000000),(3018019417800697843/1000000000000000000),(4646953148111567/200000000000000000)⟩ ⟨(26657/83200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_34_check rfl (b012_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00496902706, Lean charge ≤ 0.00496902706. -/
def b012_35 : PairBlock :=
  ⟨.square (26553/83200) (63829326923076923/200000000000000000) (1331967976589682521/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(1051/3200), (1059/3200), (1000000000000000007/1000000000000000000), (21/50), (155727/1000000), (327279445120169283/250000000000000000), (1906851626610239/1000000000000000000), 3, 144227904, (163325074568603323/1000000000000000000), 20, [((1051/6400), (-346573590279972143/500000000000000000))]⟩,
   (26553/83200), 700, (1242256763975929/250000000000000000)⟩

theorem b012_35_check : b012_35.check r 234 = true := by decide +kernel

theorem b012_35_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331967976589682521/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26553/83200):ℚ)*ℓ)) (Real.exp (((26553/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26553/83200) (3016/25) (332991994147420630304972669451/250000000000000000000000000000) (2668617526456565009110183/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26553/83200) (3016/25) (332991994147420630304972669451/250000000000000000000000000000) (2668617526456565009110183/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  LocalHeight.absolute pe context job12 s12_8 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(44817577120019409/250000000000000000),(3029448202639320711/1000000000000000000),(549899961376017/40000000000000000)⟩ ⟨(26553/83200),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  LocalHeight.absolute pe context job12 s12_9 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(96717812523548389/500000000000000000),(3029448202639320711/1000000000000000000),(14833778616770381/1000000000000000000)⟩ ⟨(26553/83200),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_10 := job12.block.steps[10]'(by decide +kernel)
theorem s12_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_10 :=
  LocalHeight.absolute pe context job12 s12_10 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(208720235685427043/1000000000000000000),(3029448202639320711/1000000000000000000),(2000736529429323/125000000000000000)⟩ ⟨(26553/83200),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_11 := job12.block.steps[11]'(by decide +kernel)
theorem s12_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_11 :=
  LocalHeight.absolute pe context job12 s12_11 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(45042516624301677/200000000000000000),(3029448202639320711/1000000000000000000),(8635311098775271/500000000000000000)⟩ ⟨(26553/83200),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_12 := job12.block.steps[12]'(by decide +kernel)
theorem s12_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_12 :=
  LocalHeight.absolute pe context job12 s12_12 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(243008098518564821/1000000000000000000),(3029448202639320711/1000000000000000000),(1863528672460957/100000000000000000)⟩ ⟨(26553/83200),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_13 := job12.block.steps[13]'(by decide +kernel)
theorem s12_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_13 :=
  LocalHeight.absolute pe context job12 s12_13 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(32776219209823093/125000000000000000),(3029448202639320711/1000000000000000000),(10053891149262209/500000000000000000)⟩ ⟨(26553/83200),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_14 := job12.block.steps[14]'(by decide +kernel)
theorem s12_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_14 :=
  LocalHeight.absolute pe context job12 s12_14 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(11317146275095283/40000000000000000),(3029448202639320711/1000000000000000000),(10848314676878763/500000000000000000)⟩ ⟨(26553/83200),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_15 := job12.block.steps[15]'(by decide +kernel)
theorem s12_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_15 :=
  LocalHeight.absolute pe context job12 s12_15 b012_35 (26553/83200) (1000273763414840269/1000000000000000000) ⟨(63829326923076923/200000000000000000),(1331967976589682521/1000000000000000000),(305284695780472599/1000000000000000000),(3029448202639320711/1000000000000000000),(5852755394970603/250000000000000000)⟩ ⟨(26553/83200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_35_check rfl (b012_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_16 := job12.block.steps[16]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00432345848, Lean charge ≤ 0.00432345848. -/
def b012_36 : PairBlock :=
  ⟨.square (26449/83200) (63579326923076923/200000000000000000) (1331966325735719237/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(1059/3200), (1067/3200), (200000000000000001/200000000000000000), (21/50), (77551/500000), (327133846482258663/250000000000000000), (1955384505913779/1000000000000000000), 3, 133752987, (16332512763767421/100000000000000000), 20, [((1059/6400), (-346573590279972143/500000000000000000))]⟩,
   (26449/83200), 700, (540432310621299/125000000000000000)⟩

theorem b012_36_check : b012_36.check r 234 = true := by decide +kernel

theorem b012_36_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63579326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1331966325735719237/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26449/83200):ℚ)*ℓ)) (Real.exp (((26449/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26449/83200) (3016/25) (166495790716964904669278432637/125000000000000000000000000000) (1403094345031776907189121/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26449/83200) (3016/25) (166495790716964904669278432637/125000000000000000000000000000) (1403094345031776907189121/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_16 :=
  LocalHeight.absolute pe context job12 s12_16 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(44817577120019409/250000000000000000),(1520481940414994397/500000000000000000),(2770436569052147/200000000000000000)⟩ ⟨(26449/83200),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_17 := job12.block.steps[17]'(by decide +kernel)
theorem s12_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_17 :=
  LocalHeight.absolute pe context job12 s12_17 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(96717812523548389/500000000000000000),(1520481940414994397/500000000000000000),(14946734178445707/1000000000000000000)⟩ ⟨(26449/83200),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_18 := job12.block.steps[18]'(by decide +kernel)
theorem s12_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_18 :=
  LocalHeight.absolute pe context job12 s12_18 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(208720235685427043/1000000000000000000),(1520481940414994397/500000000000000000),(16127773152918701/1000000000000000000)⟩ ⟨(26449/83200),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_19 := job12.block.steps[19]'(by decide +kernel)
theorem s12_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_19 :=
  LocalHeight.absolute pe context job12 s12_19 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(45042516624301677/200000000000000000),(1520481940414994397/500000000000000000),(17402133721431663/1000000000000000000)⟩ ⟨(26449/83200),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_20 := job12.block.steps[20]'(by decide +kernel)
theorem s12_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_20 :=
  LocalHeight.absolute pe context job12 s12_20 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(243008098518564821/1000000000000000000),(1520481940414994397/500000000000000000),(9388594915962841/500000000000000000)⟩ ⟨(26449/83200),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_21 := job12.block.steps[21]'(by decide +kernel)
theorem s12_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_21 :=
  LocalHeight.absolute pe context job12 s12_21 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(32776219209823093/125000000000000000),(1520481940414994397/500000000000000000),(10130449048036807/500000000000000000)⟩ ⟨(26449/83200),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_22 := job12.block.steps[22]'(by decide +kernel)
theorem s12_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_22 :=
  LocalHeight.absolute pe context job12 s12_22 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(11317146275095283/40000000000000000),(1520481940414994397/500000000000000000),(2732730478667827/125000000000000000)⟩ ⟨(26449/83200),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_23 := job12.block.steps[23]'(by decide +kernel)
theorem s12_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_23 :=
  LocalHeight.absolute pe context job12 s12_23 b012_36 (26449/83200) (1000273763414840269/1000000000000000000) ⟨(63579326923076923/200000000000000000),(1331966325735719237/1000000000000000000),(305284695780472599/1000000000000000000),(1520481940414994397/500000000000000000),(23589290728982369/1000000000000000000)⟩ ⟨(26449/83200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_36_check rfl (b012_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_24 := job12.block.steps[24]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00368402188, Lean charge ≤ 0.00368402188. -/
def b012_37 : PairBlock :=
  ⟨.square (5269/16640) (63329326923076923/200000000000000000) (266392917955560581/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(1067/3200), (43/128), (250000000000000001/250000000000000000), (21/50), (154477/1000000), (326984542091356113/250000000000000000), (2005152636214629/1000000000000000000), 3, 124038837, (81662592431439363/500000000000000000), 20, [((1067/6400), (-346573590279972143/500000000000000000))]⟩,
   (5269/16640), 700, (3684021877339333/1000000000000000000)⟩

theorem b012_37_check : b012_37.check r 234 = true := by decide +kernel

theorem b012_37_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63329326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((266392917955560581/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5269/16640):ℚ)*ℓ)) (Real.exp (((5269/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (5269/16640) (3016/25) (166495573722225363207557441061/125000000000000000000000000000) (1475425924878930814186313/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (5269/16640) (3016/25) (166495573722225363207557441061/125000000000000000000000000000) (1475425924878930814186313/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_24 :=
  LocalHeight.absolute pe context job12 s12_24 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(44817577120019409/250000000000000000),(152628372372622857/50000000000000000),(13958066996742219/1000000000000000000)⟩ ⟨(5269/16640),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_25 := job12.block.steps[25]'(by decide +kernel)
theorem s12_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_25 :=
  LocalHeight.absolute pe context job12 s12_25 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(96717812523548389/500000000000000000),(152628372372622857/50000000000000000),(1506098492748527/100000000000000000)⟩ ⟨(5269/16640),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_26 := job12.block.steps[26]'(by decide +kernel)
theorem s12_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_26 :=
  LocalHeight.absolute pe context job12 s12_26 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(208720235685427043/1000000000000000000),(152628372372622857/50000000000000000),(16251051598970033/1000000000000000000)⟩ ⟨(5269/16640),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_27 := job12.block.steps[27]'(by decide +kernel)
theorem s12_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_27 :=
  LocalHeight.absolute pe context job12 s12_27 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(45042516624301677/200000000000000000),(152628372372622857/50000000000000000),(8767576600864531/500000000000000000)⟩ ⟨(5269/16640),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_28 := job12.block.steps[28]'(by decide +kernel)
theorem s12_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_28 :=
  LocalHeight.absolute pe context job12 s12_28 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(243008098518564821/1000000000000000000),(152628372372622857/50000000000000000),(18920720049131877/1000000000000000000)⟩ ⟨(5269/16640),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_29 := job12.block.steps[29]'(by decide +kernel)
theorem s12_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_29 :=
  LocalHeight.absolute pe context job12 s12_29 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(32776219209823093/125000000000000000),(152628372372622857/50000000000000000),(20415769572079979/1000000000000000000)⟩ ⟨(5269/16640),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_30 := job12.block.steps[30]'(by decide +kernel)
theorem s12_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_30 :=
  LocalHeight.absolute pe context job12 s12_30 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(11317146275095283/40000000000000000),(152628372372622857/50000000000000000),(22028952710993181/1000000000000000000)⟩ ⟨(5269/16640),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_31 := job12.block.steps[31]'(by decide +kernel)
theorem s12_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_31 :=
  LocalHeight.absolute pe context job12 s12_31 b012_37 (5269/16640) (1000273763414840269/1000000000000000000) ⟨(63329326923076923/200000000000000000),(266392917955560581/200000000000000000),(305284695780472599/1000000000000000000),(152628372372622857/50000000000000000),(23769603973529447/1000000000000000000)⟩ ⟨(5269/16640),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_37_check rfl (b012_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_32 := job12.block.steps[32]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00303440248, Lean charge ≤ 0.00303440248. -/
def b012_38 : PairBlock :=
  ⟨.square (26241/83200) (63079326923076923/200000000000000000) (332990691082174853/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(43/128), (1083/3200), (1000000000000000003/1000000000000000000), (21/50), (38463/250000), (163415718814617813/125000000000000000), (1028093728460729/500000000000000000), 3, 115030202, (81662623284851629/500000000000000000), 20, [((43/256), (-346573590279972143/500000000000000000))]⟩,
   (26241/83200), 700, (1517201238387671/500000000000000000)⟩

theorem b012_38_check : b012_38.check r 234 = true := by decide +kernel

theorem b012_38_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((63079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((332990691082174853/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26241/83200):ℚ)*ℓ)) (Real.exp (((26241/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26241/83200) (3016/25) (332990691082174853123108469453/250000000000000000000000000000) (3102972608382292297176849/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26241/83200) (3016/25) (332990691082174853123108469453/250000000000000000000000000000) (3102972608382292297176849/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_32 :=
  LocalHeight.absolute pe context job12 s12_32 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(44817577120019409/250000000000000000),(383032489106893901/125000000000000000),(7032584956977843/500000000000000000)⟩ ⟨(26241/83200),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_33 := job12.block.steps[33]'(by decide +kernel)
theorem s12_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_33 :=
  LocalHeight.absolute pe context job12 s12_33 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(96717812523548389/500000000000000000),(383032489106893901/125000000000000000),(7588275372444041/500000000000000000)⟩ ⟨(26241/83200),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_34 := job12.block.steps[34]'(by decide +kernel)
theorem s12_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_34 :=
  LocalHeight.absolute pe context job12 s12_34 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(208720235685427043/1000000000000000000),(383032489106893901/125000000000000000),(818787451275751/50000000000000000)⟩ ⟨(26241/83200),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_35 := job12.block.steps[35]'(by decide +kernel)
theorem s12_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_35 :=
  LocalHeight.absolute pe context job12 s12_35 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(45042516624301677/200000000000000000),(383032489106893901/125000000000000000),(17669703785425829/1000000000000000000)⟩ ⟨(26241/83200),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_36 := job12.block.steps[36]'(by decide +kernel)
theorem s12_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_36 :=
  LocalHeight.absolute pe context job12 s12_36 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(243008098518564821/1000000000000000000),(383032489106893901/125000000000000000),(3813180470441077/200000000000000000)⟩ ⟨(26241/83200),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_37 := job12.block.steps[37]'(by decide +kernel)
theorem s12_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_37 :=
  LocalHeight.absolute pe context job12 s12_37 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(32776219209823093/125000000000000000),(383032489106893901/125000000000000000),(20572423676035637/1000000000000000000)⟩ ⟨(26241/83200),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_38 := job12.block.steps[38]'(by decide +kernel)
theorem s12_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_38 :=
  LocalHeight.absolute pe context job12 s12_38 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(11317146275095283/40000000000000000),(383032489106893901/125000000000000000),(1387374067353533/62500000000000000)⟩ ⟨(26241/83200),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_39 := job12.block.steps[39]'(by decide +kernel)
theorem s12_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_39 :=
  LocalHeight.absolute pe context job12 s12_39 b012_38 (26241/83200) (1000273763414840269/1000000000000000000) ⟨(63079326923076923/200000000000000000),(332990691082174853/250000000000000000),(305284695780472599/1000000000000000000),(383032489106893901/125000000000000000),(598799817254707/25000000000000000)⟩ ⟨(26241/83200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_38_check rfl (b012_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_40 := job12.block.steps[40]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00238894412, Lean charge ≤ 0.00238894412. -/
def b012_39 : PairBlock :=
  ⟨.square (26137/83200) (62829326923076923/200000000000000000) (166495105596875783/125000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(1083/3200), (1091/3200), (500000000000000001/500000000000000000), (21/50), (153227/1000000), (81668609094274737/62500000000000000), (527130301908421/250000000000000000), 3, 106675841, (6533012524365539/40000000000000000), 20, [((1083/6400), (-346573590279972143/500000000000000000))]⟩,
   (26137/83200), 700, (597236030198063/250000000000000000)⟩

theorem b012_39_check : b012_39.check r 234 = true := by decide +kernel

theorem b012_39_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((62829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((166495105596875783/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((26137/83200):ℚ)*ℓ)) (Real.exp (((26137/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (26137/83200) (3016/25) (166495105596875783061459825471/125000000000000000000000000000) (1631467708072312846724843/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (26137/83200) (3016/25) (166495105596875783061459825471/125000000000000000000000000000) (1631467708072312846724843/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_40 :=
  LocalHeight.absolute pe context job12 s12_40 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(44817577120019409/250000000000000000),(192252643934375779/62500000000000000),(7086755188546161/500000000000000000)⟩ ⟨(26137/83200),0,(488473839756835423/500000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_41 := job12.block.steps[41]'(by decide +kernel)
theorem s12_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_41 :=
  LocalHeight.absolute pe context job12 s12_41 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(96717812523548389/500000000000000000),(192252643934375779/62500000000000000),(61173807579163/4000000000000000)⟩ ⟨(26137/83200),0,(31712857423994877/31250000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_42 := job12.block.steps[42]'(by decide +kernel)
theorem s12_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_42 :=
  LocalHeight.absolute pe context job12 s12_42 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(208720235685427043/1000000000000000000),(192252643934375779/62500000000000000),(16501887297891897/1000000000000000000)⟩ ⟨(26137/83200),0,(210828537784369037/200000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_43 := job12.block.steps[43]'(by decide +kernel)
theorem s12_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_43 :=
  LocalHeight.absolute pe context job12 s12_43 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(45042516624301677/200000000000000000),(192252643934375779/62500000000000000),(1112863066598951/62500000000000000)⟩ ⟨(26137/83200),0,(273749577377299143/250000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_44 := job12.block.steps[44]'(by decide +kernel)
theorem s12_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_44 :=
  LocalHeight.absolute pe context job12 s12_44 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(243008098518564821/1000000000000000000),(192252643934375779/62500000000000000),(19212762198449139/1000000000000000000)⟩ ⟨(26137/83200),0,(1137437379615402769/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_45 := job12.block.steps[45]'(by decide +kernel)
theorem s12_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_45 :=
  LocalHeight.absolute pe context job12 s12_45 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(32776219209823093/125000000000000000),(192252643934375779/62500000000000000),(20730887876791101/1000000000000000000)⟩ ⟨(26137/83200),0,(236304253862501131/200000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_46 := job12.block.steps[46]'(by decide +kernel)
theorem s12_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_46 :=
  LocalHeight.absolute pe context job12 s12_46 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(11317146275095283/40000000000000000),(192252643934375779/62500000000000000),(11184485284338121/500000000000000000)⟩ ⟨(26137/83200),0,(306828431801198581/250000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_47 := job12.block.steps[47]'(by decide +kernel)
theorem s12_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_47 :=
  LocalHeight.absolute pe context job12 s12_47 b012_39 (26137/83200) (1000273763414840269/1000000000000000000) ⟨(62829326923076923/200000000000000000),(166495105596875783/125000000000000000),(305284695780472599/1000000000000000000),(192252643934375779/62500000000000000),(24136488860300347/1000000000000000000)⟩ ⟨(26137/83200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_39_check rfl (b012_39_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_48 := job12.block.steps[48]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00115530122, Lean charge ≤ 0.00115530122. -/
def b012_40 : PairBlock :=
  ⟨.square (467420033333333333333334143/1503892000000000000000002600) (155403457606441597/500000000000000000) (1331955216707974877/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(326004772117/1000000000000), (173808469403/500000000000), (1000000000000000009/1000000000000000000), (21/50), (151557/1000000), (32623504636696509/25000000000000000), (225498454434497/100000000000000000), 3, 87210603, (163325517597361713/1000000000000000000), 20, [((326004772117/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (467420033333333333333334143/1503892000000000000000002600), 700, (72206326449919/62500000000000000)⟩

theorem b012_40_check : b012_40.check r 234 = true := by decide +kernel

theorem b012_40_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((155403457606441597/500000000000000000):ℚ):ℝ)*ℓ + (((1331955216707974877/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ)) (Real.exp (((467420033333333333333334143/1503892000000000000000002600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (467420033333333333333334143/1503892000000000000000002600) (3016/25) (332988804176993719375786755789/250000000000000000000000000000) (3731941002093541404414737/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (467420033333333333333334143/1503892000000000000000002600) (3016/25) (332988804176993719375786755789/250000000000000000000000000000) (3731941002093541404414737/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_48 :=
  LocalHeight.absolute pe context job12 s12_48 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(12966234469535653/200000000000000000),(3107971301565798339/1000000000000000000),(1046525242470259/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(14687540223406079/25000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_49 := job12.block.steps[49]'(by decide +kernel)
theorem s12_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_49 :=
  LocalHeight.absolute pe context job12 s12_49 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(2798156248390201/40000000000000000),(3107971301565798339/1000000000000000000),(5646090145131193/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(610271527165915783/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_50 := job12.block.steps[50]'(by decide +kernel)
theorem s12_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_50 :=
  LocalHeight.absolute pe context job12 s12_50 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(75481420693118941/1000000000000000000),(3107971301565798339/1000000000000000000),(6092224560527697/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(126784788740837669/200000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_51 := job12.block.steps[51]'(by decide +kernel)
theorem s12_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_51 :=
  LocalHeight.absolute pe context job12 s12_51 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(10180712519412353/125000000000000000),(3107971301565798339/1000000000000000000),(82170137081283/12500000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(329246530857908239/500000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_52 := job12.block.steps[52]'(by decide +kernel)
theorem s12_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_52 :=
  LocalHeight.absolute pe context job12 s12_52 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(10985157030820763/125000000000000000),(3107971301565798339/1000000000000000000),(7093034852802733/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(684014409984503637/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_53 := job12.block.steps[53]'(by decide +kernel)
theorem s12_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_53 :=
  LocalHeight.absolute pe context job12 s12_53 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(18965065521564311/200000000000000000),(3107971301565798339/1000000000000000000),(1530700361778219/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(710524894290181747/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_54 := job12.block.steps[54]'(by decide +kernel)
theorem s12_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_54 :=
  LocalHeight.absolute pe context job12 s12_54 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(25579523836978703/250000000000000000),(3107971301565798339/1000000000000000000),(8258254915461691/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(738062850777531479/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_55 := job12.block.steps[55]'(by decide +kernel)
theorem s12_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_55 :=
  LocalHeight.absolute pe context job12 s12_55 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(27600728886808149/250000000000000000),(3107971301565798339/1000000000000000000),(8910793510170791/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(766668101392917009/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_56 := job12.block.steps[56]'(by decide +kernel)
theorem s12_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_56 :=
  LocalHeight.absolute pe context job12 s12_56 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(23825314026582443/200000000000000000),(3107971301565798339/1000000000000000000),(1201861679521411/125000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(49773875716868827/62500000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_57 := job12.block.steps[57]'(by decide +kernel)
theorem s12_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_57 :=
  LocalHeight.absolute pe context job12 s12_57 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(128539537577342299/1000000000000000000),(3107971301565798339/1000000000000000000),(10374628890615807/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(827247549546614389/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_58 := job12.block.steps[58]'(by decide +kernel)
theorem s12_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_58 :=
  LocalHeight.absolute pe context job12 s12_58 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(69348142493159009/500000000000000000),(3107971301565798339/1000000000000000000),(11194395999552573/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(171861869900295301/200000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_59 := job12.block.steps[59]'(by decide +kernel)
theorem s12_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_59 :=
  LocalHeight.absolute pe context job12 s12_59 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(149655583266986923/1000000000000000000),(3107971301565798339/1000000000000000000),(2415787651125521/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(892613775097126539/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_60 := job12.block.steps[60]'(by decide +kernel)
theorem s12_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_60 :=
  LocalHeight.absolute pe context job12 s12_60 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(8074042359963511/50000000000000000),(3107971301565798339/1000000000000000000),(13033373965785697/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1159011233782367/1250000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_61 := job12.block.steps[61]'(by decide +kernel)
theorem s12_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_61 :=
  LocalHeight.absolute pe context job12 s12_61 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(10890031398659097/62500000000000000),(3107971301565798339/1000000000000000000),(14063225867793313/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(963145012553763003/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_62 := job12.block.steps[62]'(by decide +kernel)
theorem s12_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_62 :=
  LocalHeight.absolute pe context job12 s12_62 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(188008381152864939/1000000000000000000),(3107971301565798339/1000000000000000000),(15174453086956173/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(500236908931773773/500000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_63 := job12.block.steps[63]'(by decide +kernel)
theorem s12_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_63 :=
  LocalHeight.absolute pe context job12 s12_63 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(202864149845755257/1000000000000000000),(3107971301565798339/1000000000000000000),(16373485617945557/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1039249383201877651/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_64 := job12.block.steps[64]'(by decide +kernel)
theorem s12_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_64 :=
  LocalHeight.absolute pe context job12 s12_64 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(5472344243416981/25000000000000000),(3107971301565798339/1000000000000000000),(8833630765629329/500000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(21590555618773571/20000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_65 := job12.block.steps[65]'(by decide +kernel)
theorem s12_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_65 :=
  LocalHeight.absolute pe context job12 s12_65 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(118094997233284977/500000000000000000),(3107971301565798339/1000000000000000000),(4765816779901023/250000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1121367256652014347/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_66 := job12.block.steps[66]'(by decide +kernel)
theorem s12_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_66 :=
  LocalHeight.absolute pe context job12 s12_66 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(127426453373310731/500000000000000000),(3107971301565798339/1000000000000000000),(20569580216515221/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(291207078338888431/250000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_67 := job12.block.steps[67]'(by decide +kernel)
theorem s12_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_67 :=
  LocalHeight.absolute pe context job12 s12_67 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(274990497475942319/1000000000000000000),(3107971301565798339/1000000000000000000),(1387182308615607/62500000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(604986899495228253/500000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_68 := job12.block.steps[68]'(by decide +kernel)
theorem s12_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_68 :=
  LocalHeight.absolute pe context job12 s12_68 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(37089911327384103/125000000000000000),(3107971301565798339/1000000000000000000),(4789736423327981/200000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1256868997308200897/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_69 := job12.block.steps[69]'(by decide +kernel)
theorem s12_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_69 :=
  LocalHeight.absolute pe context job12 s12_69 b012_40 (467420033333333333333334143/1503892000000000000000002600) (1000273763414840269/1000000000000000000) ⟨(155403457606441597/500000000000000000),(1331955216707974877/1000000000000000000),(305284695780472599/1000000000000000000),(3107971301565798339/1000000000000000000),(24640009481917059/1000000000000000000)⟩ ⟨(467420033333333333333334143/1503892000000000000000002600),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b012_40_check rfl (b012_40_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00226095806, Lean charge ≤ 0.00226095806. -/
def b013_41 : PairBlock :=
  ⟨.square (9921677700000000000000017189/32083029333333333333333388800) (30925002738727249/100000000000000000) (665976161650855011/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (36733/250000), (162426123945684633/125000000000000000), (1357958684771789/500000000000000000), 3, 49917214, (163326354850189887/1000000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9921677700000000000000017189/32083029333333333333333388800), 700, (113047903237379/50000000000000000)⟩

theorem b013_41_check : b013_41.check r 234 = true := by decide +kernel

theorem b013_41_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((30925002738727249/100000000000000000):ℚ):ℝ)*ℓ + (((665976161650855011/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9921677700000000000000017189/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9921677700000000000000017189/32083029333333333333333388800) (3016/25) (332988080825427505688380172727/250000000000000000000000000000) (3973058190831437206609091/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9921677700000000000000017189/32083029333333333333333388800) (3016/25) (332988080825427505688380172727/250000000000000000000000000000) (3973058190831437206609091/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  LocalHeight.absolute pe context job13 s13_0 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(150064934929962151/1000000000000000000),(3123083391741735651/1000000000000000000),(6115007442199753/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(893833720929900639/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  LocalHeight.absolute pe context job13 s13_1 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(80961272203798921/500000000000000000),(3123083391741735651/1000000000000000000),(2639277628913121/200000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(928476214545108001/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  LocalHeight.absolute pe context job13 s13_2 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(87358550482387191/500000000000000000),(3123083391741735651/1000000000000000000),(14239120860283579/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(964461354265265573/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  LocalHeight.absolute pe context job13 s13_3 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(23565329862818349/125000000000000000),(3123083391741735651/1000000000000000000),(7682123345138887/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(250460294323996129/250000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  LocalHeight.absolute pe context job13 s13_4 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(203419042455069183/1000000000000000000),(3123083391741735651/1000000000000000000),(16578276052009737/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(32520929301854329/31250000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_5 := job13.block.steps[5]'(by decide +kernel)
theorem s13_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_5 :=
  LocalHeight.absolute pe context job13 s13_5 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(877970032123887/4000000000000000),(3123083391741735651/1000000000000000000),(3577646758699247/200000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1081003184360025831/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_6 := job13.block.steps[6]'(by decide +kernel)
theorem s13_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_6 :=
  LocalHeight.absolute pe context job13 s13_6 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(118418021489722219/500000000000000000),(3123083391741735651/1000000000000000000),(19301699841823381/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(561449921290516429/500000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_7 := job13.block.steps[7]'(by decide +kernel)
theorem s13_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_7 :=
  LocalHeight.absolute pe context job13 s13_7 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(255550003767082667/1000000000000000000),(3123083391741735651/1000000000000000000),(20826853063565041/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(233284059605242927/200000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_8 := job13.block.steps[8]'(by decide +kernel)
theorem s13_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_8 :=
  LocalHeight.absolute pe context job13 s13_8 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(34467834584949561/125000000000000000),(3123083391741735651/1000000000000000000),(4494503718179803/200000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1211627484531757543/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_9 := job13.block.steps[9]'(by decide +kernel)
theorem s13_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_9 :=
  LocalHeight.absolute pe context job13 s13_9 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(11901236176342003/40000000000000000),(3123083391741735651/1000000000000000000),(12124109443634207/500000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1258586775073217193/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_10 := job13.block.steps[10]'(by decide +kernel)
theorem s13_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_10 :=
  LocalHeight.absolute pe context job13 s13_10 b013_41 (9921677700000000000000017189/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(30925002738727249/100000000000000000),(665976161650855011/500000000000000000),(321040762148807129/1000000000000000000),(3123083391741735651/1000000000000000000),(26164228848074061/1000000000000000000)⟩ ⟨(9921677700000000000000017189/32083029333333333333333388800),0,(1307366076299734411/1000000000000000000),(1000000),(5)⟩
    b013_41_check rfl (b013_41_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_11 := job13.block.steps[11]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000870741692, Lean charge ≤ 0.000870741692. -/
def b013_42 : PairBlock :=
  ⟨.square (9859979566666666666666683749/32083029333333333333333388800) (307326950464195567/1000000000000000000) (266389697998528449/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73947/500000), (325161426646003377/250000000000000000), (2612857784665541/1000000000000000000), 3, 56059947, (2041576753908181/12500000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9859979566666666666666683749/32083029333333333333333388800), 700, (435370846231291/500000000000000000)⟩

theorem b013_42_check : b013_42.check r 234 = true := by decide +kernel

theorem b013_42_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((307326950464195567/1000000000000000000):ℚ):ℝ)*ℓ + (((266389697998528449/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9859979566666666666666683749/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9859979566666666666666683749/32083029333333333333333388800) (3016/25) (332987122498160561498290375443/250000000000000000000000000000) (4292500613146167236541519/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9859979566666666666666683749/32083029333333333333333388800) (3016/25) (332987122498160561498290375443/250000000000000000000000000000) (4292500613146167236541519/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_11 :=
  LocalHeight.absolute pe context job13 s13_11 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(33964767550863877/250000000000000000),(1570977027866565451/500000000000000000),(2801607950381341/250000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(170094956873910541/200000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_12 := job13.block.steps[12]'(by decide +kernel)
theorem s13_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_12 :=
  LocalHeight.absolute pe context job13 s13_12 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(146594181635177587/1000000000000000000),(1570977027866565451/500000000000000000),(6045962542415721/500000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(883436806944361901/1000000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_13 := job13.block.steps[13]'(by decide +kernel)
theorem s13_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_13 :=
  LocalHeight.absolute pe context job13 s13_13 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(7908877212653283/50000000000000000),(1570977027866565451/500000000000000000),(13047386969086259/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(229419086317355173/250000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_14 := job13.block.steps[14]'(by decide +kernel)
theorem s13_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_14 :=
  LocalHeight.absolute pe context job13 s13_14 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(42669045979254897/250000000000000000),(1570977027866565451/500000000000000000),(879896633118773/62500000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(95324291228006039/100000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_15 := job13.block.steps[15]'(by decide +kernel)
theorem s13_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_15 :=
  LocalHeight.absolute pe context job13 s13_15 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(46040605659345537/250000000000000000),(1570977027866565451/500000000000000000),(15190768099611373/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(495093969947211501/500000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_16 := job13.block.steps[16]'(by decide +kernel)
theorem s13_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_16 :=
  LocalHeight.absolute pe context job13 s13_16 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(99357148529167839/500000000000000000),(1570977027866565451/500000000000000000),(16391089786183827/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1028564853387864673/1000000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_17 := job13.block.steps[17]'(by decide +kernel)
theorem s13_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_17 :=
  LocalHeight.absolute pe context job13 s13_17 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(214416010008401923/1000000000000000000),(1570977027866565451/500000000000000000),(17686256719672597/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(534214574324951429/500000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_18 := job13.block.steps[18]'(by decide +kernel)
theorem s13_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_18 :=
  LocalHeight.absolute pe context job13 s13_18 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(115679208865446313/500000000000000000),(1570977027866565451/500000000000000000),(19083763241772287/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1109838472435426569/1000000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_19 := job13.block.steps[19]'(by decide +kernel)
theorem s13_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_19 :=
  LocalHeight.absolute pe context job13 s13_19 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(31204944451702067/125000000000000000),(1570977027866565451/500000000000000000),(20591695871005139/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1152852705726218949/1000000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_20 := job13.block.steps[20]'(by decide +kernel)
theorem s13_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_20 :=
  LocalHeight.absolute pe context job13 s13_20 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(67341301364980057/250000000000000000),(1570977027866565451/500000000000000000),(2221878009447533/100000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(598767025161669581/500000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_21 := job13.block.steps[21]'(by decide +kernel)
theorem s13_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_21 :=
  LocalHeight.absolute pe context job13 s13_21 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(36331188447939317/125000000000000000),(1570977027866565451/500000000000000000),(23974430856945029/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(38873347462361959/31250000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_22 := job13.block.steps[22]'(by decide +kernel)
theorem s13_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_22 :=
  LocalHeight.absolute pe context job13 s13_22 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(3136156212689063/10000000000000000),(1570977027866565451/500000000000000000),(1034752281575269/40000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(258431805582818441/200000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_23 := job13.block.steps[23]'(by decide +kernel)
theorem s13_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_23 :=
  LocalHeight.absolute pe context job13 s13_23 b013_42 (9859979566666666666666683749/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(307326950464195567/1000000000000000000),(266389697998528449/200000000000000000),(33839643741911743/100000000000000000),(1570977027866565451/500000000000000000),(27912870242210977/1000000000000000000)⟩ ⟨(9859979566666666666666683749/32083029333333333333333388800),0,(1342239495708232519/1000000000000000000),(1000000),(5)⟩
    b013_42_check rfl (b013_42_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_24 := job13.block.steps[24]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000253420352, Lean charge ≤ 0.000253420352. -/
def b013_43 : PairBlock :=
  ⟨.square (9798281433333333333333350309/32083029333333333333333388800) (76350968385279661/250000000000000000) (166493043559660271/125000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(69523387761/200000000000), (358423022149/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (29771/200000), (325458569886072339/250000000000000000), (2513810037975887/1000000000000000000), 3, 62950999, (8166297473516193/50000000000000000), 20, [((69523387761/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (9798281433333333333333350309/32083029333333333333333388800), 700, (63355088071647/250000000000000000)⟩

theorem b013_43_check : b013_43.check r 234 = true := by decide +kernel

theorem b013_43_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((76350968385279661/250000000000000000):ℚ):ℝ)*ℓ + (((166493043559660271/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ)) (Real.exp (((9798281433333333333333350309/32083029333333333333333388800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9798281433333333333333350309/32083029333333333333333388800) (3016/25) (166493043559660271049483754419/125000000000000000000000000000) (2318813446576316838748527/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9798281433333333333333350309/32083029333333333333333388800) (3016/25) (166493043559660271049483754419/125000000000000000000000000000) (2318813446576316838748527/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_24 :=
  LocalHeight.absolute pe context job13 s13_24 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(143203701113235527/1000000000000000000),(3161054176449295313/1000000000000000000),(11956267162333787/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(873160828002882851/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_25 := job13.block.steps[25]'(by decide +kernel)
theorem s13_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_25 :=
  LocalHeight.absolute pe context job13 s13_25 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(30903831949365703/200000000000000000),(3161054176449295313/1000000000000000000),(12901009829149331/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(453501049070831079/500000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_26 := job13.block.steps[26]'(by decide +kernel)
theorem s13_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_26 :=
  LocalHeight.absolute pe context job13 s13_26 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(20841090823122559/125000000000000000),(3161054176449295313/1000000000000000000),(13920402777226031/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(942154961205682101/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_27 := job13.block.steps[27]'(by decide +kernel)
theorem s13_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_27 :=
  LocalHeight.absolute pe context job13 s13_27 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(44975762737442231/250000000000000000),(3161054176449295313/1000000000000000000),(7510172306138749/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(978670250866211121/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_28 := job13.block.steps[28]'(by decide +kernel)
theorem s13_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_28 :=
  LocalHeight.absolute pe context job13 s13_28 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(97059182313549559/500000000000000000),(3161054176449295313/1000000000000000000),(16207200027335123/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1016600770965357181/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_29 := job13.block.steps[29]'(by decide +kernel)
theorem s13_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_29 :=
  LocalHeight.absolute pe context job13 s13_29 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(41891384594717799/200000000000000000),(3161054176449295313/1000000000000000000),(8743918315673821/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1056001371874375947/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_30 := job13.block.steps[30]'(by decide +kernel)
theorem s13_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_30 :=
  LocalHeight.absolute pe context job13 s13_30 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(113003740439093391/500000000000000000),(3161054176449295313/1000000000000000000),(18869664687848601/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1096929029811413307/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_31 := job13.block.steps[31]'(by decide +kernel)
theorem s13_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_31 :=
  LocalHeight.absolute pe context job13 s13_31 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(243865806332620979/1000000000000000000),(3161054176449295313/1000000000000000000),(20360679993635183/1000000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1139442929233381623/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_32 := job13.block.steps[32]'(by decide +kernel)
theorem s13_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_32 :=
  LocalHeight.absolute pe context job13 s13_32 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(263135234582401953/1000000000000000000),(3161054176449295313/1000000000000000000),(2746188768196397/125000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1183604548421114527/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_33 := job13.block.steps[33]'(by decide +kernel)
theorem s13_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_33 :=
  LocalHeight.absolute pe context job13 s13_33 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(283927266064909237/1000000000000000000),(3161054176449295313/1000000000000000000),(11852732231615933/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1229477748381562803/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_34 := job13.block.steps[34]'(by decide +kernel)
theorem s13_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_34 :=
  LocalHeight.absolute pe context job13 s13_34 b013_43 (9798281433333333333333350309/32083029333333333333333388800) (1000273763414840269/1000000000000000000) ⟨(76350968385279661/250000000000000000),(166493043559660271/125000000000000000),(305284695780472599/1000000000000000000),(3161054176449295313/1000000000000000000),(12744312315073849/500000000000000000)⟩ ⟨(9798281433333333333333350309/32083029333333333333333388800),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b013_43_check rfl (b013_43_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.00110453531, Lean charge ≤ 0.00110453531. -/
def b014_44 : PairBlock :=
  ⟨.square (14668771233333333333333358751/48124544000000000000000083200) (304808524177046401/1000000000000000000) (1331943000048202327/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (23/160), (161870014573710033/125000000000000000), (1543328475429989/500000000000000000), 3, 34004383, (816636355431173/5000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14668771233333333333333358751/48124544000000000000000083200), 700, (276133827787167/250000000000000000)⟩

theorem b014_44_check : b014_44.check r 234 = true := by decide +kernel

theorem b014_44_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((304808524177046401/1000000000000000000):ℚ):ℝ)*ℓ + (((1331943000048202327/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14668771233333333333333358751/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14668771233333333333333358751/48124544000000000000000083200) (3016/25) (166492875006025290997370420391/125000000000000000000000000000) (2374997991569667543193203/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14668771233333333333333358751/48124544000000000000000083200) (3016/25) (166492875006025290997370420391/125000000000000000000000000000) (2374997991569667543193203/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_0 :=
  LocalHeight.absolute pe context job14 s14_0 b014_44 (14668771233333333333333358751/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331943000048202327/1000000000000000000),(114646384868514213/500000000000000000),(197938399489489421/62500000000000000),(4804049180648569/250000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(55243642648631341/50000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  LocalHeight.absolute pe context job14 s14_1 b014_44 (14668771233333333333333358751/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331943000048202327/1000000000000000000),(123705343648112079/500000000000000000),(197938399489489421/62500000000000000),(10367296892547263/500000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(573847316374703483/500000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  LocalHeight.absolute pe context job14 s14_2 b014_44 (14668771233333333333333358751/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(304808524177046401/1000000000000000000),(1331943000048202327/1000000000000000000),(133480109858223971/500000000000000000),(197938399489489421/62500000000000000),(22372969304970713/1000000000000000000)⟩ ⟨(14668771233333333333333358751/48124544000000000000000083200),0,(1192176064872896083/1000000000000000000),(1000000),(5)⟩
    b014_44_check rfl (b014_44_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000646801863, Lean charge ≤ 0.000646801863. -/
def b014_45 : PairBlock :=
  ⟨.square (14622497633333333333333358671/48124544000000000000000083200) (303846985715507939/1000000000000000000) (1331940752884881543/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144231/1000000), (323917420050605571/250000000000000000), (3027526649798143/1000000000000000000), 3, 36035958, (6533084362071141/40000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14622497633333333333333358671/48124544000000000000000083200), 700, (323400931296673/500000000000000000)⟩

theorem b014_45_check : b014_45.check r 234 = true := by decide +kernel

theorem b014_45_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((303846985715507939/1000000000000000000):ℚ):ℝ)*ℓ + (((1331940752884881543/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14622497633333333333333358671/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14622497633333333333333358671/48124544000000000000000083200) (3016/25) (332985188221220385961849903707/250000000000000000000000000000) (4937259593204679383365431/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14622497633333333333333358671/48124544000000000000000083200) (3016/25) (332985188221220385961849903707/250000000000000000000000000000) (4937259593204679383365431/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  LocalHeight.absolute pe context job14 s14_3 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(180395138257659231/1000000000000000000),(63533764964135163/20000000000000000),(1901342011408027/125000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(980007811105043761/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  LocalHeight.absolute pe context job14 s14_4 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(194649334963383683/1000000000000000000),(63533764964135163/20000000000000000),(3282527115824209/200000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(508995085647931573/500000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_5 := job14.block.steps[5]'(by decide +kernel)
theorem s14_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_5 :=
  LocalHeight.absolute pe context job14 s14_5 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(52507462184999981/250000000000000000),(63533764964135163/20000000000000000),(17709504986266667/1000000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(211488924294686633/200000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_6 := job14.block.steps[6]'(by decide +kernel)
theorem s14_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_6 :=
  LocalHeight.absolute pe context job14 s14_6 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(113312838623480129/500000000000000000),(63533764964135163/20000000000000000),(9554424252786577/500000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1098428215725972781/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_7 := job14.block.steps[7]'(by decide +kernel)
theorem s14_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_7 :=
  LocalHeight.absolute pe context job14 s14_7 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(244532850429378541/1000000000000000000),(63533764964135163/20000000000000000),(2061876328514601/100000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(570500109699246771/500000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_8 := job14.block.steps[8]'(by decide +kernel)
theorem s14_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_8 :=
  LocalHeight.absolute pe context job14 s14_8 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(131927493092398179/500000000000000000),(63533764964135163/20000000000000000),(11123993140792697/500000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(9481777558359397/8000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_9 := job14.block.steps[9]'(by decide +kernel)
theorem s14_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_9 :=
  LocalHeight.absolute pe context job14 s14_9 b014_45 (14622497633333333333333358671/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(303846985715507939/1000000000000000000),(1331940752884881543/1000000000000000000),(56940777987361073/200000000000000000),(63533764964135163/20000000000000000),(6001486203857289/250000000000000000)⟩ ⟨(14622497633333333333333358671/48124544000000000000000083200),0,(1231158090201812401/1000000000000000000),(1000000),(5)⟩
    b014_45_check rfl (b014_45_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_10 := job14.block.steps[10]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 0.000346853869, Lean charge ≤ 0.000346853869. -/
def b014_46 : PairBlock :=
  ⟨.square (14576224033333333333333358591/48124544000000000000000083200) (151442723626984739/500000000000000000) (266387683425900711/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (144711/1000000), (324091054470245787/250000000000000000), (2969648509918071/1000000000000000000), 3, 38184301, (81663478230541129/500000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14576224033333333333333358591/48124544000000000000000083200), 700, (1354897927011/3906250000000000)⟩

theorem b014_46_check : b014_46.check r 234 = true := by decide +kernel

theorem b014_46_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((151442723626984739/500000000000000000):ℚ):ℝ)*ℓ + (((266387683425900711/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14576224033333333333333358591/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14576224033333333333333358591/48124544000000000000000083200) (3016/25) (166492302141187944479908140651/125000000000000000000000000000) (2565952937351840030619783/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14576224033333333333333358591/48124544000000000000000083200) (3016/25) (166492302141187944479908140651/125000000000000000000000000000) (2565952937351840030619783/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_10 :=
  LocalHeight.absolute pe context job14 s14_10 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(24048151088856339/125000000000000000),(3186421391925689709/1000000000000000000),(1632125346853879/100000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(506026156980252749/500000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_11 := job14.block.steps[11]'(by decide +kernel)
theorem s14_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_11 :=
  LocalHeight.absolute pe context job14 s14_11 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(6487088096935053/31250000000000000),(3186421391925689709/1000000000000000000),(17610902178983799/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(262819157351236563/250000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_12 := job14.block.steps[12]'(by decide +kernel)
theorem s14_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_12 :=
  LocalHeight.absolute pe context job14 s14_12 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(223989607899744507/1000000000000000000),(3186421391925689709/1000000000000000000),(19002454447238169/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(136502646193267033/125000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_13 := job14.block.steps[13]'(by decide +kernel)
theorem s14_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_13 :=
  LocalHeight.absolute pe context job14 s14_13 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(241688488046285763/1000000000000000000),(3186421391925689709/1000000000000000000),(10251981169093003/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(283586213509737071/250000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_14 := job14.block.steps[14]'(by decide +kernel)
theorem s14_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_14 :=
  LocalHeight.absolute pe context job14 s14_14 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(260785872174234227/1000000000000000000),(3186421391925689709/1000000000000000000),(22124114162886637/1000000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(117830888609919033/100000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_15 := job14.block.steps[15]'(by decide +kernel)
theorem s14_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_15 :=
  LocalHeight.absolute pe context job14 s14_15 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(281392265206490009/1000000000000000000),(3186421391925689709/1000000000000000000),(4774456950507111/200000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(244795368201607391/200000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_16 := job14.block.steps[16]'(by decide +kernel)
theorem s14_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_16 :=
  LocalHeight.absolute pe context job14 s14_16 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(303626903780805307/1000000000000000000),(3186421391925689709/1000000000000000000),(12879294852449493/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(79463422377915287/62500000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_17 := job14.block.steps[17]'(by decide +kernel)
theorem s14_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_17 :=
  LocalHeight.absolute pe context job14 s14_17 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(32761844619953739/100000000000000000),(3186421391925689709/1000000000000000000),(13896971958556563/500000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(1320691235993895307/1000000000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_18 := job14.block.steps[18]'(by decide +kernel)
theorem s14_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_18 :=
  LocalHeight.absolute pe context job14 s14_18 b014_46 (14576224033333333333333358591/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(151442723626984739/500000000000000000),(266387683425900711/200000000000000000),(176752858448416277/500000000000000000),(3186421391925689709/1000000000000000000),(7497531185885427/250000000000000000)⟩ ⟨(14576224033333333333333358591/48124544000000000000000083200),0,(85742345770335367/62500000000000000),(1000000),(5)⟩
    b014_46_check rfl (b014_46_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_19 := job14.block.steps[19]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 4.87277412e-05, Lean charge ≤ 4.87277412e-05. -/
def b014_47 : PairBlock :=
  ⟨.square (14483676833333333333333358431/48124544000000000000000083200) (60192474066178511/200000000000000000) (1331933465734286169/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (145673/1000000), (162214558929218913/125000000000000000), (1428480356927029/500000000000000000), 3, 42883200, (163326676002171747/1000000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14483676833333333333333358431/48124544000000000000000083200), 700, (48727741196457/1000000000000000000)⟩

theorem b014_47_check : b014_47.check r 234 = true := by decide +kernel

theorem b014_47_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((60192474066178511/200000000000000000):ℚ):ℝ)*ℓ + (((1331933465734286169/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14483676833333333333333358431/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14483676833333333333333358431/48124544000000000000000083200) (3016/25) (332983366433571542498008745337/250000000000000000000000000000) (5544522142819167330418221/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14483676833333333333333358431/48124544000000000000000083200) (3016/25) (332983366433571542498008745337/250000000000000000000000000000) (5544522142819167330418221/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_19 :=
  LocalHeight.absolute pe context job14 s14_19 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(74798847485523407/500000000000000000),(160303386806330827/50000000000000000),(642412669301593/50000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(446220561186702491/500000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_20 := job14.block.steps[20]'(by decide +kernel)
theorem s14_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_20 :=
  LocalHeight.absolute pe context job14 s14_20 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(80709192385712893/500000000000000000),(160303386806330827/50000000000000000),(2772695540674817/200000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(463514821382886009/500000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_21 := job14.block.steps[21]'(by decide +kernel)
theorem s14_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_21 :=
  LocalHeight.absolute pe context job14 s14_21 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(87086552193397533/500000000000000000),(160303386806330827/50000000000000000),(7479460758491061/500000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(120369839676502113/125000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_22 := job14.block.steps[22]'(by decide +kernel)
theorem s14_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_22 :=
  LocalHeight.absolute pe context job14 s14_22 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(734123662523853/3906250000000000),(160303386806330827/50000000000000000),(16140923492578623/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(250070075610864329/250000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_23 := job14.block.steps[23]'(by decide +kernel)
theorem s14_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_23 :=
  LocalHeight.absolute pe context job14 s14_23 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(101392839968572719/500000000000000000),(160303386806330827/50000000000000000),(68032512325063/3906250000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(519524183832830369/500000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_24 := job14.block.steps[24]'(by decide +kernel)
theorem s14_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_24 :=
  LocalHeight.absolute pe context job14 s14_24 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(109404549704340569/500000000000000000),(160303386806330827/50000000000000000),(939625023272007/50000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(1079318974602823079/1000000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_25 := job14.block.steps[25]'(by decide +kernel)
theorem s14_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_25 :=
  LocalHeight.absolute pe context job14 s14_25 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(236098633783598431/1000000000000000000),(160303386806330827/50000000000000000),(20277418522623029/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(224230071513385801/200000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_26 := job14.block.steps[26]'(by decide +kernel)
theorem s14_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_26 :=
  LocalHeight.absolute pe context job14 s14_26 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(63688581765021159/250000000000000000),(160303386806330827/50000000000000000),(21879669642566929/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(23292060157378521/20000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_27 := job14.block.steps[27]'(by decide +kernel)
theorem s14_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_27 :=
  LocalHeight.absolute pe context job14 s14_27 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(17180258022829647/62500000000000000),(160303386806330827/50000000000000000),(23608525075998629/1000000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(1209739761293688169/1000000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_28 := job14.block.steps[28]'(by decide +kernel)
theorem s14_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_28 :=
  LocalHeight.absolute pe context job14 s14_28 b014_47 (14483676833333333333333358431/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(60192474066178511/200000000000000000),(1331933465734286169/1000000000000000000),(148302258295528879/500000000000000000),(160303386806330827/50000000000000000),(12736994327823547/500000000000000000)⟩ ⟨(14483676833333333333333358431/48124544000000000000000083200),0,(314156472241316019/250000000000000000),(1000000),(5)⟩
    b014_47_check rfl (b014_47_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_29 := job14.block.steps[29]'(by decide +kernel)
/-- plan block 14 (absolute), plan cells all; engine pair fee 2.94633168e-06, Lean charge ≤ 2.94633168e-06. -/
def b014_48 : PairBlock :=
  ⟨.square (14437403233333333333333358351/48124544000000000000000083200) (300000831869354093/1000000000000000000) (166491355336329797/125000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(89605755537/250000000000), (369229105493/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (73077/500000), (324593308064691513/250000000000000000), (2802230645102829/1000000000000000000), 3, 45445236, (6533061900660411/40000000000000000), 20, [((89605755537/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (14437403233333333333333358351/48124544000000000000000083200), 700, (2946331682779/1000000000000000000)⟩

theorem b014_48_check : b014_48.check r 234 = true := by decide +kernel

theorem b014_48_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((300000831869354093/1000000000000000000):ℚ):ℝ)*ℓ + (((166491355336329797/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ)) (Real.exp (((14437403233333333333333358351/48124544000000000000000083200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (14437403233333333333333358351/48124544000000000000000083200) (3016/25) (66596542134531918820437718677/50000000000000000000000000000) (1152621822693726520760441/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (14437403233333333333333358351/48124544000000000000000083200) (3016/25) (66596542134531918820437718677/50000000000000000000000000000) (1152621822693726520760441/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s14_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_29 :=
  LocalHeight.absolute pe context job14 s14_29 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(200426913175009779/1000000000000000000),(3215982050982424327/1000000000000000000),(3464066796470729/200000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(206597535902396261/200000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_30 := job14.block.steps[30]'(by decide +kernel)
theorem s14_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_30 :=
  LocalHeight.absolute pe context job14 s14_30 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(216263951096936401/1000000000000000000),(3215982050982424327/1000000000000000000),(4672231640457873/250000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1073023391137240249/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_31 := job14.block.steps[31]'(by decide +kernel)
theorem s14_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_31 :=
  LocalHeight.absolute pe context job14 s14_31 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(46670475340024971/200000000000000000),(3215982050982424327/1000000000000000000),(20165660569211949/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1114610774904511709/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_32 := job14.block.steps[32]'(by decide +kernel)
theorem s14_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_32 :=
  LocalHeight.absolute pe context job14 s14_32 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(3147388378610847/12500000000000000),(3215982050982424327/1000000000000000000),(10879540482094387/500000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(578904984641820329/500000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_33 := job14.block.steps[33]'(by decide +kernel)
theorem s14_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_33 :=
  LocalHeight.absolute pe context job14 s14_33 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(271686725345358881/1000000000000000000),(3215982050982424327/1000000000000000000),(23478407899465327/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(300670860885816197/250000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_34 := job14.block.steps[34]'(by decide +kernel)
theorem s14_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_34 :=
  LocalHeight.absolute pe context job14 s14_34 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(293154465899849419/1000000000000000000),(3215982050982424327/1000000000000000000),(12666795036079483/500000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1249296088086052933/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s14_35 := job14.block.steps[35]'(by decide +kernel)
theorem s14_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_35 :=
  LocalHeight.absolute pe context job14 s14_35 b014_48 (14437403233333333333333358351/48124544000000000000000083200) (1000273763414840269/1000000000000000000) ⟨(300000831869354093/1000000000000000000),(166491355336329797/125000000000000000),(305284695780472599/1000000000000000000),(3215982050982424327/1000000000000000000),(26381850654966343/1000000000000000000)⟩ ⟨(14437403233333333333333358351/48124544000000000000000083200),0,(1274880972614058617/1000000000000000000),(1000000),(5)⟩
    b014_48_check rfl (b014_48_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.000231833296, Lean charge ≤ 0.000231833296. -/
def b015_49 : PairBlock :=
  ⟨.square (28817504633333333333333383277/96249088000000000000000166400) (5988109650105637/20000000000000000) (266385833403624709/200000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (17631/125000), (40334647049524383/31250000000000000), (430117650158539/125000000000000000), 3, 24545294, (163328378709862641/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28817504633333333333333383277/96249088000000000000000166400), 700, (231833295724413/1000000000000000000)⟩

theorem b015_49_check : b015_49.check r 234 = true := by decide +kernel

theorem b015_49_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((5988109650105637/20000000000000000):ℚ):ℝ)*ℓ + (((266385833403624709/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28817504633333333333333383277/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28817504633333333333333383277/96249088000000000000000166400) (3016/25) (166491145877265443244059866431/125000000000000000000000000000) (2951374244852251980044523/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28817504633333333333333383277/96249088000000000000000166400) (3016/25) (166491145877265443244059866431/125000000000000000000000000000) (2951374244852251980044523/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_0 :=
  LocalHeight.absolute pe context job15 s15_0 b015_49 (28817504633333333333333383277/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(5988109650105637/20000000000000000),(266385833403624709/200000000000000000),(59186108099590569/250000000000000000),(3222151430722141757/1000000000000000000),(20537338204699969/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(561341323528697759/500000000000000000),(1000000),(5)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  LocalHeight.absolute pe context job15 s15_1 b015_49 (28817504633333333333333383277/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(5988109650105637/20000000000000000),(266385833403624709/200000000000000000),(255451154436355237/1000000000000000000),(3222151430722141757/1000000000000000000),(22160127274345829/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1166194684611906277/1000000000000000000),(1000000),(5)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  LocalHeight.absolute pe context job15 s15_2 b015_49 (28817504633333333333333383277/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(5988109650105637/20000000000000000),(266385833403624709/200000000000000000),(275636016618391357/1000000000000000000),(3222151430722141757/1000000000000000000),(23911143494867523/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1211393126972893359/1000000000000000000),(1000000),(5)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  LocalHeight.absolute pe context job15 s15_3 b015_49 (28817504633333333333333383277/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(5988109650105637/20000000000000000),(266385833403624709/200000000000000000),(297415816440097849/1000000000000000000),(3222151430722141757/1000000000000000000),(25800518929962843/1000000000000000000)⟩ ⟨(28817504633333333333333383277/96249088000000000000000166400),0,(1258343334471224829/1000000000000000000),(1000000),(5)⟩
    b015_49_check rfl (b015_49_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 8.75544914e-05, Lean charge ≤ 8.75544914e-05. -/
def b015_50 : PairBlock :=
  ⟨.square (28724957433333333333333383117/96249088000000000000000166400) (298443944043743389/1000000000000000000) (133192637450209933/100000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (141529/1000000), (322874928098836053/250000000000000000), (3375023967054649/1000000000000000000), 3, 26011740, (163328154231310377/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28724957433333333333333383117/96249088000000000000000166400), 700, (8755449137551/100000000000000000)⟩

theorem b015_50_check : b015_50.check r 234 = true := by decide +kernel

theorem b015_50_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((298443944043743389/1000000000000000000):ℚ):ℝ)*ℓ + (((133192637450209933/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28724957433333333333333383117/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28724957433333333333333383117/96249088000000000000000166400) (3016/25) (33298159362552483250576762461/25000000000000000000000000000) (613545815838916474412513/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28724957433333333333333383117/96249088000000000000000166400) (3016/25) (33298159362552483250576762461/25000000000000000000000000000) (613545815838916474412513/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  LocalHeight.absolute pe context job15 s15_4 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(100487569615639673/500000000000000000),(646433127626276673/200000000000000000),(3508578666073843/200000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1034399476024745749/1000000000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(216855496070338361/1000000000000000000),(646433127626276673/200000000000000000),(9464535887914831/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(1074489904931904209/1000000000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_6 := job15.block.steps[6]'(by decide +kernel)
theorem s15_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_6 :=
  LocalHeight.absolute pe context job15 s15_6 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(58497665875224657/250000000000000000),(646433127626276673/200000000000000000),(20424781223187769/1000000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(69758382916862151/62500000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_7 := job15.block.steps[7]'(by decide +kernel)
theorem s15_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_7 :=
  LocalHeight.absolute pe context job15 s15_7 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(126239896146860301/500000000000000000),(646433127626276673/200000000000000000),(11019338215721859/500000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(579696180950110661/500000000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_8 := job15.block.steps[8]'(by decide +kernel)
theorem s15_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_8 :=
  LocalHeight.absolute pe context job15 s15_8 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(34053733471098241/125000000000000000),(646433127626276673/200000000000000000),(23780096028566781/1000000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(240865433053862589/200000000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_9 := job15.block.steps[9]'(by decide +kernel)
theorem s15_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_9 :=
  LocalHeight.absolute pe context job15 s15_9 b015_50 (28724957433333333333333383117/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(298443944043743389/1000000000000000000),(133192637450209933/100000000000000000),(293956328854141151/1000000000000000000),(646433127626276673/200000000000000000),(25659116548443879/1000000000000000000)⟩ ⟨(28724957433333333333333383117/96249088000000000000000166400),0,(250200703173244209/200000000000000000),(1000000),(5)⟩
    b015_50_check rfl (b015_50_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_10 := job15.block.steps[10]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 1.54481826e-05, Lean charge ≤ 1.54481826e-05. -/
def b015_51 : PairBlock :=
  ⟨.square (28632410233333333333333382957/96249088000000000000000166400) (297482405582204927/1000000000000000000) (1331923471894059517/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (14201/100000), (323068891522475259/250000000000000000), (3310369492508247/1000000000000000000), 3, 27565799, (81663971204001579/500000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (28632410233333333333333382957/96249088000000000000000166400), 700, (15448182562961/1000000000000000000)⟩

theorem b015_51_check : b015_51.check r 234 = true := by decide +kernel

theorem b015_51_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((297482405582204927/1000000000000000000):ℚ):ℝ)*ℓ + (((1331923471894059517/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ)) (Real.exp (((28632410233333333333333382957/96249088000000000000000166400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (28632410233333333333333382957/96249088000000000000000166400) (3016/25) (332980867973514879347003951013/250000000000000000000000000000) (6377342161706884332016329/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (28632410233333333333333382957/96249088000000000000000166400) (3016/25) (332980867973514879347003951013/250000000000000000000000000000) (6377342161706884332016329/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_10 :=
  LocalHeight.absolute pe context job15 s15_10 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(198637432354830953/1000000000000000000),(1621121147969744887/500000000000000000),(17447084656170167/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(514182952246855629/500000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_11 := job15.block.steps[11]'(by decide +kernel)
theorem s15_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_11 :=
  LocalHeight.absolute pe context job15 s15_11 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(214333071723236041/1000000000000000000),(1621121147969744887/500000000000000000),(18825692633261353/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(534111244526686867/500000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_12 := job15.block.steps[12]'(by decide +kernel)
theorem s15_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_12 :=
  LocalHeight.absolute pe context job15 s15_12 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(231268925950756711/1000000000000000000),(1621121147969744887/500000000000000000),(162505867361259/8000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(55481190164563809/50000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_13 := job15.block.steps[13]'(by decide +kernel)
theorem s15_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_13 :=
  LocalHeight.absolute pe context job15 s15_13 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(249542992504120399/1000000000000000000),(1621121147969744887/500000000000000000),(5479578627199693/250000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1152629716606796341/1000000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_14 := job15.block.steps[14]'(by decide +kernel)
theorem s15_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_14 :=
  LocalHeight.absolute pe context job15 s15_14 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(269261012269200347/1000000000000000000),(1621121147969744887/500000000000000000),(23650223525216441/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1197302418769686369/1000000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_15 := job15.block.steps[15]'(by decide +kernel)
theorem s15_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_15 :=
  LocalHeight.absolute pe context job15 s15_15 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(290537081409077561/1000000000000000000),(1621121147969744887/500000000000000000),(1594936373210191/62500000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1243706509851134939/1000000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_16 := job15.block.steps[16]'(by decide +kernel)
theorem s15_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_16 :=
  LocalHeight.absolute pe context job15 s15_16 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(62698862313799953/200000000000000000),(1621121147969744887/500000000000000000),(27535403213437193/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(1291909093640305659/1000000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_17 := job15.block.steps[17]'(by decide +kernel)
theorem s15_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_17 :=
  LocalHeight.absolute pe context job15 s15_17 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(33826554224844111/100000000000000000),(1621121147969744887/500000000000000000),(7427788763060807/250000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(134197987468143909/100000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_18 := job15.block.steps[18]'(by decide +kernel)
theorem s15_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_18 :=
  LocalHeight.absolute pe context job15 s15_18 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(182497054731162791/500000000000000000),(1621121147969744887/500000000000000000),(32058827237643561/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(139399125907184129/100000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_19 := job15.block.steps[19]'(by decide +kernel)
theorem s15_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_19 :=
  LocalHeight.absolute pe context job15 s15_19 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(393834675139188079/1000000000000000000),(1621121147969744887/500000000000000000),(34592004317768147/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(289603691833304041/200000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_20 := job15.block.steps[20]'(by decide +kernel)
theorem s15_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_20 :=
  LocalHeight.absolute pe context job15 s15_20 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(424954122055495003/1000000000000000000),(1621121147969744887/500000000000000000),(18662672122257661/500000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(376034900585220243/250000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_21 := job15.block.steps[21]'(by decide +kernel)
theorem s15_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_21 :=
  LocalHeight.absolute pe context job15 s15_21 b015_51 (28632410233333333333333382957/96249088000000000000000166400) (1000273763414840269/1000000000000000000) ⟨(297482405582204927/1000000000000000000),(1331923471894059517/1000000000000000000),(458532519484563627/1000000000000000000),(1621121147969744887/500000000000000000),(40274663190186031/1000000000000000000)⟩ ⟨(28632410233333333333333382957/96249088000000000000000166400),0,(390608960992189673/250000000000000000),(1000000),(5)⟩
    b015_51_check rfl (b015_51_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_22 := job15.block.steps[22]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b015_52 : PairBlock :=
  ⟨.square (2181136048717948717948721729/7403776000000000000000012800) (294597790197589543/1000000000000000000) (1331914059252926661/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(92307276373/250000000000), (95008797209/250000000000), (1000000000000000001/1000000000000000000), (21/50), (35863/250000), (64725678809981547/50000000000000000), (624773730006151/200000000000000000), 3, 32803614, (163327376294165143/1000000000000000000), 20, [((92307276373/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (2181136048717948717948721729/7403776000000000000000012800), 700, (0)⟩

theorem b015_52_check : b015_52.check r 234 = true := by decide +kernel

theorem b015_52_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((294597790197589543/1000000000000000000):ℚ):ℝ)*ℓ + (((1331914059252926661/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ)) (Real.exp (((2181136048717948717948721729/7403776000000000000000012800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (2181136048717948717948721729/7403776000000000000000012800) (3016/25) (332978514813231665405099018469/250000000000000000000000000000) (7161728922778198300327177/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (2181136048717948717948721729/7403776000000000000000012800) (3016/25) (332978514813231665405099018469/250000000000000000000000000000) (7161728922778198300327177/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s15_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_22 :=
  LocalHeight.absolute pe context job15 s15_22 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(30373995278794827/250000000000000000),(1636426436296962137/500000000000000000),(5436923435740743/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(160868684582852619/200000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_23 := job15.block.steps[23]'(by decide +kernel)
theorem s15_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_23 :=
  LocalHeight.absolute pe context job15 s15_23 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(131096171178490059/1000000000000000000),(1636426436296962137/500000000000000000),(11733060449802201/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(417758761509210909/500000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_24 := job15.block.steps[24]'(by decide +kernel)
theorem s15_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_24 :=
  LocalHeight.absolute pe context job15 s15_24 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(141454934886836183/1000000000000000000),(1636426436296962137/500000000000000000),(2532033219628313/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(867899844001397497/1000000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_25 := job15.block.steps[25]'(by decide +kernel)
theorem s15_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_25 :=
  LocalHeight.absolute pe context job15 s15_25 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(152632212092569291/1000000000000000000),(1636426436296962137/500000000000000000),(426891512870463/31250000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(36061488524929101/40000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_26 := job15.block.steps[26]'(by decide +kernel)
theorem s15_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_26 :=
  LocalHeight.absolute pe context job15 s15_26 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(164692678886800999/1000000000000000000),(1636426436296962137/500000000000000000),(1842491984746609/125000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(234119568134375377/250000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_27 := job15.block.steps[27]'(by decide +kernel)
theorem s15_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_27 :=
  LocalHeight.absolute pe context job15 s15_27 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(88853060920262421/500000000000000000),(1636426436296962137/500000000000000000),(3180926873929787/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(194554709926311267/200000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_28 := job15.block.steps[28]'(by decide +kernel)
theorem s15_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_28 :=
  LocalHeight.absolute pe context job15 s15_28 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(47936960454242663/250000000000000000),(1636426436296962137/500000000000000000),(17161363287219839/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(202095106018572073/200000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_29 := job15.block.steps[29]'(by decide +kernel)
theorem s15_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_29 :=
  LocalHeight.absolute pe context job15 s15_29 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(12931193105737961/62500000000000000),(1636426436296962137/500000000000000000),(9258697277504209/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1049638733807246193/1000000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_30 := job15.block.steps[30]'(by decide +kernel)
theorem s15_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_30 :=
  LocalHeight.absolute pe context job15 s15_30 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(111623768251220799/500000000000000000),(1636426436296962137/500000000000000000),(19980574699517629/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(272579948424686627/250000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_31 := job15.block.steps[31]'(by decide +kernel)
theorem s15_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_31 :=
  LocalHeight.absolute pe context job15 s15_31 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(240887780746879221/1000000000000000000),(1636426436296962137/500000000000000000),(21559370252497301/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(566288768812520679/500000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_32 := job15.block.steps[32]'(by decide +kernel)
theorem s15_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_32 :=
  LocalHeight.absolute pe context job15 s15_32 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(129960947883789819/500000000000000000),(1636426436296962137/500000000000000000),(11631458370801689/500000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(294118268361735941/250000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_33 := job15.block.steps[33]'(by decide +kernel)
theorem s15_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_33 :=
  LocalHeight.absolute pe context job15 s15_33 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(280460020387679159/1000000000000000000),(1636426436296962137/500000000000000000),(5020214310425749/200000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1222069877394940529/1000000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_34 := job15.block.steps[34]'(by decide +kernel)
theorem s15_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_34 :=
  LocalHeight.absolute pe context job15 s15_34 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(302620996217235547/1000000000000000000),(1636426436296962137/500000000000000000),(1354223548284213/50000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1269433885860572873/1000000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s15_35 := job15.block.steps[35]'(by decide +kernel)
theorem s15_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_35 :=
  LocalHeight.absolute pe context job15 s15_35 b015_52 (2181136048717948717948721729/7403776000000000000000012800) (1000273763414840269/1000000000000000000) ⟨(294597790197589543/1000000000000000000),(1331914059252926661/1000000000000000000),(76305908947422679/250000000000000000),(1636426436296962137/500000000000000000),(27317406276900079/1000000000000000000)⟩ ⟨(2181136048717948717948721729/7403776000000000000000012800),0,(1274880972614058617/1000000000000000000),(1000000),(4)⟩
    b015_52_check rfl (b015_52_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 16 (absolute), plan cells all; engine pair fee 8.20473306e-08, Lean charge ≤ 8.20473306e-08. -/
def b016_53 : PairBlock :=
  ⟨.square (786040744444444444444445807/2673585777777777777777782400) (2940024408335173/10000000000000000) (53276479076796893/40000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(76007037767/200000000000), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (138347/1000000), (160746396464017443/125000000000000000), (1917867845327519/500000000000000000), 3, 17719602, (163329912520229093/1000000000000000000), 20, [((76007037767/400000000000), (-346573590279972143/500000000000000000))]⟩,
   (786040744444444444444445807/2673585777777777777777782400), 700, (1025591633/12500000000000000)⟩

theorem b016_53_check : b016_53.check r 234 = true := by decide +kernel

theorem b016_53_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((2940024408335173/10000000000000000):ℚ):ℝ)*ℓ + (((53276479076796893/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((786040744444444444444445807/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (786040744444444444444445807/2673585777777777777777782400) (3016/25) (166488997114990290693090233739/125000000000000000000000000000) (3667628336569768969922087/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (786040744444444444444445807/2673585777777777777777782400) (3016/25) (166488997114990290693090233739/125000000000000000000000000000) (3667628336569768969922087/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_0 :=
  LocalHeight.absolute pe context job16 s16_0 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(24438937254925567/100000000000000000),(655848526121623859/200000000000000000),(21958225009866743/1000000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(570389761415844687/500000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_1 := job16.block.steps[1]'(by decide +kernel)
theorem s16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_1 :=
  LocalHeight.absolute pe context job16 s16_1 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(263700171181367699/1000000000000000000),(655848526121623859/200000000000000000),(11846643807667661/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1184992944646814017/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_2 := job16.block.steps[2]'(by decide +kernel)
theorem s16_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_2 :=
  LocalHeight.absolute pe context job16 s16_2 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(284536841989999277/1000000000000000000),(655848526121623859/200000000000000000),(1597840552261039/62500000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1230919954959521251/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_3 := job16.block.steps[3]'(by decide +kernel)
theorem s16_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_3 :=
  LocalHeight.absolute pe context job16 s16_3 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(153509977045024959/500000000000000000),(655848526121623859/200000000000000000),(13792770864186267/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1278626967664472421/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_4 := job16.block.steps[4]'(by decide +kernel)
theorem s16_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_4 :=
  LocalHeight.absolute pe context job16 s16_4 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(331279603548736213/1000000000000000000),(655848526121623859/200000000000000000),(14882627669164483/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1328182970673025597/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_5 := job16.block.steps[5]'(by decide +kernel)
theorem s16_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_5 :=
  LocalHeight.absolute pe context job16 s16_5 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(71491233234448953/200000000000000000),(655848526121623859/200000000000000000),(16058601170131719/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(137965962567491933/100000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_6 := job16.block.steps[6]'(by decide +kernel)
theorem s16_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_6 :=
  LocalHeight.absolute pe context job16 s16_6 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(48212638721871179/125000000000000000),(655848526121623859/200000000000000000),(17327496009031933/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(1433131371766439979/1000000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_7 := job16.block.steps[7]'(by decide +kernel)
theorem s16_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_7 :=
  LocalHeight.absolute pe context job16 s16_7 b016_53 (786040744444444444444445807/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(2940024408335173/10000000000000000),(53276479076796893/40000000000000000),(416177870631440053/1000000000000000000),(655848526121623859/200000000000000000),(18696654506960077/500000000000000000)⟩ ⟨(786040744444444444444445807/2673585777777777777777782400),0,(744337766547463511/500000000000000000),(1000000),(4)⟩
    b016_53_check rfl (b016_53_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_8 := job16.block.steps[8]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_54 : PairBlock :=
  ⟨.square (1519/5200) (58423076923076923/200000000000000000) (332976259332324061/250000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(153/400), (77/200), (1000000000000000001/1000000000000000000), (21/50), (142211/1000000), (80787209984641917/62500000000000000), (820930005119361/250000000000000000), 3, 28242402, (1306622859750989/8000000000000000), 20, [((153/800), (-346573590279972143/500000000000000000))]⟩,
   (1519/5200), 700, (0)⟩

theorem b016_54_check : b016_54.check r 234 = true := by decide +kernel

theorem b016_54_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58423076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((332976259332324061/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1519/5200):ℚ)*ℓ)) (Real.exp (((1519/5200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1519/5200) (3016/25) (166488129666162030501543684447/125000000000000000000000000000) (3956777945989832818771851/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1519/5200) (3016/25) (166488129666162030501543684447/125000000000000000000000000000) (3956777945989832818771851/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_8 :=
  LocalHeight.absolute pe context job16 s16_8 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(35846890525279127/200000000000000000),(1649830967940507679/500000000000000000),(1019075933749471/62500000000000000)⟩ ⟨(1519/5200),0,(488473839756835423/500000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_9 := job16.block.steps[9]'(by decide +kernel)
theorem s16_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_9 :=
  LocalHeight.absolute pe context job16 s16_9 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(19339693598850487/100000000000000000),(1649830967940507679/500000000000000000),(703743853666661/40000000000000000)⟩ ⟨(1519/5200),0,(31712857423994877/31250000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_10 := job16.block.steps[10]'(by decide +kernel)
theorem s16_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_10 :=
  LocalHeight.absolute pe context job16 s16_10 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(104339244775961251/500000000000000000),(1649830967940507679/500000000000000000),(18983781162817497/1000000000000000000)⟩ ⟨(1519/5200),0,(210828537784369037/200000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_11 := job16.block.steps[11]'(by decide +kernel)
theorem s16_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_11 :=
  LocalHeight.absolute pe context job16 s16_11 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(1801340306829273/8000000000000000),(1649830967940507679/500000000000000000),(20483813555745569/1000000000000000000)⟩ ⟨(1519/5200),0,(273749577377299143/250000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_12 := job16.block.steps[12]'(by decide +kernel)
theorem s16_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_12 :=
  LocalHeight.absolute pe context job16 s16_12 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(242959494469752179/1000000000000000000),(1649830967940507679/500000000000000000),(4420474658740457/200000000000000000)⟩ ⟨(1519/5200),0,(1137437379615402769/1000000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_13 := job16.block.steps[13]'(by decide +kernel)
theorem s16_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_13 :=
  LocalHeight.absolute pe context job16 s16_13 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(52431461821360071/200000000000000000),(1649830967940507679/500000000000000000),(23848825995447459/1000000000000000000)⟩ ⟨(1519/5200),0,(236304253862501131/200000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_14 := job16.block.steps[14]'(by decide +kernel)
theorem s16_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_14 :=
  LocalHeight.absolute pe context job16 s16_14 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(282872068317851773/1000000000000000000),(1649830967940507679/500000000000000000),(25733277318376997/1000000000000000000)⟩ ⟨(1519/5200),0,(306828431801198581/250000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_15 := job16.block.steps[15]'(by decide +kernel)
theorem s16_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_15 :=
  LocalHeight.absolute pe context job16 s16_15 b016_54 (1519/5200) (1000273763414840269/1000000000000000000) ⟨(58423076923076923/200000000000000000),(332976259332324061/250000000000000000),(76305908947422679/250000000000000000),(1649830967940507679/500000000000000000),(3470828929225409/125000000000000000)⟩ ⟨(1519/5200),0,(1274880972614058617/1000000000000000000),(1000000),(4)⟩
    b016_54_check rfl (b016_54_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_16 := job16.block.steps[16]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_55 : PairBlock :=
  ⟨.square (121/416) (58173076923076923/200000000000000000) (665950070931884167/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(77/200), (31/80), (1000000000000000001/1000000000000000000), (21/50), (70793/500000), (80724527451351261/62500000000000000), (841824182882913/250000000000000000), 3, 26191226, (20416016060353339/125000000000000000), 20, [((77/400), (-346573590279972143/500000000000000000))]⟩,
   (121/416), 700, (0)⟩

theorem b016_55_check : b016_55.check r 234 = true := by decide +kernel

theorem b016_55_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((58173076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665950070931884167/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((121/416):ℚ)*ℓ)) (Real.exp (((121/416):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (121/416) (3016/25) (166487517732971041824054774123/125000000000000000000000000000) (4160755676319391981741959/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (121/416) (3016/25) (166487517732971041824054774123/125000000000000000000000000000) (4160755676319391981741959/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_16 :=
  LocalHeight.absolute pe context job16 s16_16 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(35846890525279127/200000000000000000),(662665691093435099/200000000000000000),(8220258986698861/500000000000000000)⟩ ⟨(121/416),0,(488473839756835423/500000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_17 := job16.block.steps[17]'(by decide +kernel)
theorem s16_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_17 :=
  LocalHeight.absolute pe context job16 s16_17 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(19339693598850487/100000000000000000),(662665691093435099/200000000000000000),(177395905504097/10000000000000000)⟩ ⟨(121/416),0,(31712857423994877/31250000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_18 := job16.block.steps[18]'(by decide +kernel)
theorem s16_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_18 :=
  LocalHeight.absolute pe context job16 s16_18 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(104339244775961251/500000000000000000),(662665691093435099/200000000000000000),(19141311326406359/1000000000000000000)⟩ ⟨(121/416),0,(210828537784369037/200000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_19 := job16.block.steps[19]'(by decide +kernel)
theorem s16_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_19 :=
  LocalHeight.absolute pe context job16 s16_19 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(1801340306829273/8000000000000000),(662665691093435099/200000000000000000),(645430975163401/31250000000000000)⟩ ⟨(121/416),0,(273749577377299143/250000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_20 := job16.block.steps[20]'(by decide +kernel)
theorem s16_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_20 :=
  LocalHeight.absolute pe context job16 s16_20 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(242959494469752179/1000000000000000000),(662665691093435099/200000000000000000),(4457156397228663/200000000000000000)⟩ ⟨(121/416),0,(1137437379615402769/1000000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_21 := job16.block.steps[21]'(by decide +kernel)
theorem s16_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_21 :=
  LocalHeight.absolute pe context job16 s16_21 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(52431461821360071/200000000000000000),(662665691093435099/200000000000000000),(751460218911549/31250000000000000)⟩ ⟨(121/416),0,(236304253862501131/200000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_22 := job16.block.steps[22]'(by decide +kernel)
theorem s16_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_22 :=
  LocalHeight.absolute pe context job16 s16_22 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(282872068317851773/1000000000000000000),(662665691093435099/200000000000000000),(6486703944477787/250000000000000000)⟩ ⟨(121/416),0,(306828431801198581/250000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_23 := job16.block.steps[23]'(by decide +kernel)
theorem s16_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_23 :=
  LocalHeight.absolute pe context job16 s16_23 b016_55 (121/416) (1000273763414840269/1000000000000000000) ⟨(58173076923076923/200000000000000000),(665950070931884167/500000000000000000),(76305908947422679/250000000000000000),(662665691093435099/200000000000000000),(6999260740018031/250000000000000000)⟩ ⟨(121/416),0,(1274880972614058617/1000000000000000000),(1000000),(4)⟩
    b016_55_check rfl (b016_55_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_24 := job16.block.steps[24]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_56 : PairBlock :=
  ⟨.square (753/2600) (57923076923076923/200000000000000000) (665947497014891413/500000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(31/80), (39/100), (1000000000000000001/1000000000000000000), (21/50), (140961/1000000), (322640998129430841/250000000000000000), (3453000623523053/1000000000000000000), 3, 24289022, (5104013147546329/31250000000000000), 20, [((31/160), (-346573590279972143/500000000000000000))]⟩,
   (753/2600), 700, (0)⟩

theorem b016_56_check : b016_56.check r 234 = true := by decide +kernel

theorem b016_56_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((57923076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((665947497014891413/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((753/2600):ℚ)*ℓ)) (Real.exp (((753/2600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (753/2600) (3016/25) (83243437126861426661566951569/62500000000000000000000000000) (2187624379524446144349477/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (753/2600) (3016/25) (83243437126861426661566951569/62500000000000000000000000000) (2187624379524446144349477/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_24 :=
  LocalHeight.absolute pe context job16 s16_24 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(35846890525279127/200000000000000000),(831777169164961903/250000000000000000),(16577512398032757/1000000000000000000)⟩ ⟨(753/2600),0,(488473839756835423/500000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_25 := job16.block.steps[25]'(by decide +kernel)
theorem s16_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_25 :=
  LocalHeight.absolute pe context job16 s16_25 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(19339693598850487/100000000000000000),(831777169164961903/250000000000000000),(8943704899118367/500000000000000000)⟩ ⟨(753/2600),0,(31712857423994877/31250000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_26 := job16.block.steps[26]'(by decide +kernel)
theorem s16_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_26 :=
  LocalHeight.absolute pe context job16 s16_26 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(104339244775961251/500000000000000000),(831777169164961903/250000000000000000),(19300810737322983/1000000000000000000)⟩ ⟨(753/2600),0,(210828537784369037/200000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_27 := job16.block.steps[27]'(by decide +kernel)
theorem s16_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_27 :=
  LocalHeight.absolute pe context job16 s16_27 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(1801340306829273/8000000000000000),(831777169164961903/250000000000000000),(20825893705117873/1000000000000000000)⟩ ⟨(753/2600),0,(273749577377299143/250000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_28 := job16.block.steps[28]'(by decide +kernel)
theorem s16_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_28 :=
  LocalHeight.absolute pe context job16 s16_28 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(242959494469752179/1000000000000000000),(831777169164961903/250000000000000000),(43889616068911/1953125000000000)⟩ ⟨(753/2600),0,(1137437379615402769/1000000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_29 := job16.block.steps[29]'(by decide +kernel)
theorem s16_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_29 :=
  LocalHeight.absolute pe context job16 s16_29 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(52431461821360071/200000000000000000),(831777169164961903/250000000000000000),(1515443870538841/62500000000000000)⟩ ⟨(753/2600),0,(236304253862501131/200000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_30 := job16.block.steps[30]'(by decide +kernel)
theorem s16_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_30 :=
  LocalHeight.absolute pe context job16 s16_30 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(282872068317851773/1000000000000000000),(831777169164961903/250000000000000000),(1635188976952361/62500000000000000)⟩ ⟨(753/2600),0,(306828431801198581/250000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_31 := job16.block.steps[31]'(by decide +kernel)
theorem s16_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_31 :=
  LocalHeight.absolute pe context job16 s16_31 b016_56 (753/2600) (1000273763414840269/1000000000000000000) ⟨(57923076923076923/200000000000000000),(665947497014891413/500000000000000000),(76305908947422679/250000000000000000),(831777169164961903/250000000000000000),(28230334806351147/1000000000000000000)⟩ ⟨(753/2600),0,(1274880972614058617/1000000000000000000),(1000000),(4)⟩
    b016_56_check rfl (b016_56_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_32 := job16.block.steps[32]'(by decide +kernel)
/-- plan block 16 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b016_57 : PairBlock :=
  ⟨.square (773186966666666666666668007/2673585777777777777777782400) (9037335891432031/31250000000000000) (1331893202727582949/1000000000000000000) (1000273763414840269/1000000000000000000),
   ⟨(39/100), (19542063609/50000000000), (1000000000000000001/1000000000000000000), (21/50), (140751/1000000), (161276574007095189/125000000000000000), (1741141997634937/500000000000000000), 3, 23681403, (163328523964452103/1000000000000000000), 20, [((39/200), (-346573590279972143/500000000000000000))]⟩,
   (773186966666666666666668007/2673585777777777777777782400), 700, (0)⟩

theorem b016_57_check : b016_57.check r 234 = true := by decide +kernel

theorem b016_57_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((9037335891432031/31250000000000000):ℚ):ℝ)*ℓ + (((1331893202727582949/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ)) (Real.exp (((773186966666666666666668007/2673585777777777777777782400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3016/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (773186966666666666666668007/2673585777777777777777782400) (3016/25) (332973300681895737496682791407/250000000000000000000000000000) (8899772701420834439069531/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (773186966666666666666668007/2673585777777777777777782400) (3016/25) (332973300681895737496682791407/250000000000000000000000000000) (8899772701420834439069531/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s16_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_32 :=
  LocalHeight.absolute pe context job16 s16_32 b016_57 (773186966666666666666668007/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331893202727582949/1000000000000000000),(53673791591401099/200000000000000000),(3331771660896515453/1000000000000000000),(3111402989728887/125000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(298859253518533013/250000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_33 := job16.block.steps[33]'(by decide +kernel)
theorem s16_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_33 :=
  LocalHeight.absolute pe context job16 s16_33 b016_57 (773186966666666666666668007/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331893202727582949/1000000000000000000),(289574540066239713/1000000000000000000),(3331771660896515453/1000000000000000000),(26858041900831441/1000000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(620884403644972981/500000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s16_34 := job16.block.steps[34]'(by decide +kernel)
theorem s16_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_34 :=
  LocalHeight.absolute pe context job16 s16_34 b016_57 (773186966666666666666668007/2673585777777777777777782400) (1000273763414840269/1000000000000000000) ⟨(9037335891432031/31250000000000000),(1331893202727582949/1000000000000000000),(76305908947422679/250000000000000000),(3331771660896515453/1000000000000000000),(14154747854021309/500000000000000000)⟩ ⟨(773186966666666666666668007/2673585777777777777777782400),0,(1274880972614058617/1000000000000000000),(1000000),(4)⟩
    b016_57_check rfl (b016_57_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end ClosedCusp.Medium293Row232.Point8

namespace ClosedCusp.Medium293Row232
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
end ClosedCusp.Medium293Row232
